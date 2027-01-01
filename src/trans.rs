//! Finds the symbolic transitions of an action: a list of alternatives, each of which gives every variable
//! its next value exactly once. This is the job of `tla-assignments` in Apalache.

use crate::ir::*;
use crate::prep::{has_assert, mentions, ANY};
use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub enum T {
    Cond(E),
    /// `x' = e`
    Assign(Rc<str>, E),
    /// `x' \in S`
    AssignIn(Rc<str>, E),
    And(Vec<T>),
    /// `\E x \in S: t`
    Exists(Rc<str>, E, Box<T>),
    Let(Vec<Rc<Def>>, Box<T>),
}

impl T {
    pub fn has_assert(&self) -> bool {
        match self {
            T::Cond(e) | T::Assign(_, e) | T::AssignIn(_, e) => has_assert(e),
            T::And(ts) => ts.iter().any(T::has_assert),
            T::Exists(_, s, t) => has_assert(s) || t.has_assert(),
            T::Let(ds, t) => ds.iter().any(|d| has_assert(&d.body)) || t.has_assert(),
        }
    }
}

type Vars = BTreeSet<Rc<str>>;

enum Fail {
    /// The expression reads the next value of a variable that has none yet.
    NotReady(Rc<str>),
    Error(Error),
}
type R<X> = Result<X, Fail>;

const MAX_TRANSITIONS: usize = 5_000;

/// Splits `action` into transitions over `vars`.
pub fn transitions(action: &E, vars: &[Rc<str>], what: &str) -> Res<Vec<T>> {
    let all: Vars = vars.iter().cloned().collect();
    let r = match split(action, &Vars::new(), &all) {
        Ok(r) => r,
        Err(Fail::Error(e)) => return Err(e),
        Err(Fail::NotReady(v)) => return input(format!("{what}: {v}' is used, but no value is assigned to it before")),
    };
    for (_, done) in &r {
        if let Some(v) = all.difference(done).next() {
            return input(format!("{what}: no value is assigned to {v} in some of its cases"));
        }
    }
    Ok(r.into_iter().map(|x| x.0).collect())
}

fn primed(e: &E) -> Option<&Rc<str>> {
    match e.as_op() {
        Some(("PRIME", [x])) => x.as_name(),
        _ => None,
    }
}

/// The variable and the value of `x' = e`, `x' := e` or `x' \in S`, if x has no next value yet.
fn candidate<'e>(e: &'e E, done: &Vars) -> Option<(&'e Rc<str>, &'e E, bool)> {
    let (o, a) = e.as_op()?;
    match (o, a) {
        ("EQ" | "Apalache!:=" | "SET_IN", [l, r]) => {
            let v = primed(l)?;
            (!done.contains(v)).then_some((v, r, o == "SET_IN"))
        }
        _ => None,
    }
}

/// Is there an assignment to a new variable at a place where a conjunct or a disjunct can stand?
fn assigns(e: &E, done: &Vars) -> bool {
    if candidate(e, done).is_some() {
        return true;
    }
    match &e.k {
        K::Op(o, a) => match &**o {
            "AND" | "OR" | ANY => a.iter().any(|x| assigns(x, done)),
            "IMPLIES" => assigns(&a[1], done),
            "IF_THEN_ELSE" => assigns(&a[1], done) || assigns(&a[2], done),
            "CASE" => a.chunks(2).any(|p| assigns(&p[1], done)),
            "CASE_OTHER" => assigns(&a[0], done) || a[1..].chunks(2).any(|p| assigns(&p[1], done)),
            "EXISTS3" => assigns(&a[2], done),
            _ => false,
        },
        K::Let(_, b) => assigns(b, done),
        _ => false,
    }
}

/// The first primed variable in `e` without a next value.
fn missing(e: &Ex, done: &Vars) -> Option<Rc<str>> {
    match &e.k {
        K::Op(o, a) if &**o == "PRIME" => a[0].as_name().filter(|n| !done.contains(*n)).cloned(),
        K::Op(_, a) => a.iter().find_map(|x| missing(x, done)),
        K::Let(ds, b) => missing(b, done).or_else(|| ds.iter().find_map(|d| missing(&d.body, done))),
        _ => None,
    }
}
fn ready(e: &E, done: &Vars) -> R<()> {
    match missing(e, done) {
        Some(v) => Err(Fail::NotReady(v)),
        None => Ok(()),
    }
}

fn not(e: &E) -> E {
    op(Ty::Bool, "NOT", vec![e.clone()])
}
fn and(a: Vec<E>) -> E {
    op(Ty::Bool, "AND", a)
}

fn split(e: &E, done: &Vars, all: &Vars) -> R<Vec<(T, Vars)>> {
    if let Some((v, rhs, is_in)) = candidate(e, done) {
        if all.contains(v) {
            ready(rhs, done)?;
            let mut d = done.clone();
            d.insert(v.clone());
            let t = if is_in { T::AssignIn(v.clone(), rhs.clone()) } else { T::Assign(v.clone(), rhs.clone()) };
            return Ok(vec![(t, d)]);
        }
    }
    if !assigns(e, done) {
        ready(e, done)?;
        return Ok(vec![(T::Cond(e.clone()), done.clone())]);
    }
    let alternatives = |es: Vec<E>| -> R<Vec<(T, Vars)>> {
        let mut r = vec![];
        for x in &es {
            r.extend(split(x, done, all)?);
            limit(r.len())?;
        }
        Ok(r)
    };
    match &e.k {
        K::Let(ds, b) => {
            Ok(split(b, done, all)?.into_iter().map(|(t, d)| (T::Let(ds.clone(), Box::new(t)), d)).collect())
        }
        K::Op(o, a) => match &**o {
            "AND" => {
                let mut items = vec![];
                flatten(e, &mut items);
                conjunction(vec![], items, done, all)
            }
            "OR" | ANY => alternatives(a.clone()),
            // With its condition, so that f[x] in b does not matter if a rules it out
            "IMPLIES" => alternatives(vec![not(&a[0]), and(a.clone())]),
            "IF_THEN_ELSE" => {
                alternatives(vec![and(vec![a[0].clone(), a[1].clone()]), and(vec![not(&a[0]), a[2].clone()])])
            }
            // Without a guard that holds, the action is not possible, as in Apalache.
            "CASE" => alternatives(a.chunks(2).map(|p| and(vec![p[0].clone(), one_arm(a), p[1].clone()])).collect()),
            "CASE_OTHER" => {
                let mut es: Vec<E> = a[1..].chunks(2).map(|p| and(vec![p[0].clone(), one_arm(&a[1..]), p[1].clone()])).collect();
                let mut other: Vec<E> = a[1..].chunks(2).map(|p| not(&p[0])).collect();
                other.push(a[0].clone());
                es.push(and(other));
                alternatives(es)
            }
            "EXISTS3" => {
                ready(&a[1], done)?;
                let x = a[0].as_name().expect("the preprocessor makes each bound variable a name");
                let inner = split(&a[2], done, all)?;
                Ok(inner.into_iter().map(|(t, d)| (T::Exists(x.clone(), a[1].clone(), Box::new(t)), d)).collect())
            }
            _ => unreachable!("assigns() accepts only the operators above"),
        },
        _ => unreachable!("assigns() accepts only operators and LET"),
    }
}

/// A condition about one state: is one of these transitions possible there? This is ENABLED of TLA+.
pub fn possible(ts: &[T]) -> E {
    op(Ty::Bool, "OR", ts.iter().map(|t| possible_then(&[t])).collect())
}

/// Are these parts of a transition possible, one after the other? The next value of x gets a name of its own.
fn possible_then(ts: &[&T]) -> E {
    let Some((t, rest)) = ts.split_first() else { return boolean(true) };
    let then = |first: &[&T]| possible_then(&[first, rest].concat());
    let some = |x: &Rc<str>, s: &E, body: E| {
        // The elements of {} can have a type that is not known.
        let ty = if let Ty::Set(ty) = &s.ty { (**ty).clone() } else { s.ty.clone() };
        // Without a need for the value, this does not go through all elements.
        if nonempty(s) && !mentions(&body, &HashSet::from([x.clone()])) {
            return body;
        }
        op(Ty::Bool, "EXISTS3", vec![name(ty, x), name_next(s), body])
    };
    match t {
        T::Cond(e) => and(vec![name_next(e), then(&[])]),
        T::Assign(n, e) => {
            let d = Def { name: next_name(n), params: vec![], body: name_next(e), recursive: false };
            let_used(vec![Rc::new(d)], then(&[]))
        }
        T::AssignIn(n, s) => some(&next_name(n), s, then(&[])),
        T::And(ts) => then(&ts.iter().collect::<Vec<_>>()),
        T::Exists(x, s, t) => some(x, s, then(&[t])),
        T::Let(ds, t) => {
            let ds = ds.iter().map(|d| Rc::new(Def { body: name_next(&d.body), ..(**d).clone() })).collect();
            let_used(ds, then(&[t]))
        }
    }
}

/// LET without the definitions that nothing reads, so that they do not count as a need for a value.
fn let_used(ds: Vec<Rc<Def>>, body: E) -> E {
    let mut used: Vec<Rc<Def>> = vec![];
    for d in ds.into_iter().rev() {
        let names = HashSet::from([d.name.clone()]);
        if mentions(&body, &names) || used.iter().any(|u| mentions(&u.body, &names)) {
            used.insert(0, d);
        }
    }
    if used.is_empty() { body } else { mk(Ty::Bool, K::Let(used, body)) }
}

/// Does the set always have an element? This only knows some of them, which can have very many.
fn nonempty(s: &E) -> bool {
    match &s.k {
        K::IntSet | K::NatSet => true,
        K::Op(o, a) => match &**o {
            "SET_POWERSET" => true,
            "constant" => nonempty(&a[0]),
            "FUN_SET" => nonempty(&a[1]),
            "SET_ENUM" => !a.is_empty(),
            "SET_UNION2" => a.iter().any(nonempty),
            "INT_RANGE" => matches!((&a[0].k, &a[1].k), (K::Int(a), K::Int(b)) if matches!((a.parse::<i64>(), b.parse()), (Ok(a), Ok(b)) if a <= b)),
            _ => false,
        },
        _ => false,
    }
}

fn next_name(n: &str) -> Rc<str> {
    format!("{n}$next").into()
}

/// `e` with `next_name(x)` in place of x'.
fn name_next(e: &E) -> E {
    if let Some(n) = primed(e) {
        return name(e.ty.clone(), &next_name(n));
    }
    match &e.k {
        K::Op(o, a) => mk(e.ty.clone(), K::Op(o.clone(), a.iter().map(name_next).collect())),
        K::Let(ds, b) => {
            let ds = ds.iter().map(|d| Rc::new(Def { body: name_next(&d.body), ..(**d).clone() })).collect();
            mk(e.ty.clone(), K::Let(ds, name_next(b)))
        }
        _ => e.clone(),
    }
}

/// Always true. It has the guards of the CASE of an action, and says where TLA+ does not specify which of its arms is taken.
pub const ONE_ARM: &str = "rapalache!OneArm";
fn one_arm(arms: &[E]) -> E {
    op(Ty::Bool, ONE_ARM, arms.chunks(2).map(|p| p[0].clone()).collect())
}

fn limit(n: usize) -> R<()> {
    if n > MAX_TRANSITIONS {
        return Err(Fail::Error(Error::Unsupported(format!("an action with more than {MAX_TRANSITIONS} cases"))));
    }
    Ok(())
}

fn flatten(e: &E, out: &mut Vec<E>) {
    match e.as_op() {
        Some(("AND", a)) => a.iter().for_each(|x| flatten(x, out)),
        _ => out.push(e.clone()),
    }
}

/// Takes the conjuncts in their order, but one that reads x' has to wait until x has a next value.
fn conjunction(prefix: Vec<T>, mut items: Vec<E>, done: &Vars, all: &Vars) -> R<Vec<(T, Vars)>> {
    if items.is_empty() {
        return Ok(vec![(T::And(prefix), done.clone())]);
    }
    let mut first = None;
    let mut found = None;
    for (i, x) in items.iter().enumerate() {
        match split(x, done, all) {
            Ok(r) => {
                found = Some((i, r));
                break;
            }
            Err(Fail::NotReady(v)) => first = first.or(Some(v)),
            Err(e) => return Err(e),
        }
    }
    let Some((i, alts)) = found else { return Err(Fail::NotReady(first.unwrap())) };
    items.remove(i);
    let mut r = vec![];
    for (t, d) in alts {
        let mut p = prefix.clone();
        p.push(t);
        r.extend(conjunction(p, items.clone(), &d, all)?);
        limit(r.len())?;
    }
    Ok(r)
}

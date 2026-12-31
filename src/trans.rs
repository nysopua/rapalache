//! Finds the symbolic transitions of an action: a list of alternatives, each of which gives every variable
//! its next value exactly once. This is the job of `tla-assignments` in Apalache.

use crate::ir::*;
use std::collections::BTreeSet;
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

pub type Vars = BTreeSet<Rc<str>>;

impl T {
    /// The variables that get their next value here.
    pub fn assigned(&self, out: &mut Vars) {
        match self {
            T::Cond(_) => (),
            T::Assign(v, _) | T::AssignIn(v, _) => {
                out.insert(v.clone());
            }
            T::And(ts) => ts.iter().for_each(|x| x.assigned(out)),
            T::Exists(_, _, x) | T::Let(_, x) => x.assigned(out),
        }
    }

    /// Does this read the next value of one of `vars`?
    pub fn reads(&self, vars: &Vars) -> bool {
        fn in_expr(e: &Ex, vars: &Vars) -> bool {
            match &e.k {
                K::Op(o, a) if &**o == "PRIME" => a[0].as_name().is_some_and(|n| vars.contains(n)),
                K::Op(_, a) => a.iter().any(|x| in_expr(x, vars)),
                K::Let(ds, b) => in_expr(b, vars) || ds.iter().any(|d| in_expr(&d.body, vars)),
                _ => false,
            }
        }
        match self {
            T::Cond(e) | T::Assign(_, e) | T::AssignIn(_, e) => in_expr(e, vars),
            T::And(ts) => ts.iter().any(|x| x.reads(vars)),
            T::Exists(_, s, x) => in_expr(s, vars) || x.reads(vars),
            T::Let(ds, x) => x.reads(vars) || ds.iter().any(|d| in_expr(&d.body, vars)),
        }
    }
}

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
            "AND" | "OR" => a.iter().any(|x| assigns(x, done)),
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
            "OR" => alternatives(a.clone()),
            // With its condition, so that f[x] in b does not matter if a rules it out
            "IMPLIES" => alternatives(vec![not(&a[0]), and(a.clone())]),
            "IF_THEN_ELSE" => {
                alternatives(vec![and(vec![a[0].clone(), a[1].clone()]), and(vec![not(&a[0]), a[2].clone()])])
            }
            "CASE" => alternatives(a.chunks(2).map(|p| and(p.to_vec())).collect()),
            "CASE_OTHER" => {
                let mut es: Vec<E> = a[1..].chunks(2).map(|p| and(p.to_vec())).collect();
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

//! Evaluates expressions, and searches all states of a spec. This knows nothing about SMT.

use std::cell::Cell;
use crate::gen::Random;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Val {
    Int(i64),
    Bool(bool),
    Str(String),
    Set(BTreeSet<Val>),
    Fun(BTreeMap<Val, Val>),
    Seq(Vec<Val>),
    Tup(Vec<Val>),
    Rec(BTreeMap<String, Val>),
    Var(String, Box<Val>),
}

/// Why a spec cannot be used.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Stop {
    TooLarge,
    /// TLA+ does not say what the result is, or Apalache takes any of several.
    Unspecified,
    /// The same, but `Spec::outside` can give a meaning to it.
    Outside,
    /// An `assert` of Quint fails in a step.
    Assert,
}
type Res<T> = Result<T, Stop>;

pub type State = BTreeMap<String, Val>;

/// The values of names: those of the variables, and of the names that are bound around the expression.
#[derive(Clone, Copy)]
pub enum Scope<'a> {
    /// With `Spec::outside`
    State(&'a State, Option<u64>),
    Bind(&'a str, &'a Val, &'a Scope<'a>),
}

impl<'a> Scope<'a> {
    fn get(&self, n: &str) -> &'a Val {
        match *self {
            Scope::State(s, _) => s.get(n).unwrap_or_else(|| panic!("no value for {n}")),
            Scope::Bind(x, v, up) => if x == n { v } else { up.get(n) },
        }
    }

    /// The value of `what`, which TLA+ does not specify. Each number `outside` stands for one of the many meanings that TLA+
    /// allows: some value of the type, and always the same for the same `what`. What is wrong for one of them is wrong.
    fn unspecified(&self, t: &Ty, what: &[&Val]) -> Res<Val> {
        match *self {
            Scope::Bind(.., up) => up.unspecified(t, what),
            Scope::State(_, None) => Err(Stop::Outside),
            Scope::State(_, Some(outside)) => {
                let mut h = DefaultHasher::new();
                (outside, show(t), format!("{what:?}")).hash(&mut h);
                Ok(any(t, &mut Random::new(h.finish())))
            }
        }
    }
}

// The specs have types, so a value of another kind is a mistake in this program.
macro_rules! getters {
    ($($f:ident $k:ident $t:ty;)*) => { impl Val { $(fn $f(self) -> $t {
        match self { Val::$k(x) => x, v => panic!("not a {}: {v:?}", stringify!($k)) }
    })* } };
}
getters! {
    int Int i64;
    bool Bool bool;
    set Set BTreeSet<Val>;
    fun Fun BTreeMap<Val, Val>;
    seq Seq Vec<Val>;
}
impl Val {
    fn variant(self) -> (String, Val) {
        match self {
            Val::Var(n, x) => (n, *x),
            v => panic!("not a variant: {v:?}"),
        }
    }
}

/// Some value of a type. Its sets can have more elements than those in the spec.
fn any(t: &Ty, r: &mut Random) -> Val {
    let n = r.range(0, 4);
    match t {
        Ty::Int => Val::Int(r.range(-4, 7)),
        Ty::Bool => Val::Bool(r.range(0, 1) == 1),
        Ty::Str => Val::Str(r.pick(&["u", "v", "w", "other"]).into()),
        Ty::Set(u) => Val::Set((0..n).map(|_| any(u, r)).collect()),
        Ty::Seq(u) => Val::Seq((0..n).map(|_| any(u, r)).collect()),
        Ty::Fun(k, v) => Val::Fun((0..n).map(|_| (any(k, r), any(v, r))).collect()),
        Ty::Tup(ts) => Val::Tup(ts.iter().map(|u| any(u, r)).collect()),
        Ty::Rec(fs) => Val::Rec(fs.iter().map(|(n, u)| (n.to_string(), any(u, r))).collect()),
        Ty::Var(os) => {
            let (n, u) = r.pick(os);
            Val::Var(n.into(), Box::new(any(&u, r)))
        }
    }
}

fn function(pairs: impl IntoIterator<Item = Res<(Val, Val)>>) -> Res<Val> {
    let mut r = BTreeMap::new();
    for p in pairs {
        let (k, v) = p?;
        // SetAsFun takes any of the pairs.
        if r.get(&k).is_some_and(|w| *w != v) {
            return Err(Stop::Unspecified);
        }
        r.insert(k, v);
    }
    Ok(Val::Fun(r))
}

/// All ways to take one element of each set.
fn product(sets: &[BTreeSet<Val>]) -> Res<Vec<Vec<Val>>> {
    let mut r = vec![vec![]];
    for s in sets {
        if r.len() * s.len() > 5000 {
            return Err(Stop::TooLarge);
        }
        r = r.iter().flat_map(|xs: &Vec<Val>| s.iter().map(move |x| [&xs[..], &[x.clone()]].concat())).collect();
    }
    Ok(r)
}

pub fn eval(e: &Ex, env: &Scope, next: Option<&State>) -> Res<Val> {
    let (o, a) = match &e.k {
        K::Name(n) => return Ok(env.get(n).clone()),
        K::Int(i) => return Ok(Val::Int(*i)),
        K::Bool(b) => return Ok(Val::Bool(*b)),
        K::Str(s) => return Ok(Val::Str(s.to_string())),
        K::Let(x, v, b) => return eval(b, &Scope::Bind(x, &eval(v, env, next)?, env), next),
        K::Lambda(..) => panic!("an operator is not a value"),
        K::Op(o, a) => (*o, &a[..]),
    };
    let v = |i: usize| eval(&a[i], env, next);
    let b = |i: usize| v(i).map(Val::bool);
    let n = |i: usize| v(i).map(Val::int);
    let set = |i: usize| v(i).map(Val::set);
    // With a value for the name `x`, which binds it
    let bind = |x: &Ex, val: &Val, body: &Ex| eval(body, &Scope::Bind(x.name(), val, env), next);
    let next_value = |x: &Ex| next.expect("a prime needs a next state")[x.name()].clone();
    let number = |i: Option<i64>| i.map(Val::Int).ok_or(Stop::TooLarge);
    let call = |f: &Ex, xs: [&Val; 2]| match &f.k {
        K::Lambda(ps, body) if ps.len() == 1 => eval(body, &Scope::Bind(&ps[0].0, xs[0], env), next),
        K::Lambda(ps, body) => eval(body, &Scope::Bind(&ps[1].0, xs[1], &Scope::Bind(&ps[0].0, xs[0], env)), next),
        _ => panic!("not an operator"),
    };
    Ok(match o {
        "PRIME" => next_value(&a[0]),
        "UNCHANGED" => Val::Bool(next_value(&a[0]) == v(0)?),
        "IF_THEN_ELSE" => return v(if b(0)? { 1 } else { 2 }),
        "CASE" if e.ty == Ty::Bool => {
            for i in (0..a.len()).step_by(2) {
                if b(i)? && b(i + 1)? {
                    return Ok(Val::Bool(true));
                }
            }
            Val::Bool(false)
        }
        "CASE" => {
            // As in Apalache, the last arm needs no guard.
            for i in (0..a.len() - 2).step_by(2) {
                if b(i)? {
                    return v(i + 1);
                }
            }
            return v(a.len() - 1);
        }
        "CASE_OTHER" => {
            for i in (1..a.len()).step_by(2) {
                if b(i)? {
                    return v(i + 1);
                }
            }
            return v(0);
        }
        "AND" | "OR" => {
            for i in 0..a.len() {
                if b(i)? == (o == "OR") {
                    return Ok(Val::Bool(o == "OR"));
                }
            }
            Val::Bool(o == "AND")
        }
        "NOT" => Val::Bool(!b(0)?),
        "IMPLIES" => Val::Bool(!b(0)? || b(1)?),
        "EQ" | "EQUIV" => Val::Bool(v(0)? == v(1)?),
        "NE" => Val::Bool(v(0)? != v(1)?),
        "LT" => Val::Bool(n(0)? < n(1)?),
        "LE" => Val::Bool(n(0)? <= n(1)?),
        "GT" => Val::Bool(n(0)? > n(1)?),
        "GE" => Val::Bool(n(0)? >= n(1)?),
        "PLUS" => number(n(0)?.checked_add(n(1)?))?,
        "MINUS" => number(n(0)?.checked_sub(n(1)?))?,
        "MULT" => number(n(0)?.checked_mul(n(1)?))?,
        "UNARY_MINUS" => number(n(0)?.checked_neg())?,
        // Euclidean, as in SMT-LIB and Apalache
        "DIV" => number(n(0)?.checked_div_euclid(n(1)?))?,
        "MOD" => number(n(0)?.checked_rem_euclid(n(1)?))?,
        "SET_IN" => Val::Bool(set(1)?.contains(&v(0)?)),
        "SET_NOT_IN" => Val::Bool(!set(1)?.contains(&v(0)?)),
        "SET_SUBSET_EQ" => Val::Bool(set(0)?.is_subset(&set(1)?)),
        "FiniteSets!Cardinality" => Val::Int(set(0)?.len() as i64),
        "EXISTS3" | "FORALL3" => {
            for x in set(1)? {
                if bind(&a[0], &x, &a[2])?.bool() == (o == "EXISTS3") {
                    return Ok(Val::Bool(o == "EXISTS3"));
                }
            }
            Val::Bool(o == "FORALL3")
        }
        "SET_ENUM" => Val::Set((0..a.len()).map(v).collect::<Res<_>>()?),
        "INT_RANGE" => {
            let (a, b) = (n(0)?, n(1)?);
            if b.saturating_sub(a) > 100 {
                return Err(Stop::TooLarge);
            }
            Val::Set((a..=b).map(Val::Int).collect())
        }
        "SET_UNION2" => Val::Set(&set(0)? | &set(1)?),
        "SET_INTERSECT" => Val::Set(&set(0)? & &set(1)?),
        "SET_MINUS" => Val::Set(&set(0)? - &set(1)?),
        "SET_UNARY_UNION" => Val::Set(set(0)?.into_iter().flat_map(Val::set).collect()),
        "SET_FILTER" => {
            let mut r = BTreeSet::new();
            for x in set(1)? {
                if bind(&a[0], &x, &a[2])?.bool() {
                    r.insert(x);
                }
            }
            Val::Set(r)
        }
        "SET_MAP" => Val::Set(set(2)?.iter().map(|x| bind(&a[1], x, &a[0])).collect::<Res<_>>()?),
        "SET_POWERSET" => {
            let s = set(0)?;
            if s.len() > 8 {
                return Err(Stop::TooLarge);
            }
            let subset = |bits: u32| s.iter().enumerate().filter(move |(i, _)| bits >> i & 1 == 1).map(|x| x.1.clone());
            Val::Set((0..1 << s.len()).map(|bits| Val::Set(subset(bits).collect())).collect())
        }
        "SET_TIMES" => {
            let sets = (0..a.len()).map(set).collect::<Res<Vec<_>>>()?;
            Val::Set(product(&sets)?.into_iter().map(Val::Tup).collect())
        }
        "RECORD_SET" => {
            let sets = (1..a.len()).step_by(2).map(set).collect::<Res<Vec<_>>>()?;
            let names = || a.iter().step_by(2).map(|x| x.name().to_string());
            Val::Set(product(&sets)?.into_iter().map(|x| Val::Rec(names().zip(x).collect())).collect())
        }
        "TUPLE" => {
            let xs = (0..a.len()).map(v).collect::<Res<_>>()?;
            if matches!(e.ty, Ty::Seq(_)) { Val::Seq(xs) } else { Val::Tup(xs) }
        }
        "RECORD" => Val::Rec(
            (0..a.len()).step_by(2).map(|i| Ok((a[i].name().to_string(), v(i + 1)?))).collect::<Res<_>>()?,
        ),
        "FUN_CTOR" => function(set(2)?.into_iter().map(|x| bind(&a[1], &x, &a[0]).map(|y| (x, y))))?,
        "FUN_SET" => {
            let (keys, values) = (set(0)?, set(1)?);
            if (values.len() as f64).powi(keys.len() as i32) > 300.0 {
                return Err(Stop::TooLarge);
            }
            let all = product(&vec![values; keys.len()])?;
            Val::Set(all.into_iter().map(|x| Val::Fun(keys.iter().cloned().zip(x).collect())).collect())
        }
        "Apalache!SetAsFun" => function(set(0)?.into_iter().map(|p| match p {
            Val::Tup(p) => Ok((p[0].clone(), p[1].clone())),
            p => panic!("not a pair: {p:?}"),
        }))?,
        "rapalache!Put" => {
            let mut f = v(0)?.fun();
            f.insert(v(1)?, v(2)?);
            Val::Fun(f)
        }
        "DOMAIN" => Val::Set(match v(0)? {
            Val::Seq(xs) => (1..=xs.len() as i64).map(Val::Int).collect(),
            f => f.fun().into_keys().collect(),
        }),
        "Sequences!Len" => Val::Int(v(0)?.seq().len() as i64),
        "Sequences!Head" => {
            let s = v(0)?;
            match s.clone().seq().first() {
                Some(x) => x.clone(),
                None => env.unspecified(&e.ty, &[&s, &Val::Int(1)])?,
            }
        }
        "Sequences!Tail" => Val::Seq(v(0)?.seq().into_iter().skip(1).collect()),
        // Quint's operators, which are a mistake for a place that is not there
        "rapalache!Tail" => match v(0)?.seq().split_first() {
            Some((_, rest)) => Val::Seq(rest.to_vec()),
            None => env.unspecified(&e.ty, &[])?,
        },
        "rapalache!Slice" => {
            let (s, m, n) = (v(0)?.seq(), n(1)?, n(2)?);
            if m >= 1 && m <= n + 1 && n <= s.len() as i64 {
                Val::Seq(s[m as usize - 1..n as usize].to_vec())
            } else {
                env.unspecified(&e.ty, &[&Val::Seq(s), &Val::Int(m), &Val::Int(n)])?
            }
        }
        "rapalache!Replace" => {
            let K::Op(_, at) = &a[1].k else { panic!("not an index: {:?}", a[1]) };
            let (f, i, x) = (v(0)?, eval(&at[0], env, next)?, v(2)?);
            match (f, i) {
                (Val::Seq(mut s), Val::Int(i)) if i >= 1 && i <= s.len() as i64 => {
                    s[i as usize - 1] = x;
                    Val::Seq(s)
                }
                (Val::Fun(mut f), i) if f.contains_key(&i) => {
                    f.insert(i, x);
                    Val::Fun(f)
                }
                (f, i) => env.unspecified(&e.ty, &[&f, &i, &x])?,
            }
        }
        // `fails` says if it is a mistake.
        "rapalache!Assert" => return v(0),
        "Sequences!Append" => {
            let mut s = v(0)?.seq();
            s.push(v(1)?);
            Val::Seq(s)
        }
        "Sequences!Concat" => Val::Seq([v(0)?.seq(), v(1)?.seq()].concat()),
        "Sequences!SubSeq" => {
            // As in Apalache, only the positions that the sequence has
            let (s, m, n) = (v(0)?.seq(), n(1)?, n(2)?);
            Val::Seq((1..).zip(s).filter(|(i, _)| m <= *i && *i <= n).map(|x| x.1).collect())
        }
        "Apalache!MkSeq" => {
            let none = Val::Bool(false);
            if n(0)? > 100 {
                return Err(Stop::TooLarge);
            }
            Val::Seq((1..=n(0)?).map(|i| call(&a[1], [&Val::Int(i), &none])).collect::<Res<_>>()?)
        }
        "Apalache!ApaFoldSet" | "Apalache!ApaFoldSeqLeft" => {
            let mut acc = v(1)?;
            let xs = if o == "Apalache!ApaFoldSet" { set(2)?.into_iter().collect() } else { v(2)?.seq() };
            for x in &xs {
                acc = call(&a[0], [&acc, x])?;
            }
            acc
        }
        "rapalache!FoldRight" => {
            let mut acc = v(1)?;
            for x in v(2)?.seq().iter().rev() {
                acc = call(&a[0], [x, &acc])?;
            }
            acc
        }
        "Variants!Variant" => Val::Var(a[0].name().into(), Box::new(v(1)?)),
        "Variants!VariantTag" => Val::Str(v(0)?.variant().0),
        "Variants!VariantGetUnsafe" => {
            let w = v(1)?;
            match w.clone().variant() {
                (tag, x) if tag == a[0].name() => x,
                _ => env.unspecified(&e.ty, &[&w])?,
            }
        }
        "Variants!VariantGetOrElse" => match v(1)?.variant() {
            (tag, x) if tag == a[0].name() => x,
            _ => return v(2),
        },
        "Variants!VariantFilter" => {
            let all = set(1)?.into_iter().map(Val::variant);
            Val::Set(all.filter(|x| x.0 == a[0].name()).map(|x| x.1).collect())
        }
        "FUN_APP" => match v(0)? {
            Val::Tup(s) => s[n(1)? as usize - 1].clone(),
            Val::Rec(f) => f[a[1].name()].clone(),
            f => {
                let x = v(1)?;
                let r = match (&f, &x) {
                    (Val::Seq(s), Val::Int(i)) => i.checked_sub(1).and_then(|i| s.get(usize::try_from(i).ok()?)),
                    (Val::Fun(f), x) => f.get(x),
                    _ => panic!("{f:?} is applied to {x:?}"),
                };
                match r {
                    Some(r) => r.clone(),
                    None => env.unspecified(&e.ty, &[&f, &x])?,
                }
            }
        },
        "CHOOSE3" => {
            // Which element it is depends only on the set of those that are possible.
            let mut good = BTreeSet::new();
            for x in set(1)? {
                if bind(&a[0], &x, &a[2])?.bool() {
                    good.insert(x);
                }
            }
            let all = Val::Set(good.clone());
            match good.len() {
                0 => env.unspecified(&e.ty, &[&all])?,
                1 => good.pop_first().unwrap(),
                n => {
                    let Val::Int(i) = env.unspecified(&Ty::Int, &[&all])? else { unreachable!() };
                    good.into_iter().nth(i.rem_euclid(n as i64) as usize).unwrap()
                }
            }
        }
        "EXCEPT" => {
            let K::Op(_, at) = &a[1].k else { panic!("not an index: {:?}", a[1]) };
            let (mut f, i, x) = (v(0)?, eval(&at[0], env, next)?, v(2)?);
            match &mut f {
                Val::Seq(s) | Val::Tup(s) => {
                    let i = i.int();
                    if i >= 1 && i <= s.len() as i64 {
                        s[i as usize - 1] = x;
                    }
                }
                Val::Rec(f) => *f.get_mut(at[0].name()).unwrap() = x,
                Val::Fun(f) => {
                    if let Some(y) = f.get_mut(&i) {
                        *y = x;
                    }
                }
                f => panic!("EXCEPT of {f:?}"),
            }
            f
        }
        _ => panic!("unknown operator {o}"),
    })
}

/// Does an `assert` fail, if the parts of a condition are evaluated in their order? For a quantifier, each element can be the first.
fn fails(e: &Ex, env: &Scope, next: Option<&State>) -> Res<bool> {
    let fails_in = |e: &Ex| fails(e, env, next);
    let holds = |e: &Ex| eval(e, env, next).map(Val::bool);
    let K::Op(o, a) = &e.k else { return Ok(false) };
    match *o {
        "rapalache!Assert" => Ok(!holds(&a[0])?),
        "NOT" => fails_in(&a[0]),
        "AND" | "OR" | "IMPLIES" => {
            for x in a {
                if fails_in(x)? {
                    return Ok(true);
                }
                if holds(x)? != (*o != "OR") {
                    break;
                }
            }
            Ok(false)
        }
        "IF_THEN_ELSE" => Ok(fails_in(&a[0])? || fails_in(&a[if holds(&a[0])? { 1 } else { 2 }])?),
        "EXISTS3" | "FORALL3" if has_assert(&a[2]) => {
            for x in eval(&a[1], env, next)?.set() {
                if fails(&a[2], &Scope::Bind(a[0].name(), &x, env), next)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

fn has_assert(e: &Ex) -> bool {
    matches!(&e.k, K::Op(o, a) if *o == "rapalache!Assert" || a.iter().any(has_assert))
}

// ---- steps

/// The variable that an expression gives a value to. In `Init`, variables have no prime.
fn assigned<'a>(e: &'a Ex, init: bool) -> Option<&'a str> {
    let K::Op("EQ" | "SET_IN", a) = &e.k else { return None };
    match &a[0].k {
        K::Name(n) if init && n.starts_with('v') => Some(n),
        K::Op("PRIME", x) if !init => Some(x[0].name()),
        _ => None,
    }
}

fn assigns(e: &Ex, init: bool) -> bool {
    assigned(e, init).is_some()
        || match &e.k {
            K::Op("UNCHANGED", _) => true,
            K::Op(_, a) => a.iter().any(|x| assigns(x, init)),
            K::Let(_, v, b) => assigns(v, init) || assigns(b, init),
            K::Lambda(_, b) => assigns(b, init),
            _ => false,
        }
}

/// All ways to extend the partial state `next` so that e holds. e must have the form that `Gen::spec` makes.
fn extend(e: &Ex, env: &Scope, next: State, init: bool) -> Res<Vec<State>> {
    let test = |e: &Ex, next: &State| eval(e, env, Some(next)).map(Val::bool);
    if let Some(n) = assigned(e, init) {
        let K::Op(o, a) = &e.k else { unreachable!() };
        let v = eval(&a[1], env, Some(&next))?;
        let vs = if *o == "SET_IN" { v.set() } else { BTreeSet::from([v]) };
        return Ok(match next.get(n) {
            Some(old) if vs.contains(old) => vec![next],
            Some(_) => vec![],
            None => vs.into_iter().map(|v| with(&next, n, v)).collect(),
        });
    }
    match &e.k {
        K::Op("UNCHANGED", a) => Ok(vec![with(&next, a[0].name(), env.get(a[0].name()).clone())]),
        K::Op("AND", a) => {
            let mut r = vec![next];
            for x in a {
                r = r.into_iter().map(|s| extend(x, env, s, init)).collect::<Res<Vec<_>>>()?.concat();
            }
            Ok(r)
        }
        K::Op(o, a) if assigns(e, init) => match *o {
            "OR" => Ok(a.iter().map(|x| extend(x, env, next.clone(), init)).collect::<Res<Vec<_>>>()?.concat()),
            "IMPLIES" => {
                let mut r = if test(&a[0], &next)? { vec![] } else { vec![next.clone()] };
                r.extend(extend(&a[1], env, next, init)?);
                Ok(r)
            }
            "IF_THEN_ELSE" => extend(&a[if test(&a[0], &next)? { 1 } else { 2 }], env, next, init),
            "EXISTS3" => {
                let mut r = vec![];
                for x in eval(&a[1], env, Some(&next))?.set() {
                    r.extend(extend(&a[2], &Scope::Bind(a[0].name(), &x, env), next.clone(), init)?);
                }
                Ok(r)
            }
            _ => panic!("an assignment in {o}"),
        },
        _ if has_assert(e) && fails(e, env, Some(&next))? => Err(Stop::Assert),
        _ => Ok(if test(e, &next)? { vec![next] } else { vec![] }),
    }
}

fn with(s: &State, n: &str, v: Val) -> State {
    let mut r = s.clone();
    r.insert(n.into(), v);
    r
}

fn initial(spec: &Spec) -> Res<Vec<State>> {
    states(&spec.init, spec)
}
/// All states that satisfy a predicate that first gives a value to each variable.
fn states(e: &Ex, spec: &Spec) -> Res<Vec<State>> {
    let (empty, mut r) = (State::new(), vec![State::new()]);
    for x in parts(e) {
        let mut next = vec![];
        for s in r {
            if s.len() < spec.vars.len() {
                next.extend(extend(x, &Scope::State(&empty, spec.outside), s, true)?);
            } else if is_true(x, spec, &s)? {
                next.push(s);
            }
        }
        r = next;
    }
    Ok(r)
}
fn parts(e: &Ex) -> Vec<&Ex> {
    match &e.k {
        K::Op("AND", a) => a.iter().flat_map(parts).collect(),
        _ => vec![e],
    }
}
fn successors(spec: &Spec, s: &State) -> Res<Vec<State>> {
    extend(&spec.next, &Scope::State(s, spec.outside), State::new(), false)
}
fn is_true(e: &Ex, spec: &Spec, s: &State) -> Res<bool> {
    eval(e, &Scope::State(s, spec.outside), None).map(Val::bool)
}
fn holds(spec: &Spec, s: &State) -> Res<bool> {
    is_true(&spec.inv, spec, s)
}

// ---- temporal properties

/// The start of an execution. With `back`, its last state is the same as the one at `back`, and it goes on from there forever.
struct Run<'a> {
    states: &'a [State],
    back: Option<usize>,
    /// Supposed to come after the last state. What comes after it is not known.
    then: Option<&'a State>,
    outside: Option<u64>,
    /// A value that TLA+ does not specify was left out, see `guarded`.
    left_out: Cell<Option<Stop>>,
}

/// A name that is bound around a part of a temporal property.
#[derive(Clone)]
enum Bound {
    /// By a quantifier: the same value in all states.
    Value(String, Val),
    /// By LET, which only stands for the expression. So it can have another value in each state.
    Def(String, Ex),
}

impl Bound {
    fn name(&self) -> &str {
        let (Bound::Value(n, _) | Bound::Def(n, _)) = self;
        n
    }
}

fn is_temporal(e: &Ex) -> bool {
    match &e.k {
        K::Op("GLOBALLY" | "EVENTUALLY" | "LEADS_TO", _) => true,
        K::Op(_, a) => a.iter().any(is_temporal),
        K::Let(_, v, b) => is_temporal(v) || is_temporal(b),
        _ => false,
    }
}

impl<'a> Run<'a> {
    fn new(spec: &Spec, states: &'a [State], back: Option<usize>, then: Option<&'a State>) -> Self {
        Run { states, back, then, outside: spec.outside, left_out: Cell::new(None) }
    }

    /// Is the property violated for certain?
    fn violates(&self, prop: &Ex) -> Res<bool> {
        let bad = self.holds(prop, &[], 0)? == Some(false);
        // Another meaning of the value can lead to a violation.
        if bad { Ok(true) } else { self.left_out.get().map_or(Ok(false), Err) }
    }

    /// Does the property hold from state i on? `None` if this depends on what comes after the last state.
    /// There, a comparison that reads the next state is never known.
    fn holds(&self, e: &Ex, bound: &[Bound], i: usize) -> Res<Option<bool>> {
        let next = self.states.get(i + 1).or(self.then);
        // Without a next state, only the parts that read it are not known. The others can decide the result, so go into it.
        if !is_temporal(e) && (next.is_some() || !uses_next(e)) {
            return atom(e, bound, &Scope::State(&self.states[i], self.outside), next).map(|v| Some(v.bool()));
        }
        let with = |b: Bound| [bound, &[b]].concat();
        let (o, a) = match &e.k {
            K::Op(o, a) => (*o, a),
            K::Let(_, v, _) if next.is_none() && uses_next(v) => return Ok(None),
            K::Let(x, v, b) => return self.holds(b, &with(Bound::Def(x.clone(), (**v).clone())), i),
            _ => panic!("an atom without a value: {e:?}"),
        };
        let at = |x: &Ex, i: usize| self.holds(x, bound, i);
        if let ("GLOBALLY" | "EVENTUALLY", false) = (o, self.reads_state(e, bound)) {
            return at(&a[0], i);
        }
        let known = |r: Option<bool>| r.map(|b| !b);
        Ok(match o {
            "GLOBALLY" => all(self.from(i).map(|j| at(&a[0], j)), self.back.is_some(), &self.left_out)?,
            "EVENTUALLY" => known(all(self.from(i).map(|j| Ok(known(at(&a[0], j)?))), self.back.is_some(), &self.left_out)?),
            "LEADS_TO" => {
                let later = op(&Ty::Bool, "EVENTUALLY", vec![a[1].clone()]);
                let each = op(&Ty::Bool, "IMPLIES", vec![a[0].clone(), later]);
                self.holds(&op(&Ty::Bool, "GLOBALLY", vec![each]), bound, i)?
            }
            "NOT" => known(at(&a[0], i)?),
            "AND" => all(a.iter().map(|x| at(x, i)), true, &self.left_out)?,
            "OR" => known(all(a.iter().map(|x| Ok(known(at(x, i)?))), true, &self.left_out)?),
            "IMPLIES" => known(all([at(&a[0], i), at(&a[1], i).map(known)].into_iter(), true, &self.left_out)?),
            "EQUIV" | "EQ" | "NE" if a[0].ty == Ty::Bool => at(&a[0], i)?.zip(at(&a[1], i)?).map(|(x, y)| (x == y) != (o == "NE")),
            "IF_THEN_ELSE" => {
                match at(&a[0], i)? {
                    Some(c) => at(&a[if c { 1 } else { 2 }], i)?,
                    None => {
                        let (x, y) = (guarded(at(&a[1], i), &self.left_out)?, guarded(at(&a[2], i), &self.left_out)?);
                        if x == y { x } else { None }
                    }
                }
            }
            // One of the arms
            "CASE" => {
                let arms = a.chunks(2).map(|p| Ok(known(all([at(&p[0], i), at(&p[1], i)].into_iter(), true, &self.left_out)?)));
                known(all(arms, true, &self.left_out)?)
            }
            "CASE_OTHER" if a.len() == 3 => {
                self.holds(&op(&Ty::Bool, "IF_THEN_ELSE", vec![a[1].clone(), a[2].clone(), a[0].clone()]), bound, i)?
            }
            "EXISTS3" | "FORALL3" if next.is_some() || !uses_next(&a[1]) => {
                let set = atom(&a[1], bound, &Scope::State(&self.states[i], self.outside), None)?.set();
                let some = o == "EXISTS3";
                let each = set.into_iter().map(|x| {
                    let r = self.holds(&a[2], &with(Bound::Value(a[0].name().into(), x)), i)?;
                    Ok(if some { known(r) } else { r })
                });
                let r = all(each, true, &self.left_out)?;
                if some { known(r) } else { r }
            }
            _ if is_temporal(e) => panic!("a temporal formula in {o}"),
            _ => None,
        })
    }

    /// Without a way back: do the states from i on give `e` this value, as far as they go? An "always" only has to hold in the states that
    /// are there, and an "eventually" needs one of them. With `strict`, what the states do not show counts as missing, also for an "always".
    /// This is so inside of an "eventually", since `<>[]P` needs more than a last state with P.
    fn settled(&self, e: &Ex, bound: &[Bound], i: usize, want: bool, strict: bool) -> Res<bool> {
        if !is_temporal(e) {
            let known = self.holds(e, bound, i)?;
            return Ok(known.map_or(!strict, |x| x == want));
        }
        let go = |x: &Ex, want: bool| self.settled(x, bound, i, want, strict);
        let any = |mut xs: &mut dyn Iterator<Item = Res<bool>>| Iterator::try_fold(&mut xs, false, |r, x| x.map(|x| r || x));
        let every = |mut xs: &mut dyn Iterator<Item = Res<bool>>| Iterator::try_fold(&mut xs, true, |r, x| x.map(|x| r && x));
        let (o, a) = match &e.k {
            K::Op(o, a) => (*o, a),
            K::Let(x, v, b) => return self.settled(b, &[bound, &[Bound::Def(x.clone(), (**v).clone())]].concat(), i, want, strict),
            _ => panic!("a temporal formula without an operator: {e:?}"),
        };
        match o {
            "GLOBALLY" | "EVENTUALLY" => {
                let rest = i..self.states.len();
                if (o == "GLOBALLY") != want {
                    any(&mut rest.map(|j| self.settled(&a[0], bound, j, want, true)))
                } else if strict && self.reads_state(&a[0], bound) {
                    Ok(false)
                } else {
                    every(&mut rest.map(|j| self.settled(&a[0], bound, j, want, strict)))
                }
            }
            "LEADS_TO" => {
                let later = op(&Ty::Bool, "EVENTUALLY", vec![a[1].clone()]);
                go(&op(&Ty::Bool, "GLOBALLY", vec![op(&Ty::Bool, "IMPLIES", vec![a[0].clone(), later])]), want)
            }
            "NOT" => go(&a[0], !want),
            "AND" | "OR" if (o == "AND") == want => every(&mut a.iter().map(|x| go(x, want))),
            "AND" | "OR" => any(&mut a.iter().map(|x| go(x, want))),
            "IMPLIES" if want => Ok(go(&a[0], false)? || go(&a[1], true)?),
            "IMPLIES" => Ok(go(&a[0], true)? && go(&a[1], false)?),
            "EQUIV" | "EQ" | "NE" => {
                let same = (o != "NE") == want;
                any(&mut [true, false].into_iter().map(|b| Ok(go(&a[0], b)? && go(&a[1], b == same)?)))
            }
            "IF_THEN_ELSE" => {
                let (x, y) = (go(&a[1], want)?, go(&a[2], want)?);
                Ok(go(&a[0], true)? && x || go(&a[0], false)? && y || x && y)
            }
            "CASE" => go(&op(&Ty::Bool, "OR", a.chunks(2).map(|p| op(&Ty::Bool, "AND", p.to_vec())).collect()), want),
            "CASE_OTHER" if a.len() == 3 => go(&op(&Ty::Bool, "IF_THEN_ELSE", vec![a[1].clone(), a[2].clone(), a[0].clone()]), want),
            "EXISTS3" | "FORALL3" => {
                let set = atom(&a[1], bound, &Scope::State(&self.states[i], self.outside), None)?.set();
                let mut each = set.into_iter().map(|x| {
                    self.settled(&a[2], &[bound, &[Bound::Value(a[0].name().into(), x)]].concat(), i, want, strict)
                });
                if (o == "FORALL3") == want { every(&mut each) } else { any(&mut each) }
            }
            _ => panic!("a temporal formula in {o}"),
        }
    }

    /// Can the value differ between states?
    fn reads_state(&self, e: &Ex, bound: &[Bound]) -> bool {
        let mut names: Vec<&str> = self.states[0].keys().map(|n| &n[..]).collect();
        for b in bound {
            match b {
                Bound::Def(n, d) if depends(d, &names) => names.push(n),
                Bound::Def(n, _) | Bound::Value(n, _) => names.retain(|x| x != n),
            }
        }
        self.reads(e, bound, &names)
    }

    fn reads(&self, e: &Ex, bound: &[Bound], names: &[&str]) -> bool {
        match &e.k {
            // For no elements, the body does not matter.
            K::Op("EXISTS3" | "FORALL3", a) if is_temporal(e) && !depends(&a[1], names) => {
                let set = atom(&a[1], bound, &Scope::State(&self.states[0], self.outside), None);
                !set.is_ok_and(|s| s.set().is_empty()) && depends(&a[2], names)
            }
            K::Op(_, a) if is_temporal(e) => a.iter().any(|x| self.reads(x, bound, names)),
            _ => depends(e, names),
        }
    }

    /// The states from i on, each of them at least once.
    fn from(&self, i: usize) -> impl Iterator<Item = usize> {
        let end = self.states.len() - self.back.is_some() as usize;
        (i..end).chain(self.back.into_iter().flat_map(move |b| b..end))
    }
}

/// The result of a part behind a condition that is not known. The condition may be there because the part has no value without it.
fn guarded(r: Res<Option<bool>>, left_out: &Cell<Option<Stop>>) -> Res<Option<bool>> {
    match r {
        Err(x @ (Stop::Unspecified | Stop::Outside)) => {
            left_out.set(Some(x));
            Ok(None)
        }
        r => r,
    }
}

/// Whether all of them hold. If not `complete`, there are more that are not known.
fn all(xs: impl Iterator<Item = Res<Option<bool>>>, complete: bool, left_out: &Cell<Option<Stop>>) -> Res<Option<bool>> {
    let mut r = complete.then_some(true);
    let mut known = true;
    for x in xs {
        let x = if known { x? } else { guarded(x, left_out)? };
        known = known && x.is_some();
        match x {
            Some(true) => (),
            Some(false) => return Ok(Some(false)),
            None => r = None,
        }
    }
    Ok(r)
}

fn atom(e: &Ex, bound: &[Bound], env: &Scope, next: Option<&State>) -> Res<Val> {
    match bound.split_first() {
        None => eval(e, env, next),
        Some((Bound::Value(n, v), rest)) => atom(e, rest, &Scope::Bind(n, v, env), next),
        // One that is not used, or that is used with a condition, need not have a value.
        Some((Bound::Def(n, d), rest)) => match eval(d, env, next) {
            Ok(v) => atom(e, rest, &Scope::Bind(n, &v, env), next),
            Err(x) => Err(x),
        },
    }
}

fn uses_next(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => matches!(*o, "PRIME" | "UNCHANGED") || a.iter().any(uses_next),
        K::Let(_, v, b) => uses_next(v) || uses_next(b),
        K::Lambda(_, b) => uses_next(b),
        _ => false,
    }
}

/// The property as Apalache reads it: x' is x where it is not inside of a temporal operator. See FirstStep in tests/specs/expected.txt.
pub fn as_apalache_reads(e: &Ex) -> Ex {
    let go = as_apalache_reads;
    let k = match &e.k {
        K::Op("GLOBALLY" | "EVENTUALLY" | "LEADS_TO", _) => return e.clone(),
        K::Op("PRIME", a) => return a[0].clone(),
        K::Op(o, a) => K::Op(o, a.iter().map(go).collect()),
        K::Let(n, v, b) => K::Let(n.clone(), Box::new(go(v)), Box::new(go(b))),
        K::Lambda(ps, b) => K::Lambda(ps.clone(), Box::new(go(b))),
        k => k.clone(),
    };
    Ex { ty: e.ty.clone(), k }
}

/// Does this execution violate the property, whatever comes after it, or because it can go back to an earlier state?
fn violates(spec: &Spec, prop: &Ex, path: &[State]) -> Res<bool> {
    let last = path.len() - 1;
    let loops = (0..last).filter(|&i| path[i] == path[last]).map(Some);
    for back in [None].into_iter().chain(loops) {
        if Run::new(spec, path, back, None).violates(prop)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Is the property violated with every next state that this tries? Then it may be violated whatever comes next, also where
/// `violates` does not see it, because that looks at each comparison alone. This takes the meaning of the property as it is,
/// and knows nothing about its form.
fn undecided(spec: &Spec, prop: &Ex, path: &[State]) -> Res<bool> {
    let last = path.last().unwrap();
    let mut tries = vec![State::new()];
    let mut values = vec![];
    values_in(prop, &spec.vars, &[], &[], &Scope::State(last, spec.outside), last, &mut values);
    for (n, t) in &spec.vars {
        let mut vs = vec![last[n].clone()];
        vs.extend(values.iter().filter(|x| x.0 == *t).map(|x| x.1.clone()));
        vs.extend(path.iter().map(|s| s[n].clone()).chain(some_values(t)));
        tries = tries.iter().flat_map(|s| vs.iter().map(move |v| with(s, n, v.clone()))).collect();
    }
    for s in &tries {
        match Run::new(spec, path, None, Some(s)).violates(prop) {
            Ok(true) => (),
            // Without a value there, it is not known to be violated.
            Ok(_) | Err(Stop::Unspecified | Stop::Outside) => return Ok(false),
            Err(x) => return Err(x),
        }
    }
    Ok(true)
}

/// Finds the values that the parts of `e` have in the state `last`: those with the type of a variable, and the elements of sets of
/// them. The next state is the same as `last` for this. `outside` are names that are bound around `e` with a value that is not
/// known here, or that may be: parts with them are left out.
fn values_in(e: &Ex, vars: &[(String, Ty)], bound: &[Bound], outside: &[&str], last: &Scope, state: &State, out: &mut Vec<(Ty, Val)>) {
    let fits = |t: &Ty| vars.iter().any(|v| v.1 == *t);
    let elements = if let Ty::Set(t) = &e.ty { fits(t) } else { false };
    if (fits(&e.ty) || elements) && !is_temporal(e) && !uses_any(e, outside) && !matches!(e.k, K::Lambda(..)) {
        // A name that is not bound yet, as in `\E x \in S`, has no value.
        let own = matches!(&e.k, K::Name(n) if !n.starts_with('v') && !bound.iter().any(|b| b.name() == &**n));
        if let (false, Ok(v)) = (own, atom(e, bound, last, Some(state))) {
            if let (true, Ty::Set(t)) = (elements, &e.ty) {
                out.extend(v.clone().set().into_iter().take(20).map(|x| ((**t).clone(), x)));
            }
            if fits(&e.ty) {
                out.push((e.ty.clone(), v));
            }
        }
    }
    let mut go = |e: &Ex, bound: &[Bound], outside: &[&str]| values_in(e, vars, bound, outside, last, state, out);
    match &e.k {
        K::Op("EXISTS3" | "FORALL3", a) if !uses_any(&a[1], outside) => {
            go(&a[1], bound, outside);
            let set = atom(&a[1], bound, last, Some(state)).map(Val::set).unwrap_or_default();
            for x in set.into_iter().take(8) {
                go(&a[2], &[bound, &[Bound::Value(a[0].name().into(), x)]].concat(), outside);
            }
        }
        K::Op(_, a) => {
            let names = a.iter().filter_map(|x| if let K::Name(n) = &x.k { Some(&**n) } else { None });
            let names = names.filter(|n| !n.starts_with('v') && !bound.iter().any(|b| b.name() == *n));
            let outside: Vec<&str> = outside.iter().copied().chain(names).collect();
            a.iter().for_each(|x| go(x, bound, &outside));
        }
        K::Let(n, v, b) => {
            go(v, bound, outside);
            if uses_any(v, outside) {
                go(b, bound, &[outside, &[&**n]].concat());
            } else {
                go(b, &[bound, &[Bound::Def(n.clone(), (**v).clone())]].concat(), outside);
            }
        }
        // Its parameters are not known here.
        _ => (),
    }
}

/// Does the value depend on the next state, or on one of these names? A definition only counts where it is used.
fn depends(e: &Ex, names: &[&str]) -> bool {
    match &e.k {
        K::Name(n) => names.contains(&&**n),
        K::Op("PRIME" | "UNCHANGED", _) => true,
        K::Op(_, a) => a.iter().any(|x| depends(x, names)),
        K::Let(n, v, b) if depends(v, names) => depends(b, &[names, &[&**n]].concat()),
        K::Let(_, _, b) | K::Lambda(_, b) => depends(b, names),
        _ => false,
    }
}

fn uses_any(e: &Ex, names: &[&str]) -> bool {
    match &e.k {
        K::Name(n) => names.contains(&&**n),
        K::Op(_, a) => a.iter().any(|x| uses_any(x, names)),
        K::Let(_, v, b) => uses_any(v, names) || uses_any(b, names),
        K::Lambda(_, b) => uses_any(b, names),
        _ => false,
    }
}

/// Some values of a type, among them those that differ from all that a small spec mentions.
fn some_values(t: &Ty) -> Vec<Val> {
    let few = |t: &Ty| some_values(t).into_iter().take(4).collect::<Vec<_>>();
    let pairs = |a: &Ty, b: &Ty| few(a).into_iter().flat_map(|x| few(b).into_iter().map(move |y| (x.clone(), y))).collect::<Vec<_>>();
    match t {
        Ty::Int => [0, 1, -1, 2, -2, 3, 4, 5, -3, -4, 6, 7, 8, 9, 50, -50].map(Val::Int).to_vec(),
        Ty::Bool => vec![Val::Bool(true), Val::Bool(false)],
        Ty::Str => ["u", "v", "w", "other"].map(|s| Val::Str(s.into())).to_vec(),
        Ty::Set(t) => {
            let one = some_values(t);
            let mut r = vec![Val::Set(BTreeSet::new()), Val::Set(one.iter().cloned().collect())];
            r.extend(one.iter().map(|x| Val::Set(BTreeSet::from([x.clone()]))));
            r.extend(pairs(t, t).into_iter().map(|(x, y)| Val::Set(BTreeSet::from([x, y]))));
            r
        }
        Ty::Seq(t) => {
            let mut r = vec![Val::Seq(vec![])];
            r.extend(some_values(t).into_iter().map(|x| Val::Seq(vec![x])));
            r.extend(pairs(t, t).into_iter().map(|(x, y)| Val::Seq(vec![x, y])));
            r
        }
        Ty::Fun(k, v) => {
            let mut r = vec![Val::Fun(BTreeMap::new())];
            r.extend(some_values(v).into_iter().map(|y| Val::Fun(some_values(k).into_iter().map(|x| (x, y.clone())).collect())));
            r.extend(pairs(k, v).into_iter().map(|p| Val::Fun(BTreeMap::from([p]))));
            r
        }
        Ty::Tup(ts) => ts.iter().fold(vec![vec![]], |r, t| r.iter().flat_map(|x| few(t).into_iter().map(move |y| [&x[..], &[y]].concat())).collect()).into_iter().map(Val::Tup).collect(),
        Ty::Rec(ts) => ts.iter().fold(vec![BTreeMap::new()], |r, (n, t)| {
            r.iter().flat_map(|x| few(t).into_iter().map(move |y| { let mut x = x.clone(); x.insert(n.to_string(), y); x })).collect()
        }).into_iter().map(Val::Rec).collect(),
        Ty::Var(ts) => ts.iter().flat_map(|(n, t)| some_values(t).into_iter().map(|x| Val::Var(n.to_string(), Box::new(x)))).collect(),
    }
}

const MAX_PATHS: usize = 1500;

/// Does something still have to happen in one of these executions, and none of them goes back to an earlier state?
fn pending(spec: &Spec, prop: &Ex, paths: &[Vec<State>]) -> Res<bool> {
    let repeats = |p: &Vec<State>| p[..p.len() - 1].contains(&p[p.len() - 1]);
    if paths.iter().any(repeats) {
        return Ok(false);
    }
    paths.iter().try_fold(false, |r, p| Ok(r || !Run::new(spec, p, None, None).settled(prop, &[], 0, true, false)?))
}

/// As `search`, for a temporal property. It depends on all of an execution, so this goes through the executions and not
/// only through the states.
fn search_paths(spec: &Spec, prop: &Ex, length: usize) -> Res<Answer> {
    let mut paths: Vec<Vec<State>> = initial(spec)?.into_iter().collect::<BTreeSet<_>>().into_iter().map(|s| vec![s]).collect();
    if paths.is_empty() {
        return Ok(Answer::Empty);
    }
    let mut open = false;
    for step in 0..=length {
        if paths.len() > MAX_PATHS {
            return Err(Stop::TooLarge);
        }
        for p in &paths {
            if violates(spec, prop, p)? {
                return Ok(Answer::Violation(step));
            }
            open = open || undecided(spec, prop, p)?;
        }
        if step == length {
            open = open || pending(spec, prop, &paths)?;
            break;
        }
        let mut longer = vec![];
        for p in &paths {
            let next: BTreeSet<State> = successors(spec, &p[step])?.into_iter().collect();
            longer.extend(next.into_iter().map(|s| [&p[..], &[s]].concat()));
        }
        if longer.is_empty() {
            if spec.deadlock {
                return Ok(Answer::Deadlock(step));
            }
            open = open || pending(spec, prop, &paths)?;
            break;
        }
        paths = longer;
    }
    Ok(if open { Answer::Undecided } else { Answer::Ok })
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Answer {
    Ok,
    /// No violation is certain, but a temporal property may be violated in a last state whatever comes next.
    /// Or something has to happen at some time, and no execution repeats itself. So "no error" would be wrong.
    Undecided,
    /// `Init` allows no state.
    Empty,
    /// After so many steps, and not earlier
    Violation(usize),
    /// An `assert` fails in a step after so many steps.
    Fails(usize),
    Deadlock(usize),
    /// The inductive invariant does not hold at the start, a step breaks it, or it does not imply the invariant.
    NotAtStart,
    NotKept,
    NotImplied,
}

const MAX_STATES: usize = 3000;

pub fn search(spec: &Spec, length: usize) -> Res<Answer> {
    if let Some(p) = &spec.prop {
        return search_paths(spec, p, length);
    }
    let few = |s: BTreeSet<State>| if s.len() > MAX_STATES { Err(Stop::TooLarge) } else { Ok(s) };
    let mut layer = few(initial(spec)?.into_iter().collect())?;
    if layer.is_empty() {
        return Ok(Answer::Empty);
    }
    for step in 0..=length {
        for s in &layer {
            if !holds(spec, s)? {
                return Ok(Answer::Violation(step));
            }
        }
        if step == length {
            break;
        }
        let mut next = BTreeSet::new();
        for s in &layer {
            match successors(spec, s) {
                Err(Stop::Assert) => return Ok(Answer::Fails(step)),
                more => next.extend(more?),
            }
        }
        layer = few(next)?;
        if layer.is_empty() {
            return Ok(Answer::Deadlock(step));
        }
    }
    Ok(Answer::Ok)
}

/// The states that satisfy the inductive invariant, whether an execution reaches them or not.
fn inductive_states(spec: &Spec, ind: &Ex) -> Res<BTreeSet<State>> {
    let all = states(ind, spec)?;
    if all.len() > MAX_STATES { Err(Stop::TooLarge) } else { Ok(all.into_iter().collect()) }
}

/// Is `ind` an inductive invariant that implies the invariant? This tries every state that satisfies it.
pub fn induction(spec: &Spec, ind: &Ex) -> Res<Answer> {
    let start = initial(spec)?;
    if start.is_empty() {
        return Ok(Answer::Empty);
    }
    for s in &start {
        if !is_true(ind, spec, s)? {
            return Ok(Answer::NotAtStart);
        }
    }
    let all = inductive_states(spec, ind)?;
    let mut stuck = true;
    for s in &all {
        for t in successors(spec, s)? {
            stuck = false;
            if !is_true(ind, spec, &t)? {
                return Ok(Answer::NotKept);
            }
        }
    }
    if stuck {
        return Ok(Answer::Deadlock(0));
    }
    for s in &all {
        if !holds(spec, s)? {
            return Ok(Answer::NotImplied);
        }
    }
    Ok(Answer::Ok)
}

/// What is wrong with the trace, if it does not show what `answer` of `induction` says.
pub fn replay_induction(spec: &Spec, ind: &Ex, trace: &[State], answer: Answer) -> Res<Option<String>> {
    let good = |s: &State| is_true(ind, spec, s);
    let right = match (answer, trace) {
        (Answer::NotAtStart, [s]) => initial(spec)?.contains(s) && !good(s)?,
        (Answer::NotKept, [s, t]) => good(s)? && successors(spec, s)?.contains(t) && !good(t)?,
        (Answer::NotImplied, [s]) => good(s)? && !holds(spec, s)?,
        (Answer::Deadlock(_), [s]) => good(s)? && successors(spec, s)?.is_empty(),
        _ => false,
    };
    Ok((!right).then(|| format!("the trace does not show {answer:?}")))
}

/// What is wrong with the trace, if it is not an execution of the spec that ends in a violation, if there should be one.
/// `back` is the state that the last one is the same as, if the violation needs a loop.
/// With `assert`, the mistake is in the step after the last state instead.
/// This can stop where `search` did not: `search` ends at the first violation, and the trace can lead to another one.
pub fn replay(spec: &Spec, trace: &[State], back: Option<usize>, violation: bool, assert: bool) -> Res<Option<String>> {
    let Some(last) = trace.last() else { return Ok(Some("the trace is empty".into())) };
    if !initial(spec)?.contains(&trace[0]) {
        return Ok(Some("the first state is not initial".into()));
    }
    for (i, s) in trace.windows(2).enumerate() {
        if !successors(spec, &s[0])?.contains(&s[1]) {
            return Ok(Some(format!("step {} is not possible", i + 1)));
        }
    }
    if back.is_some_and(|i| trace[i] != *last) {
        return Ok(Some("the last state is not the one that the loop starts with".into()));
    }
    if let (true, Some(p)) = (violation, &spec.prop) {
        let ok = Run::new(spec, trace, back, None).violates(p)? || (back.is_none() && undecided(spec, p, trace)?);
        return Ok((!ok).then(|| "the trace does not violate the temporal property".into()));
    }
    if assert {
        let right = successors(spec, last) == Err(Stop::Assert);
        return Ok((!right).then(|| "no assert fails after the last state".into()));
    }
    if violation && holds(spec, last)? {
        return Ok(Some("the last state satisfies the invariant".into()));
    }
    Ok(None)
}

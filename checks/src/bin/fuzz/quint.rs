//! Random specs in Quint. Those in `gen.rs` start where the translation from Quint ends, so they never have a `match`, a `nondet`
//! in a value, an argument that nothing uses, or two local definitions with the same name.
//!
//! The meaning is the one of `quint run`, as far as it gives one: it evaluates the arguments of a definition and the value of a
//! `match` always, but a `val` only where it is used. Where it picks or only stops, each choice is another `World`.

use crate::gen::Random;
use crate::search::{Answer, State, Val};
use crate::{run, tail, value};
use serde_json::Value as J;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;
use std::process::Command;
use std::rc::Rc;
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq, Hash)]
enum T {
    Int,
    Bool,
    Set,
    List,
    Map,
    Opt,
    Rec,
}

impl T {
    fn show(self) -> &'static str {
        match self {
            T::Int => "int",
            T::Bool => "bool",
            T::Set => "Set[int]",
            T::List => "List[int]",
            T::Map => "int -> int",
            T::Opt => "Opt",
            T::Rec => "{ a: int, b: int }",
        }
    }
}

const VARS: [(&str, T); 7] =
    [("x", T::Int), ("y", T::Int), ("s", T::Set), ("l", T::List), ("m", T::Map), ("o", T::Opt), ("v", T::Rec)];

#[derive(Clone, Debug)]
enum Q {
    Int(i64),
    Bool(bool),
    Name(String),
    /// Operators have the names that Quint has for them.
    Op(&'static str, Vec<Q>),
    /// `S.exists(a => ...)` and the like
    Each(&'static str, Box<Q>, String, Box<Q>),
    /// `S.fold(z, (a, b) => ...)`
    Fold(Box<Q>, Box<Q>, [String; 2], Box<Q>),
    /// `m.setBy(k, a => ...)`
    SetBy(Box<Q>, Box<Q>, String, Box<Q>),
    Let(Box<Def>, Box<Q>),
    Call(String, Vec<Q>),
    /// With a case for `Some`, or only `_`
    Match(Box<Q>, Option<(String, Box<Q>)>, Box<Q>),
    /// An action as an argument
    Act(Box<Q>),
    Assign(&'static str, Box<Q>),
    All(Vec<Q>),
    Any(Vec<Q>),
}

#[derive(Clone, Debug)]
struct Def {
    /// The word that it starts with in Quint. For `nondet`, the body is the set.
    kind: &'static str,
    name: String,
    params: Vec<String>,
    /// Those of the parameters, and of the result. Without them, `quint typecheck` stops at some specs with a `match`.
    types: Vec<T>,
    body: Q,
}

fn all(qs: &[Q], separator: &str) -> String {
    qs.iter().map(show).collect::<Vec<_>>().join(separator)
}

fn show(q: &Q) -> String {
    match q {
        Q::Int(i) if *i < 0 => format!("({i})"),
        Q::Int(i) => i.to_string(),
        Q::Bool(b) => b.to_string(),
        Q::Name(n) => n.clone(),
        Q::Op("ite", a) => format!("(if ({}) {} else {})", show(&a[0]), show(&a[1]), show(&a[2])),
        Q::Op("Map", a) => format!("Map({})", a.chunks(2).map(|p| format!("{} -> {}", show(&p[0]), show(&p[1]))).collect::<Vec<_>>().join(", ")),
        Q::Op("List", a) => format!("[{}]", all(a, ", ")),
        Q::Op("Tup", a) => format!("({})", all(a, ", ")),
        Q::Op("None", _) => "None".into(),
        Q::Op("Rec", a) => format!("{{ a: {}, b: {} }}", show(&a[0]), show(&a[1])),
        Q::Op(o @ (".a" | ".b"), a) => format!("{}{o}", show(&a[0])),
        Q::Op("with a", a) => format!("{}.with(\"a\", {})", show(&a[0]), show(&a[1])),
        Q::Op(o, a) => match *o {
            "iadd" => format!("({})", all(a, " + ")),
            "isub" => format!("({})", all(a, " - ")),
            "imul" => format!("({})", all(a, " * ")),
            "idiv" => format!("({})", all(a, " / ")),
            "imod" => format!("({})", all(a, " % ")),
            "ilt" => format!("({})", all(a, " < ")),
            "ilte" => format!("({})", all(a, " <= ")),
            "eq" => format!("({})", all(a, " == ")),
            "neq" => format!("({})", all(a, " != ")),
            "and" | "or" | "implies" | "iff" => format!("({})", all(a, &format!(" {o} "))),
            _ => format!("{o}({})", all(a, ", ")),
        },
        Q::Each(o, s, x, b) => format!("{}.{o}({x} => {})", show(s), show(b)),
        Q::Fold(s, z, [a, b], f) => format!("{}.fold({}, ({a}, {b}) => {})", show(s), show(z), show(f)),
        Q::SetBy(m, k, x, b) => format!("{}.setBy({}, {x} => {})", show(m), show(k), show(b)),
        Q::Let(d, b) => format!("{{ {} {} }}", define(d), show(b)),
        Q::Call(f, a) => format!("{f}({})", all(a, ", ")),
        Q::Match(v, Some((x, a)), b) => format!("(match {} {{ | Some({x}) => {} | None => {} }})", show(v), show(a), show(b)),
        Q::Match(v, None, b) => format!("(match {} {{ | _ => {} }})", show(v), show(b)),
        Q::Act(a) => show(a),
        Q::Assign(x, e) => format!("{x}' = {}", show(e)),
        Q::All(a) => format!("all {{ {} }}", all(a, ", ")),
        Q::Any(a) => format!("any {{ {} }}", all(a, ", ")),
    }
}

fn define(d: &Def) -> String {
    if d.kind == "nondet" {
        return format!("nondet {} = {}.oneOf()", d.name, show(&d.body));
    }
    let typed = |(p, t): (&String, &T)| format!("{p}: {}", t.show());
    let params = match &d.types[..] {
        [] => String::new(),
        ts => format!("({}): {}", d.params.iter().zip(ts).map(typed).collect::<Vec<_>>().join(", "), ts.last().unwrap().show()),
    };
    // Without the brackets, `val a = f (x + 1)` and `val a = v.b (x + 1)` would be calls.
    let name = matches!(d.body, Q::Name(_) | Q::Op(".a" | ".b", _));
    let body = if name { format!("({})", show(&d.body)) } else { show(&d.body) };
    format!("{} {}{params} = {body}", d.kind, d.name)
}

// ---- The meaning

#[derive(Clone, Copy, Debug, PartialEq)]
enum Stop {
    /// An `assert` fails.
    Assert,
    TooLarge,
}
type Res<V> = Result<V, Stop>;

#[derive(Clone)]
enum Meaning<'a> {
    Value(Val),
    /// The same, and Apalache can put in an expression that it makes a number of (see `World::early`).
    Early(Val),
    /// Evaluated where it is used, with the names that it can see.
    Code { action: bool, params: &'a [String], body: &'a Q, names: Names<'a> },
}
type Names<'a> = Option<Rc<Bound<'a>>>;
struct Bound<'a>(&'a str, Meaning<'a>, Names<'a>);

fn bind<'a>(n: &'a str, m: Meaning<'a>, names: &Names<'a>) -> Names<'a> {
    Some(Rc::new(Bound(n, m, names.clone())))
}

/// See `World::round`.
const EARLY: u8 = 3;
/// As in Apalache, but also for numbers alone so that the rest is not negative. A trace can have such a value.
const TRACE: u8 = 4;

/// One way to take what the checkers do not agree on.
struct World<'a> {
    defs: &'a BTreeMap<String, Def>,
    /// How to round: as in Apalache, to 0, down, or as in Apalache if it computes some numbers before its search (see `early`)
    round: u8,
    /// Decides the values of places that are not there.
    meaning: u64,
    /// Has the result used such a value?
    unknown: Cell<bool>,
    /// Has it evaluated a `nondet` in a value?
    chosen: Cell<bool>,
    /// For an observation or a trace, one execution is enough. So `any` and `nondet` can leave out what fails, and go on with the others.
    lenient: bool,
    failed: Cell<bool>,
    /// An `assert` is only a condition.
    plain: bool,
    work: Cell<usize>,
}

/// Apalache always rounds to 0 for these.
fn only_numbers(q: &Q) -> bool {
    match q {
        Q::Op("iadd" | "isub" | "imul", a) => a.iter().all(only_numbers),
        q => matches!(q, Q::Int(_)),
    }
}

fn int(v: Val) -> i64 {
    let Val::Int(i) = v else { panic!("not a number: {v:?}") };
    i
}
fn boolean(v: Val) -> bool {
    let Val::Bool(b) = v else { panic!("not a boolean: {v:?}") };
    b
}
fn set(v: Val) -> BTreeSet<Val> {
    let Val::Set(s) = v else { panic!("not a set: {v:?}") };
    s
}
fn list(v: Val) -> Vec<Val> {
    let Val::Seq(s) = v else { panic!("not a list: {v:?}") };
    s
}
fn map(v: Val) -> BTreeMap<Val, Val> {
    let Val::Fun(f) = v else { panic!("not a map: {v:?}") };
    f
}
fn record(v: Val) -> BTreeMap<String, Val> {
    let Val::Rec(r) = v else { panic!("not a record: {v:?}") };
    r
}
fn none() -> Val {
    Val::Var("None".into(), Box::new(Val::Rec([("tag".into(), Val::Str("UNIT".into()))].into())))
}
fn some(v: Val) -> Val {
    Val::Var("Some".into(), Box::new(v))
}
fn numbers(r: &mut Random) -> Vec<Val> {
    (0..r.range(0, 3)).map(|_| Val::Int(r.range(-4, 7))).collect()
}

impl<'a> World<'a> {
    fn unknown(&self, t: T, what: &[&Val]) -> Val {
        self.unknown.set(true);
        let mut h = DefaultHasher::new();
        (self.meaning, t, format!("{what:?}")).hash(&mut h);
        let r = &mut Random::new(h.finish());
        match t {
            T::List => Val::Seq(numbers(r)),
            T::Map => Val::Fun(numbers(r).into_iter().zip(numbers(r)).collect()),
            _ => Val::Int(r.range(-4, 7)),
        }
    }

    fn find(&self, n: &str, names: &Names<'a>) -> Option<Meaning<'a>> {
        let mut at = names;
        while let Some(b) = at {
            if b.0 == n {
                return Some(b.1.clone());
            }
            at = &b.2;
        }
        self.defs.get(n).map(|d| Meaning::Code { action: d.kind == "action", params: &d.params, body: &d.body, names: None })
    }

    /// The names inside of a definition that is called. The arguments come first.
    fn call(&self, f: &str, args: &'a [Q], names: &Names<'a>, at: (&State, &State)) -> Res<(bool, &'a Q, Names<'a>)> {
        let Some(Meaning::Code { action, params, body, names: mut inner }) = self.find(f, names) else { panic!("no definition {f}") };
        for (p, a) in params.iter().zip(args) {
            let m = match a {
                Q::Act(a) => Meaning::Code { action: true, params: &[], body: a, names: names.clone() },
                a if self.early(a, names) => Meaning::Early(self.eval(a, names, at)?),
                a => Meaning::Value(self.eval(a, names, at)?),
            };
            inner = bind(p, m, &inner);
        }
        Ok((action, body, inner))
    }

    fn bool(&self, q: &'a Q, names: &Names<'a>, at: (&State, &State)) -> Res<bool> {
        self.eval(q, names, at).map(boolean)
    }

    /// `at`: the state, and the next one as far as it is known
    fn eval(&self, q: &'a Q, names: &Names<'a>, at: (&State, &State)) -> Res<Val> {
        self.work.set(self.work.get() + 1);
        if self.work.get() > 3_000_000 {
            return Err(Stop::TooLarge);
        }
        let v = |q: &'a Q| self.eval(q, names, at);
        Ok(match q {
            Q::Int(i) => Val::Int(*i),
            Q::Bool(b) => Val::Bool(*b),
            Q::Name(n) => match self.find(n, names) {
                Some(Meaning::Value(v) | Meaning::Early(v)) => v,
                Some(Meaning::Code { body, names, .. }) => self.eval(body, &names, at)?,
                None => at.0.get(n).unwrap_or_else(|| panic!("no value for {n}")).clone(),
            },
            Q::Op("and", a) => Val::Bool(self.bool(&a[0], names, at)? && self.bool(&a[1], names, at)?),
            Q::Op("or", a) => Val::Bool(self.bool(&a[0], names, at)? || self.bool(&a[1], names, at)?),
            Q::Op("implies", a) => Val::Bool(!self.bool(&a[0], names, at)? || self.bool(&a[1], names, at)?),
            Q::Op("ite", a) => return v(&a[if self.bool(&a[0], names, at)? { 1 } else { 2 }]),
            Q::Op("next", a) => {
                let Q::Name(x) = &a[0] else { panic!("next of a value") };
                at.1[x].clone()
            }
            Q::Op(o @ ("idiv" | "imod"), a) if self.round == EARLY && a.iter().all(|a| self.early(a, names)) || self.round == 0 && a.iter().all(only_numbers) => {
                let (x, y) = (int(v(&a[0])?), int(v(&a[1])?));
                if y == 0 {
                    return self.apply(o, vec![Val::Int(x), Val::Int(y)]);
                }
                Val::Int(if *o == "idiv" { x / y } else { x % y })
            }
            Q::Op(o, a) => self.apply(o, a.iter().map(v).collect::<Res<_>>()?)?,
            Q::Each(o, s, x, b) => {
                let early = matches!(&**s, Q::Op("Set", a) if a.iter().any(|a| self.early(a, names)));
                let s = set(v(s)?);
                let element = |e: &Val| if early { Meaning::Early(e.clone()) } else { Meaning::Value(e.clone()) };
                // Each element can be the first one, so an `assert` that fails for one of them always counts.
                let each = |e: &Val| Ok((e.clone(), self.eval(b, &bind(x, element(e), names), at)?));
                let r: Vec<(Val, Val)> = s.iter().map(each).collect::<Res<_>>()?;
                match *o {
                    "exists" => Val::Bool(r.into_iter().any(|p| boolean(p.1))),
                    "forall" => Val::Bool(r.into_iter().all(|p| boolean(p.1))),
                    "filter" => Val::Set(r.into_iter().filter(|p| boolean(p.1.clone())).map(|p| p.0).collect()),
                    "map" => Val::Set(r.into_iter().map(|p| p.1).collect()),
                    "mapBy" => Val::Fun(r.into_iter().collect()),
                    _ => panic!("unknown operator {o}"),
                }
            }
            Q::Fold(s, z, [a, b], f) => {
                let (s, mut r) = (set(v(s)?), v(z)?);
                for e in s {
                    r = self.eval(f, &bind(b, Meaning::Value(e), &bind(a, Meaning::Value(r), names)), at)?;
                }
                r
            }
            Q::SetBy(m, k, x, b) => {
                let (m, k) = (v(m)?, v(k)?);
                let old = self.apply("get", vec![m.clone(), k.clone()])?;
                let new = self.eval(b, &bind(x, Meaning::Value(old), names), at)?;
                self.apply("set", vec![m, k, new])?
            }
            // As a condition in an action, where each element is a step of its own
            Q::Let(d, b) if d.kind == "nondet" => {
                self.chosen.set(true);
                let all = set(v(&d.body)?);
                let each = all.into_iter().map(|e| self.bool(b, &bind(&d.name, Meaning::Value(e), names), at));
                Val::Bool(each.collect::<Res<Vec<_>>>()?.contains(&true))
            }
            Q::Let(d, b) => return self.eval(b, &self.local(d, names), at),
            Q::Call(f, a) => {
                let (_, body, names) = self.call(f, a, names, at)?;
                self.eval(body, &names, at)?
            }
            Q::Match(w, case, other) => match (v(w)?, case) {
                (Val::Var(tag, e), Some((x, b))) if tag == "Some" => self.eval(b, &bind(x, Meaning::Value(*e), names), at)?,
                _ => v(other)?,
            },
            Q::Act(_) | Q::Assign(..) | Q::All(_) | Q::Any(_) => panic!("an action as a value: {q:?}"),
        })
    }

    /// Can Apalache make a number of this before its search? It can do more than that.
    fn early(&self, q: &'a Q, names: &Names<'a>) -> bool {
        match q {
            Q::Int(_) => true,
            Q::Name(n) => match self.find(n, names) {
                Some(Meaning::Early(_)) => true,
                Some(Meaning::Code { action: false, body, names, .. }) => self.early(body, &names),
                _ => false,
            },
            Q::Op("imul", a) if a.iter().any(|a| matches!(a, Q::Int(0))) => true,
            Q::Op("isub" | "idiv", a) if show(&a[0]) == show(&a[1]) => true,
            Q::Op("iadd" | "isub" | "imul", a) => a.iter().all(|a| self.early(a, names)),
            // If it knows the condition
            Q::Op("ite", a) => a[1..].iter().any(|a| self.early(a, names)),
            _ => false,
        }
    }

    fn local(&self, d: &'a Def, names: &Names<'a>) -> Names<'a> {
        let m = Meaning::Code { action: d.kind == "action", params: &d.params, body: &d.body, names: names.clone() };
        bind(&d.name, m, names)
    }

    fn apply(&self, o: &str, mut a: Vec<Val>) -> Res<Val> {
        let n = |i: usize| int(a[i].clone());
        let number = |i: Option<i64>| i.filter(|i| i.abs() < 1 << 40).map(Val::Int).ok_or(Stop::TooLarge);
        let place = |i: i64, l: &[Val]| usize::try_from(i).ok().filter(|i| *i < l.len());
        Ok(match o {
            "assert" if a[0] == Val::Bool(false) && !self.plain => return Err(Stop::Assert),
            "assert" => a.remove(0),
            "not" => Val::Bool(a[0] == Val::Bool(false)),
            "eq" | "iff" => Val::Bool(a[0] == a[1]),
            "neq" => Val::Bool(a[0] != a[1]),
            "iadd" => number(n(0).checked_add(n(1)))?,
            "isub" => number(n(0).checked_sub(n(1)))?,
            "imul" => number(n(0).checked_mul(n(1)))?,
            "idiv" | "imod" if n(1) == 0 => self.unknown(T::Int, &[&a[0]]),
            "idiv" | "imod" => {
                let (x, y) = (n(0), n(1));
                let div = match self.round {
                    0 | EARLY | TRACE => x.div_euclid(y),
                    1 => x / y,
                    _ => x.div_euclid(y) - (y < 0 && x % y != 0) as i64,
                };
                match o {
                    "idiv" => Val::Int(div),
                    // TLC stops.
                    _ if self.round == 2 && y < 0 => self.unknown(T::Int, &[&a[0], &a[1]]),
                    _ => Val::Int(x - div * y),
                }
            }
            "ilt" => Val::Bool(n(0) < n(1)),
            "ilte" => Val::Bool(n(0) <= n(1)),
            "Set" => Val::Set(a.into_iter().collect()),
            "to" if n(1) - n(0) > 50 => return Err(Stop::TooLarge),
            "to" => Val::Set((n(0)..=n(1)).map(Val::Int).collect()),
            "size" => Val::Int(set(a.remove(0)).len() as i64),
            "contains" => Val::Bool(set(a[0].clone()).contains(&a[1])),
            "subseteq" => Val::Bool(set(a[0].clone()).is_subset(&set(a[1].clone()))),
            "union" => Val::Set(&set(a[0].clone()) | &set(a[1].clone())),
            "intersect" => Val::Set(&set(a[0].clone()) & &set(a[1].clone())),
            "exclude" => Val::Set(&set(a[0].clone()) - &set(a[1].clone())),
            "List" => Val::Seq(a),
            "length" => Val::Int(list(a.remove(0)).len() as i64),
            "append" => {
                let (e, mut l) = (a.remove(1), list(a.remove(0)));
                l.push(e);
                if l.len() > 12 {
                    return Err(Stop::TooLarge);
                }
                Val::Seq(l)
            }
            "nth" => {
                let l = list(a[0].clone());
                place(n(1), &l).map_or_else(|| self.unknown(T::Int, &[&a[0], &a[1]]), |i| l[i].clone())
            }
            "head" => list(a[0].clone()).first().cloned().unwrap_or_else(|| self.unknown(T::Int, &[&a[0]])),
            "tail" => match list(a[0].clone()).split_first() {
                Some((_, l)) => Val::Seq(l.to_vec()),
                None => self.unknown(T::List, &[&a[0]]),
            },
            "replaceAt" => {
                let mut l = list(a[0].clone());
                match place(n(1), &l) {
                    Some(i) => l[i] = a[2].clone(),
                    None => return Ok(self.unknown(T::List, &[&a[0], &a[1], &a[2]])),
                }
                Val::Seq(l)
            }
            "slice" => {
                let (l, i, j) = (list(a[0].clone()), n(1), n(2));
                let fine = 0 <= i && i <= j && j <= l.len() as i64;
                if fine { Val::Seq(l[i as usize..j as usize].to_vec()) } else { self.unknown(T::List, &[&a[0], &a[1], &a[2]]) }
            }
            "range" if n(1) - n(0) > 12 => return Err(Stop::TooLarge),
            "range" if n(1) < n(0) => self.unknown(T::List, &[&a[0], &a[1]]),
            "range" => Val::Seq((n(0)..n(1)).map(Val::Int).collect()),
            "Map" => Val::Fun(a.chunks(2).map(|p| (p[0].clone(), p[1].clone())).collect()),
            "keys" => Val::Set(map(a.remove(0)).into_keys().collect()),
            "get" => map(a[0].clone()).get(&a[1]).cloned().unwrap_or_else(|| self.unknown(T::Int, &[&a[0], &a[1]])),
            "set" | "put" => {
                let mut f = map(a[0].clone());
                if f.insert(a[1].clone(), a[2].clone()).is_none() && o == "set" {
                    return Ok(self.unknown(T::Map, &[&a[0], &a[1], &a[2]]));
                }
                Val::Fun(f)
            }
            "Some" => some(a.remove(0)),
            "None" => none(),
            "Tup" => Val::Tup(a),
            "Rec" => Val::Rec(["a", "b"].map(String::from).into_iter().zip(a).collect()),
            ".a" | ".b" => record(a.remove(0)).remove(&o[1..]).unwrap(),
            "with a" => {
                let mut r = record(a.remove(0));
                r.insert("a".into(), a.remove(0));
                Val::Rec(r)
            }
            _ => panic!("unknown operator {o}"),
        })
    }

    /// All ways to go on with the next state.
    fn act(&self, q: &'a Q, names: &Names<'a>, s: &State, next: State) -> Res<Vec<State>> {
        let at = (s, &next);
        match q {
            Q::Assign(x, e) => {
                let v = self.eval(e, names, at)?;
                let mut next = next;
                assert!(next.insert(x.to_string(), v).is_none(), "{x} gets two values");
                Ok(vec![next])
            }
            Q::All(a) => {
                let mut r = vec![next];
                for x in a {
                    r = r.into_iter().map(|n| self.act(x, names, s, n)).collect::<Res<Vec<_>>>()?.concat();
                }
                Ok(r)
            }
            Q::Any(a) => self.each_way(a.iter().map(|x| self.act(x, names, s, next.clone()))),
            Q::Act(a) => self.act(a, names, s, next),
            Q::Op("ite", a) => self.act(&a[if self.bool(&a[0], names, at)? { 1 } else { 2 }], names, s, next),
            Q::Let(d, b) if d.kind == "nondet" => {
                let choices = set(self.eval(&d.body, names, at)?);
                self.each_way(choices.into_iter().map(|e| self.act(b, &bind(&d.name, Meaning::Value(e), names), s, next.clone())))
            }
            Q::Let(d, b) => self.act(b, &self.local(d, names), s, next),
            Q::Match(w, case, other) => match (self.eval(w, names, at)?, case) {
                (Val::Var(tag, e), Some((x, b))) if tag == "Some" => self.act(b, &bind(x, Meaning::Value(*e), names), s, next),
                _ => self.act(other, names, s, next),
            },
            Q::Name(n) => match self.find(n, names) {
                Some(Meaning::Code { action: true, body, names, .. }) => self.act(body, &names, s, next),
                _ => Ok(if self.bool(q, names, at)? { vec![next] } else { vec![] }),
            },
            Q::Call(f, a) => match self.call(f, a, names, at)? {
                (true, body, names) => self.act(body, &names, s, next),
                (false, body, names) => Ok(if self.bool(body, &names, at)? { vec![next] } else { vec![] }),
            },
            _ => Ok(if self.bool(q, names, at)? { vec![next] } else { vec![] }),
        }
    }

    fn each_way(&self, ways: impl Iterator<Item = Res<Vec<State>>>) -> Res<Vec<State>> {
        let fine = |w: &Res<Vec<State>>| {
            let fails = self.lenient && *w == Err(Stop::Assert);
            self.failed.set(self.failed.get() || fails);
            !fails
        };
        Ok(ways.filter(fine).collect::<Res<Vec<_>>>()?.concat())
    }

    fn body(&self, n: &str) -> &'a Q {
        &self.defs[n].body
    }
    fn next(&self, step: &str, s: &State) -> Res<BTreeSet<State>> {
        Ok(self.each_way([self.act(self.body(step), &None, s, State::new())].into_iter())?.into_iter().collect())
    }
    fn holds(&self, n: &str, s: &State) -> Res<bool> {
        self.bool(self.body(n), &None, (s, s))
    }

    fn search(&self, k: &Check, length: usize) -> Res<Answer> {
        let mut layer = self.next("init", &State::new())?;
        for step in 0..=length {
            for s in layer.iter().filter(|_| k.goal != Goal::Steps) {
                match self.holds(&k.what, s) {
                    // Nothing says what the result is, except that it is not "no error".
                    Err(Stop::Assert) => return Ok(Answer::Undecided),
                    holds if holds? == (k.goal == Goal::Observe) => return Ok(Answer::Violation(step)),
                    _ => (),
                }
            }
            if step == length {
                break;
            }
            let mut next = BTreeSet::new();
            for s in &layer {
                match self.next(&k.step, s) {
                    Err(Stop::Assert) => return Ok(Answer::Fails(step)),
                    more => next.extend(more?),
                }
            }
            if k.goal == Goal::Steps {
                for (s, n) in layer.iter().flat_map(|s| next.iter().map(move |n| (s, n))) {
                    if self.next(&k.step, s)?.contains(n) && !self.keeps(k, s, n)? {
                        return Ok(Answer::Violation(step + 1));
                    }
                }
            }
            if next.len() > 800 {
                return Err(Stop::TooLarge);
            }
            layer = next;
            if layer.is_empty() {
                return Ok(if self.failed.get() { Answer::Fails(step) } else if k.deadlock { Answer::Deadlock(step) } else { Answer::Ok });
            }
        }
        Ok(if self.failed.get() { Answer::Fails(length) } else { Answer::Ok })
    }

    /// Is the step from `s` to `n` one that the temporal property allows?
    fn keeps(&self, k: &Check, s: &State, n: &State) -> Res<bool> {
        if k.keep.iter().all(|x| s[*x] == n[*x]) {
            return Ok(true);
        }
        let q = self.body(&k.what);
        Ok(match self.defs[&k.what].kind {
            "action" => self.act(q, &None, s, State::new())?.contains(n),
            _ => self.bool(q, &None, (s, n))?,
        })
    }

    fn induction(&self, k: &Check, typed: &[State]) -> Res<Answer> {
        let assumed = World { plain: true, unknown: Cell::new(false), chosen: Cell::new(false), failed: Cell::new(false), work: Cell::new(0), ..*self };
        for s in self.next("init", &State::new())? {
            if !typed.contains(&s) || !assumed.holds(&k.inductive, &s)? {
                return Ok(Answer::NotAtStart);
            }
        }
        let mut r = Answer::Ok;
        for s in typed {
            if !assumed.holds(&k.inductive, s)? {
                continue;
            }
            match self.holds(&k.what, s) {
                Ok(true) => (),
                Ok(false) => r = Answer::NotImplied,
                Err(Stop::Assert) => return Ok(Answer::Undecided),
                Err(e) => return Err(e),
            }
            match self.next(&k.step, s) {
                Err(Stop::Assert) => r = Answer::Fails(0),
                next => {
                    for n in next? {
                        if !typed.contains(&n) || !assumed.holds(&k.inductive, &n)? {
                            r = Answer::NotKept;
                        }
                    }
                }
            }
        }
        self.unknown.set(self.unknown.get() || assumed.unknown.get());
        self.chosen.set(self.chosen.get() || assumed.chosen.get());
        Ok(r)
    }

    /// What is wrong with a trace, if anything
    fn replay(&self, k: &Check, trace: &[State], got: &str) -> Res<Option<String>> {
        if !self.next("init", &State::new())?.contains(&trace[0]) {
            return Ok(Some("the first state is not initial".into()));
        }
        for (i, s) in trace.windows(2).enumerate() {
            if !self.next(&k.step, &s[0])?.contains(&s[1]) {
                return Ok(Some(format!("step {} is not possible", i + 1)));
            }
        }
        let last = trace.last().unwrap();
        let right = match got {
            "assert" => self.next(&k.step, last) == Err(Stop::Assert),
            "deadlock" => true,
            // An `assert` of the property that fails is wrong, too.
            _ if k.goal == Goal::Steps => trace.windows(2).any(|s| matches!(self.keeps(k, &s[0], &s[1]), Ok(false) | Err(Stop::Assert))),
            _ => match self.holds(&k.what, last) {
                Err(Stop::Assert) => k.goal == Goal::Keep,
                holds => holds? == (k.goal == Goal::Observe),
            },
        };
        Ok((!right).then(|| format!("the trace does not show the {got}")))
    }
}

/// All states that `typed` allows
fn typed() -> Vec<State> {
    let nums = |r: std::ops::RangeInclusive<i64>| r.map(Val::Int).collect::<Vec<_>>();
    let lists = [vec![], vec![1], vec![1, 2]].map(|l: Vec<i64>| Val::Seq(l.into_iter().map(Val::Int).collect()));
    let maps = [0, 1].map(|v| Val::Fun([(Val::Int(1), Val::Int(v))].into()));
    let sets = [vec![], vec![0], vec![1], vec![0, 1]].map(|l: Vec<i64>| Val::Set(l.into_iter().map(Val::Int).collect()));
    let records = [0, 1].map(|i| Val::Rec([("a".into(), Val::Int(i)), ("b".into(), Val::Int(1))].into())).into();
    let options = [nums(0..=3), nums(0..=2), sets.into(), lists.into(), maps.into(), vec![none(), some(Val::Int(0)), some(Val::Int(1))], records];
    let mut r = vec![State::new()];
    for ((x, _), vs) in VARS.iter().zip(options) {
        r = r.iter().flat_map(|s| vs.iter().map(move |v| s.clone().into_iter().chain([(x.to_string(), v.clone())]).collect())).collect();
    }
    r
}
const TYPED: &str = "x.in(0.to(3)) and y.in(0.to(2)) and s.in(Set(0, 1).powerset()) and l.in(Set([], [1], [1, 2])) \
                     and m.in(Set(1).setOfMaps(Set(0, 1))) and o.in(Set(None, Some(0), Some(1))) \
                     and v.in(Set({ a: 0, b: 1 }, { a: 1, b: 1 }))";

// ---- Random specs

#[derive(Clone, Copy, Debug, PartialEq)]
enum Goal {
    Keep,
    Observe,
    /// The steps of a temporal property
    Steps,
}

/// What to ask about a file: names of its definitions, and the options.
#[derive(Debug)]
struct Check {
    step: String,
    what: String,
    goal: Goal,
    deadlock: bool,
    /// The variables that `orKeep` has
    keep: Vec<&'static str>,
    temporal: Option<String>,
    inductive: String,
    length: usize,
    /// The result has to be "unsupported".
    refuse: bool,
    /// The same if the search evaluates a `nondet` in a value. If not, nothing may have noticed the definition that has it.
    refuse_used: bool,
    /// Because of a `nondet` in a value
    refuse_nondet: bool,
    /// An argument has a `nondet`, but nothing uses it. Then there is no need to refuse that.
    dropped: bool,
    /// The result may be "unsupported".
    may_refuse: bool,
    /// Something in it can have a division of a negative number. Then rapalache can leave out a part that is not sure, and find
    /// the same mistake later.
    division: bool,
}

#[derive(Clone)]
enum Param {
    Value(T),
    Action,
}
#[derive(Clone)]
enum Kind {
    Value(T),
    /// The type is `None` for an action.
    Def(Vec<Param>, Option<T>),
    /// It cannot be used here.
    Hidden,
}
type Scope = Vec<(String, Kind)>;

#[derive(Clone, Copy, Default)]
struct Flags {
    asserts: bool,
    places: bool,
    division: bool,
    nondet: bool,
}

/// Where a definition needs a `nondet`
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Choice {
    /// Nowhere, or where each element is a step of its own
    No,
    /// In an action or a condition that is an argument: it depends on what the other action does with it
    Argument,
    /// In a value. This has to be refused.
    Value,
}

fn parts(q: &Q) -> Vec<&Q> {
    match q {
        Q::Int(_) | Q::Bool(_) | Q::Name(_) => vec![],
        Q::Op(_, a) | Q::Call(_, a) | Q::All(a) | Q::Any(a) => a.iter().collect(),
        Q::Each(_, s, _, b) => vec![s, b],
        Q::Fold(s, z, _, f) => vec![s, z, f],
        Q::SetBy(m, k, _, b) => vec![m, k, b],
        Q::Let(d, b) => vec![&d.body, b],
        Q::Match(v, a, b) => [&**v, b].into_iter().chain(a.as_ref().map(|a| &*a.1)).collect(),
        Q::Act(a) | Q::Assign(_, a) => vec![a],
    }
}

fn uses(q: &Q, name: &str) -> bool {
    matches!(q, Q::Name(n) | Q::Call(n, _) if n == name) || parts(q).into_iter().any(|x| uses(x, name))
}

struct Gen {
    r: Random,
    defs: BTreeMap<String, Def>,
    /// The definitions of the module that can be used now
    top: Scope,
    now: Flags,
    /// Steps that often stay in the states of `typed`, for an inductive invariant
    tame: bool,
}

fn op(o: &'static str, a: Vec<Q>) -> Q {
    Q::Op(o, a)
}
fn bx(q: Q) -> Box<Q> {
    Box::new(q)
}

const ALL: [T; 7] = [T::Int, T::Bool, T::Set, T::List, T::Map, T::Opt, T::Rec];

impl Gen {
    /// A name that nothing around has. The same names come back in other places.
    fn fresh(&mut self, scope: &Scope) -> String {
        let skip = self.r.range(0, 1) as usize;
        let letters = || ('a'..='k').chain('p'..='r').map(String::from);
        let more = (1..).flat_map(|i| letters().map(move |n| format!("{n}{i}")));
        letters().chain(more).filter(|n| scope.iter().all(|e| e.0 != *n)).nth(skip).unwrap()
    }

    fn value_name(&mut self, t: T, scope: &Scope) -> Option<Q> {
        let mut names: Vec<String> = vec![];
        for (n, k) in scope {
            if matches!(k, Kind::Value(u) if *u == t) {
                names.extend([n.clone(), n.clone()]);
            }
        }
        names.extend(VARS.iter().filter(|v| v.1 == t && !self.initial(scope)).map(|v| v.0.to_string()));
        (!names.is_empty()).then(|| Q::Name(self.r.pick(&names)))
    }
    /// In `init`, the variables have no value yet.
    fn initial(&self, scope: &Scope) -> bool {
        scope.first().is_some_and(|e| e.0 == "init")
    }

    fn leaf(&mut self, t: T, scope: &Scope) -> Q {
        if self.r.chance(0.7) {
            if let Some(q) = self.value_name(t, scope) {
                return q;
            }
        }
        let n = self.r.range(1, 2);
        match t {
            // So that an inductive invariant can hold at the start
            T::Int if self.initial(scope) => Q::Int(self.r.range(0, 1)),
            T::Int => Q::Int(self.r.range(-1, 3)),
            T::Bool => Q::Bool(self.r.chance(0.6)),
            T::Set => op("Set", (0..n).map(|_| self.leaf(T::Int, scope)).collect()),
            T::List => op("List", (0..n).map(|_| self.leaf(T::Int, scope)).collect()),
            T::Map => op("Map", vec![Q::Int(1), self.leaf(T::Int, scope), Q::Int(2), self.leaf(T::Int, scope)]),
            T::Opt if self.r.chance(0.4) => op("None", vec![]),
            T::Opt => op("Some", vec![self.leaf(T::Int, scope)]),
            T::Rec => op("Rec", vec![self.leaf(T::Int, scope), self.leaf(T::Int, scope)]),
        }
    }

    fn exs(&mut self, ts: &[T], scope: &Scope, d: i32) -> Vec<Q> {
        ts.iter().map(|t| self.ex(*t, scope, d)).collect()
    }

    /// A condition that often holds at first, and not always later
    fn condition(&mut self, scope: &Scope, d: i32) -> Q {
        if self.now.asserts && self.r.chance(0.15) {
            let a = op("assert", vec![self.condition(scope, d - 1)]);
            return if self.r.chance(0.4) { op("not", vec![a]) } else { a };
        }
        if self.r.chance(0.35) {
            return self.ex(T::Bool, scope, d);
        }
        if self.now.division && self.r.chance(0.7) {
            return self.rounded(scope, d, 0);
        }
        let x = match self.r.chance(0.6) {
            true => self.value_name(T::Int, scope).unwrap_or(Q::Int(1)),
            false => self.ex(T::Int, scope, d.min(1)),
        };
        let n = Q::Int(self.r.range(1, 5));
        match self.r.range(0, 3) {
            0 => op("neq", vec![x, n]),
            1 => op("not", vec![op("eq", vec![x, n])]),
            _ => op("ilt", vec![x, n]),
        }
    }

    /// The definition of a value, with its kind for the names that come after it
    fn definition(&mut self, scope: &Scope, d: i32, action: bool) -> (Def, Kind) {
        let name = self.fresh(scope);
        let mut inner = scope.clone();
        inner.push((name.clone(), Kind::Hidden));
        let (mut params, mut kinds) = (vec![], vec![]);
        for _ in 0..self.r.pick(&[0, 0, 1, 2]) {
            let n = self.fresh(&inner);
            let k = if action && self.r.chance(0.3) { Param::Action } else { Param::Value(self.r.pick(&[T::Int, T::Int, T::Bool, T::Set, T::Opt])) };
            let seen = match &k {
                Param::Value(t) => Kind::Value(*t),
                Param::Action => Kind::Def(vec![], None),
            };
            inner.push((n.clone(), seen));
            params.push(n);
            kinds.push(k);
        }
        let t = self.r.pick(&[T::Int, T::Int, T::Bool, T::Bool, T::Set, T::List, T::Map, T::Opt]);
        let body = if action { self.action(&inner, d) } else { self.ex(t, &inner, d) };
        let kind = match (action, params.is_empty()) {
            (true, _) => "action",
            (_, true) => "val",
            _ => "def",
        };
        let mut types: Vec<T> = kinds.iter().map(|k| if let Param::Value(t) = k { *t } else { T::Bool }).collect();
        if !types.is_empty() {
            types.push(if action { T::Bool } else { t });
        }
        let seen = if !action && params.is_empty() { Kind::Value(t) } else { Kind::Def(kinds, (!action).then_some(t)) };
        (Def { kind, name, params, types, body }, seen)
    }

    /// A call of a definition, of an action if `t` is `None`
    fn call(&mut self, t: Option<T>, scope: &Scope, d: i32) -> Option<Q> {
        let fits = |k: &Kind| matches!(k, Kind::Def(_, u) if *u == t) || matches!((k, t), (Kind::Value(u), Some(t)) if *u == t);
        let mut found: Scope = scope.iter().filter(|e| fits(&e.1)).cloned().collect();
        found.extend(found.clone());
        if !self.initial(scope) {
            found.extend(self.top.iter().filter(|e| fits(&e.1)).cloned());
        }
        if found.is_empty() {
            return None;
        }
        let (f, k) = self.r.pick(&found);
        let Kind::Def(ps, _) = k else { return Some(Q::Name(f)) };
        if ps.is_empty() {
            return Some(Q::Name(f));
        }
        let arg = |p: &Param| match p {
            Param::Value(T::Bool) => self.condition(scope, d - 1),
            Param::Value(t) => self.ex(*t, scope, d - 1),
            Param::Action => Q::Act(bx(self.action(scope, d - 2))),
        };
        Some(Q::Call(f, ps.iter().map(arg).collect()))
    }

    /// Apalache makes a number of some expressions with variables.
    fn hidden_number(&mut self, x: Q, n: i64, scope: &Scope) -> Q {
        let n = Q::Int(n);
        let zero = match self.r.range(0, 6) {
            0 => op("imul", vec![x, Q::Int(0)]),
            1 => op("imul", vec![Q::Int(0), x]),
            2 => op("isub", vec![x.clone(), x]),
            3 => {
                let x = op(self.r.pick(&[".a", ".b"]), vec![Q::Name("v".into())]);
                let x = if self.initial(scope) { Q::Int(1) } else { x };
                op("isub", vec![x.clone(), x])
            }
            4 => {
                // Mostly not 0
                let x = op("iadd", vec![x, Q::Int(5)]);
                op("isub", vec![op("idiv", vec![x.clone(), x]), Q::Int(1)])
            }
            5 => return op("ite", vec![op("ilt", vec![x.clone(), Q::Int(self.r.range(0, 3))]), n, x]),
            _ => Q::Int(0),
        };
        op("iadd", vec![zero, n])
    }

    /// Divisions for which the checkers, or two parts of one of them, do not agree. Those from 7 on have only one division.
    fn rounded(&mut self, scope: &Scope, d: i32, from: i64) -> Q {
        let (o, by, x) = self.division(scope, d.min(1), 2);
        let var = self.value_name(T::Int, scope).unwrap_or(Q::Int(1));
        let div = |o: &'static str, x: Q, by: i64| op(o, vec![x, Q::Int(by)]);
        match self.r.range(from, 9) {
            // The same division twice, but Apalache does not see what the second one divides.
            0 | 1 => op("eq", vec![div(o, x.clone(), by), div(o, op("nth", vec![op("List", vec![x]), Q::Int(0)]), by)]),
            // The same, but there the second one surely has a variable.
            2..=5 => {
                // So that the two are often the same number
                let (n, often) = (self.r.pick(&[-9, -7, -5]), self.r.range(0, 2));
                let steady = op("isub", vec![var, Q::Int(often - n)]);
                let x = self.value_name(T::Int, scope).unwrap_or(Q::Int(1));
                let x = self.hidden_number(x, n, scope);
                let same = |x: Q| op("implies", vec![op("eq", vec![x.clone(), steady.clone()]), op("eq", vec![div(o, x, by), div(o, steady.clone(), by)])]);
                if self.r.chance(0.7) {
                    return same(x);
                }
                let a = self.fresh(scope);
                Q::Each("forall", bx(op("Set", vec![x])), a.clone(), bx(same(Q::Name(a))))
            }
            // Two numbers that are negative. With variables, this is 4 for Apalache.
            6 => {
                let (i, j) = (self.r.range(-5, -1), self.r.range(-4, 0));
                op("eq", vec![div("idiv", op("iadd", vec![Q::Int(i), Q::Int(j)]), -2), Q::Int((i + j) / -2)])
            }
            // Only TLC rounds down here, and it stops for `%`.
            7 => {
                let x = op("iadd", vec![var, Q::Int(self.r.range(1, 4))]);
                op(self.r.pick(&["ilt", "neq", "eq", "ilte"]), vec![div("idiv", x, -2), Q::Int(self.r.range(-4, 0))])
            }
            8 => op("eq", vec![div("imod", op("imul", vec![var, Q::Int(2)]), -2), Q::Int(0)]),
            _ => {
                // With -3, -2 and -1 for the possible results of an odd number that is negative
                let x = div(self.r.pick(&["idiv", "idiv", "imod"]), op("isub", vec![var, Q::Int(self.r.range(2, 6))]), self.r.pick(&[2, 2, 3, -2]));
                op(self.r.pick(&["ilt", "neq", "eq", "ilte"]), vec![x, Q::Int(self.r.range(-3, 2))])
            }
        }
    }

    /// An operator, a divisor, and what to divide
    fn division(&mut self, scope: &Scope, e: i32, kinds: i64) -> (&'static str, i64, Q) {
        let (o, by) = (self.r.pick(&["idiv", "imod"]), self.r.pick(&[2, 3, 2, 3, -2]));
        let x = self.ex(T::Int, scope, e);
        let n = self.r.pick(&[-9, -7, -7, -5, -4, 3]);
        let x = if self.r.range(0, kinds) < 2 { self.hidden_number(x, n, scope) } else { x };
        (o, by, x)
    }

    fn ex(&mut self, t: T, scope: &Scope, d: i32) -> Q {
        if d <= 0 || self.r.chance(0.1) {
            return self.leaf(t, scope);
        }
        let e = d - 1;
        if self.now.nondet && t == T::Bool && self.r.chance(0.15) {
            return self.nondet(scope, e, |g, scope| g.condition(scope, e));
        }
        if self.r.chance(0.18) {
            if let Some(q) = self.call(Some(t), scope, d) {
                return q;
            }
        }
        if self.r.chance(0.08) {
            return op("ite", vec![self.condition(scope, e), self.ex(t, scope, e), self.ex(t, scope, e)]);
        }
        if self.r.chance(0.12) {
            return self.matching(scope, e, |g, scope| g.ex(t, scope, e));
        }
        if self.r.chance(0.12) {
            let (def, k) = self.definition(scope, e, false);
            let mut inner = scope.clone();
            inner.push((def.name.clone(), k));
            return Q::Let(Box::new(def), bx(self.ex(t, &inner, e)));
        }
        let places = self.now.places && self.r.chance(0.6);
        let k = self.r.range(0, 6);
        match t {
            T::Int if self.now.division && self.r.chance(0.5) => {
                let (o, by, x) = self.division(scope, e, 5);
                op(o, vec![x, Q::Int(by)])
            }
            T::Int if places => match k {
                0..=2 => op("get", vec![self.ex(T::Map, scope, e), Q::Int(self.r.range(1, 2))]),
                3 | 4 => op("nth", self.exs(&[T::List, T::Int], scope, e)),
                _ => op("head", self.exs(&[T::List], scope, e)),
            },
            T::Int => match k {
                0 | 1 => op("iadd", self.exs(&[T::Int; 2], scope, e)),
                2 => op("isub", self.exs(&[T::Int; 2], scope, e)),
                3 => op("imul", vec![self.ex(T::Int, scope, e), Q::Int(self.r.range(-1, 2))]),
                4 => op("size", self.exs(&[T::Set], scope, e)),
                5 if self.r.chance(0.5) => op("length", self.exs(&[T::List], scope, e)),
                5 => op(self.r.pick(&[".a", ".b"]), self.exs(&[T::Rec], scope, e)),
                _ => {
                    let a = self.fresh(scope);
                    let mut inner = scope.clone();
                    inner.push((a.clone(), Kind::Hidden));
                    let b = self.fresh(&inner);
                    inner.push((b.clone(), Kind::Value(T::Int)));
                    let (s, z) = (self.ex(T::Set, scope, e), self.leaf(T::Int, scope));
                    // A sum, so the order does not matter.
                    let f = op("iadd", vec![Q::Name(a.clone()), self.ex(T::Int, &inner, e - 1)]);
                    Q::Fold(bx(s), bx(z), [a, b], bx(f))
                }
            },
            T::Bool if self.now.asserts && self.r.chance(0.4) => op("assert", vec![self.condition(scope, e)]),
            T::Bool => match self.r.range(0, if self.now.asserts { 12 } else { 8 }) {
                0 => op("and", vec![self.condition(scope, e), self.condition(scope, e)]),
                1 => op("or", vec![self.condition(scope, e), self.condition(scope, e)]),
                2 => op(self.r.pick(&["implies", "iff"]), vec![self.condition(scope, e), self.condition(scope, e)]),
                3 => op("not", vec![self.condition(scope, e)]),
                4 => {
                    let u = self.r.pick(&ALL);
                    op(self.r.pick(&["eq", "neq"]), self.exs(&[u, u], scope, e))
                }
                5 => op("contains", self.exs(&[T::Set, T::Int], scope, e)),
                6 => op("subseteq", self.exs(&[T::Set, T::Set], scope, e)),
                _ => self.each(["exists", "forall"], T::Bool, scope, e),
            },
            T::Set => match k {
                0 => op("Set", self.exs(&[T::Int, T::Int], scope, e)),
                1 => op("to", vec![Q::Int(self.r.range(0, 1)), self.ex(T::Int, scope, e)]),
                2 => op(self.r.pick(&["union", "intersect", "exclude"]), self.exs(&[T::Set, T::Set], scope, e)),
                3 => op("keys", self.exs(&[T::Map], scope, e)),
                4 | 5 => self.each(["filter"; 2], T::Bool, scope, e),
                _ => self.each(["map"; 2], T::Int, scope, e),
            },
            T::List if places => match k {
                0 | 1 => op("tail", self.exs(&[T::List], scope, e)),
                2 | 3 => op("replaceAt", self.exs(&[T::List, T::Int, T::Int], scope, e)),
                4 | 5 => op("slice", vec![self.ex(T::List, scope, e), Q::Int(self.r.range(0, 1)), self.ex(T::Int, scope, e)]),
                _ => op("range", self.exs(&[T::Int, T::Int], scope, e)),
            },
            T::List if k < 3 => op("append", self.exs(&[T::List, T::Int], scope, e)),
            T::List => op("List", self.exs(&[T::Int, T::Int], scope, e)),
            T::Map if places && k < 4 => op("set", self.exs(&[T::Map, T::Int, T::Int], scope, e)),
            T::Map if places => {
                let (m, k, a) = (self.ex(T::Map, scope, e), self.leaf(T::Int, scope), self.fresh(scope));
                let mut inner = scope.clone();
                inner.push((a.clone(), Kind::Value(T::Int)));
                Q::SetBy(bx(m), bx(k), a, bx(self.ex(T::Int, &inner, e)))
            }
            T::Map if k < 3 => op("put", self.exs(&[T::Map, T::Int, T::Int], scope, e)),
            T::Map => self.each(["mapBy"; 2], T::Int, scope, e),
            T::Opt => op("Some", self.exs(&[T::Int], scope, e)),
            T::Rec if k < 4 => op("with a", self.exs(&[T::Rec, T::Int], scope, e)),
            T::Rec => op("Rec", self.exs(&[T::Int, T::Int], scope, e)),
        }
    }

    /// An operator that evaluates something for each element of a set
    fn each(&mut self, os: [&'static str; 2], t: T, scope: &Scope, d: i32) -> Q {
        let (mut s, a) = (self.ex(T::Set, scope, d), self.fresh(scope));
        let mut inner = scope.clone();
        inner.push((a.clone(), Kind::Value(T::Int)));
        let body = match t {
            T::Bool if self.now.asserts && self.r.chance(0.5) => {
                if self.r.chance(0.4) {
                    // What fails is sometimes not in the set.
                    let fine = op("neq", vec![Q::Name(a.clone()), Q::Int(self.r.range(0, 4))]);
                    s = Q::Each("filter", bx(s), a.clone(), bx(fine.clone()));
                    return Q::Each(self.r.pick(&os), bx(s), a, bx(op("assert", vec![fine])));
                }
                let small = op("neq", vec![Q::Name(a.clone()), Q::Int(self.r.range(0, 4))]);
                op("assert", vec![if self.r.chance(0.5) { small } else { self.condition(&inner, d) }])
            }
            T::Bool => self.condition(&inner, d),
            t => self.ex(t, &inner, d - 1),
        };
        Q::Each(self.r.pick(&os), bx(s), a, bx(body))
    }

    fn matching(&mut self, scope: &Scope, d: i32, arm: impl Fn(&mut Self, &Scope) -> Q) -> Q {
        let v = self.ex(T::Opt, scope, d);
        if self.r.chance(0.3) {
            return Q::Match(bx(v), None, bx(arm(self, scope)));
        }
        let a = self.fresh(scope);
        let mut inner = scope.clone();
        inner.push((a.clone(), Kind::Value(T::Int)));
        Q::Match(bx(v), Some((a, bx(arm(self, &inner)))), bx(arm(self, scope)))
    }

    fn nondet(&mut self, scope: &Scope, d: i32, rest: impl Fn(&mut Self, &Scope) -> Q) -> Q {
        let (name, body) = (self.fresh(scope), if self.r.chance(0.5) && !self.initial(scope) { self.ex(T::Set, scope, d) } else { op("to", vec![Q::Int(0), Q::Int(1 + !self.initial(scope) as i64)]) });
        let mut inner = scope.clone();
        inner.push((name.clone(), Kind::Value(T::Int)));
        Q::Let(Box::new(Def { kind: "nondet", name, params: vec![], types: vec![], body }), bx(rest(self, &inner)))
    }

    /// An action that gives a value to each variable
    fn action(&mut self, scope: &Scope, d: i32) -> Q {
        if d <= 0 || self.r.chance(0.25) {
            return self.assignments(scope, d);
        }
        let e = d - 1;
        match self.r.range(0, 11) {
            0..=2 => Q::Any((0..self.r.range(2, 3)).map(|_| self.action(scope, e)).collect()),
            3 | 4 => self.nondet(scope, e, |g, scope| g.action(scope, e)),
            5 | 6 => {
                let action = self.r.chance(0.6);
                let (def, k) = self.definition(scope, e, action);
                let mut inner = scope.clone();
                inner.push((def.name.clone(), k));
                let used = if action { self.call(None, &inner, e) } else { None };
                let rest = used.unwrap_or_else(|| self.action(&inner, e));
                Q::Let(Box::new(def), bx(rest))
            }
            7 => op("ite", vec![self.condition(scope, e), self.action(scope, e), self.action(scope, e)]),
            8 => self.matching(scope, e, |g, scope| g.action(scope, e)),
            9 => Q::All(vec![self.condition(scope, e), self.action(scope, e), self.condition(scope, e)]),
            _ => self.call(None, scope, e).unwrap_or_else(|| self.assignments(scope, e)),
        }
    }

    /// The step that only counts
    fn same(&mut self) -> Q {
        let new = |x: &str| if x == "x" { op("iadd", vec![Q::Name(x.into()), Q::Int(1)]) } else { Q::Name(x.into()) };
        Q::All(VARS.iter().map(|(x, _)| Q::Assign(x, bx(new(x)))).collect())
    }

    /// An invariant about a place that is sometimes not there
    fn placed(&mut self) -> Q {
        let x = Q::Name(self.r.pick(&["x", "x", "y"]).into());
        let (l, m, n) = (|| Q::Name("l".into()), || Q::Name("m".into()), Q::Int(self.r.range(0, 3)));
        let list = match self.r.range(0, 4) {
            0 | 1 => op("range", vec![op("iadd", vec![x, Q::Int(self.r.range(0, 2))]), n]),
            2 => op("slice", vec![l(), Q::Int(self.r.range(0, 1)), x]),
            3 => op("replaceAt", vec![l(), x, n]),
            _ => op("tail", vec![op("slice", vec![l(), Q::Int(0), x])]),
        };
        let new = op("set", vec![m(), Q::Name("x".into()), Q::Int(1)]);
        let (a, n) = match self.r.range(0, 4) {
            0 => (op("size", vec![op("keys", vec![new])]), 2),
            1 => (op("get", vec![m(), Q::Name("x".into())]), 2),
            _ => (op("length", vec![list]), self.r.range(1, 3)),
        };
        op(self.r.pick(&["ilt", "ilte"]), vec![a, Q::Int(n)])
    }

    /// An invariant with an `assert` that fails in few states, or in all of them
    fn asserting(&mut self) -> Q {
        if self.r.chance(0.6) {
            return self.each(["exists", "forall"], T::Bool, &vec![], 1);
        }
        let x = Q::Name(self.r.pick(&["x", "y"]).into());
        let n = Q::Int(self.r.range(-1, 4));
        if self.r.chance(0.3) {
            let [a, b] = ["a", "b"].map(String::from);
            let all = op("and", vec![Q::Name(a.clone()), op("assert", vec![op("ilt", vec![Q::Name(b.clone()), n])])]);
            return Q::Fold(bx(op("Set", vec![x])), bx(Q::Bool(true)), [a, b], bx(all));
        }
        let fails = op("assert", vec![op("ilt", vec![x, n])]);
        match self.r.range(0, 2) {
            0 => op("not", vec![fails]),
            1 => op("implies", vec![fails, self.condition(&vec![], 1)]),
            _ => op("eq", vec![fails, Q::Bool(false)]),
        }
    }

    fn assignments(&mut self, scope: &Scope, d: i32) -> Q {
        let d = d.max(1);
        let mut a = vec![];
        for (x, t) in VARS {
            if !self.initial(scope) && self.r.chance(0.12) {
                a.push(self.condition(scope, d));
            }
            let old = || Q::Name(x.into());
            let simple = self.initial(scope) || self.r.chance(if self.tame { 0.9 } else { 0.6 });
            let v = match t {
                _ if !simple => self.ex(t, scope, d),
                _ if self.initial(scope) => match t {
                    T::Int => self.leaf(T::Int, scope),
                    T::List => op("List", vec![Q::Int(1), Q::Int(2)]),
                    T::Map => op("Map", vec![Q::Int(1), self.leaf(T::Int, scope)]),
                    T::Rec => op("Rec", vec![self.leaf(T::Int, scope), Q::Int(1)]),
                    t => self.leaf(t, scope),
                },
                T::Int if x == "x" && self.tame => {
                    op("ite", vec![op("ilt", vec![old(), Q::Int(3)]), op("iadd", vec![old(), Q::Int(1)]), Q::Int(0)])
                }
                T::Int if x == "x" => op("iadd", vec![old(), Q::Int(1)]),
                _ => old(),
            };
            a.push(Q::Assign(x, bx(v)));
        }
        Q::All(a)
    }

    /// `all`: also in the definitions of the module that `q` uses
    fn has_nondet(&self, q: &Q, all: bool) -> bool {
        let used = match q {
            Q::Let(d, _) if d.kind == "nondet" => return true,
            Q::Name(f) | Q::Call(f, _) if all => self.defs.get(f),
            _ => None,
        };
        used.is_some_and(|d| self.has_nondet(&d.body, all)) || parts(q).into_iter().any(|x| self.has_nondet(x, all))
    }
    /// Is there an argument with a `nondet` for a parameter that nothing uses? `local` has the definitions around `q`.
    fn drops_nondet<'a>(&'a self, q: &'a Q, local: &[&'a Def]) -> bool {
        let here = match q {
            Q::Call(f, args) => match local.iter().rev().copied().find(|d| d.name == *f).or_else(|| self.defs.get(f)) {
                Some(d) => {
                    let dropped = d.params.iter().zip(args).any(|(p, a)| !uses(&d.body, p) && self.has_nondet(a, true));
                    dropped || self.defs.contains_key(f) && self.drops_nondet(&d.body, &[])
                }
                None => false,
            },
            Q::Name(f) => self.defs.get(f).is_some_and(|d| self.drops_nondet(&d.body, &[])),
            Q::Let(d, b) => {
                let inner: Vec<&Def> = local.iter().copied().chain([&**d]).collect();
                return self.drops_nondet(&d.body, local) || self.drops_nondet(b, &inner);
            }
            _ => false,
        };
        here || parts(q).into_iter().any(|x| self.drops_nondet(x, local))
    }
    fn choice_in(&self, d: &Def, all: bool) -> Choice {
        if d.kind == "action" { self.choice(&d.body, all) } else { self.in_value(&d.body, all) }
    }
    fn in_value(&self, q: &Q, all: bool) -> Choice {
        if self.has_nondet(q, all) { Choice::Value } else { Choice::No }
    }
    /// The same for an expression that is a step of its own
    fn choice(&self, q: &Q, all: bool) -> Choice {
        let each = |a: &[Q]| a.iter().map(|x| self.choice(x, all)).max().unwrap_or(Choice::No);
        match q {
            Q::Let(d, b) => self.choice(b, all).max(self.choice_in(d, all)),
            Q::All(a) | Q::Any(a) | Q::Op("and" | "or", a) => each(a),
            Q::Op("ite", a) => self.in_value(&a[0], all).max(each(&a[1..])),
            Q::Match(v, a, b) => {
                let some = a.as_ref().map_or(Choice::No, |a| self.choice(&a.1, all));
                self.in_value(v, all).max(some).max(self.choice(b, all))
            }
            Q::Name(f) | Q::Call(f, _) => {
                let action = self.defs.get(f).is_none_or(|d| d.kind == "action");
                let arg = |x: &Q| match x {
                    Q::Act(a) if self.has_nondet(a, all) => self.choice(a, all).max(Choice::Argument),
                    Q::Act(_) => Choice::No,
                    // A condition with a `nondet` is an action, too.
                    Q::Let(..) if action && self.has_nondet(x, all) => self.choice(x, all).max(Choice::Argument),
                    x => self.in_value(x, all),
                };
                let args = parts(q).into_iter().map(arg).max().unwrap_or(Choice::No);
                args.max(self.defs.get(f).filter(|_| all).map_or(Choice::No, |d| self.choice_in(d, all)))
            }
            q => self.in_value(q, all),
        }
    }

    fn flags(&mut self) {
        self.now = Flags {
            asserts: self.r.chance(0.5),
            places: self.r.chance(0.3),
            division: self.r.chance(0.3),
            nondet: self.r.chance(0.12),
        };
    }

    /// Adds a definition to the module.
    fn add(&mut self, kind: &'static str, name: &str, body: Q) {
        self.defs.insert(name.into(), Def { kind, name: name.into(), params: vec![], types: vec![], body });
    }

    fn spec(seed: u64, count: usize) -> (Gen, Vec<Check>) {
        let mut g = Gen { r: Random::new(seed), defs: BTreeMap::new(), top: vec![], now: Flags::default(), tame: false };
        let start = vec![("init".to_string(), Kind::Hidden)];
        let init = g.nondet(&start, 0, |g, scope| g.assignments(scope, 0));
        g.add("action", "init", init);
        let mut r = vec![];
        for i in 0..count {
            let before = g.now.division;
            g.flags();
            g.top.retain(|t| t.0.ends_with(&format!("_{}", i.wrapping_sub(1))));
            // Definitions of the module for the next two steps
            for k in 0..2 {
                let (mut def, seen) = g.definition(&vec![], 3, k == 1);
                def.name = format!("{}_{i}", ["f", "g"][k]);
                g.top.push((def.name.clone(), seen));
                g.defs.insert(def.name.clone(), def);
            }
            // A constant: nothing in it depends on the state.
            let (name, t) = (format!("c_{i}"), g.r.pick(&ALL));
            let start = vec![("init".to_string(), Kind::Hidden)];
            let body = g.ex(t, &start, 2);
            g.add("pure val", &name, body);
            g.top.push((name, Kind::Value(t)));
            let goal = g.r.pick(&[Goal::Keep, Goal::Keep, Goal::Keep, Goal::Observe, Goal::Steps]);
            g.tame = goal == Goal::Keep && g.r.chance(0.3);
            // A simple step, so that nothing else hides what is wrong with a small invariant
            let small = g.r.chance(0.3);
            if small {
                let kind = g.r.pick(&[0, 0, 0, 0, 1, 1, 1, 2, 2, 2]);
                g.now = Flags { division: kind == 0, asserts: kind == 1, places: kind == 2, ..Flags::default() };
            }
            // A deadlock for one way to round
            let stuck = small && g.now.division && g.r.chance(0.3);
            let step = match small {
                true if stuck => Q::All(vec![g.rounded(&vec![], 2, 7), g.same()]),
                true => g.same(),
                false => g.action(&vec![], 4),
            };
            g.add("action", &format!("step{i}"), step);
            let mut refuse = false;
            let (mut keep, mut temporal, mut inductive) = (vec![], None, String::new());
            let asserts = g.now.asserts;
            g.now.asserts &= small || g.r.chance(0.4);
            let what = if goal == Goal::Steps {
                keep = g.r.pick(&[vec!["x", "y"], vec!["x", "y"], vec!["x"], vec!["y", "s"]]);
                let what = format!("way{i}");
                if g.r.chance(0.5) {
                    let a = g.action(&vec![], 2);
                    g.add("action", &what, a);
                } else {
                    let (x, c) = (op("next", vec![Q::Name("x".into())]), g.ex(T::Int, &vec![], 2));
                    let mut body = op(g.r.pick(&["ilt", "ilte", "eq"]), vec![c, x.clone()]);
                    if g.now.asserts && g.r.chance(0.6) {
                        // Mostly, the second part is true.
                        body = op("or", vec![g.asserting(), op("ilte", vec![Q::Int(g.r.range(-1, 1)), x])]);
                    }
                    g.add("temporal", &what, body);
                }
                let names = || keep.iter().map(|x| Q::Name(x.to_string())).collect::<Vec<_>>();
                let kept = match g.r.range(0, 3) {
                    0 if keep == ["x", "y"] => {
                        refuse = true;
                        op(g.r.pick(&["Set", "iadd"]), names())
                    }
                    _ if keep.len() == 1 => Q::Name(keep[0].into()),
                    _ => op("Tup", names()),
                };
                let text = format!("temporal prop{i} = always({what}.orKeep({}))", show(&kept));
                temporal = Some(text);
                what
            } else {
                let mut inv = match small {
                    true if stuck => op("ilt", vec![Q::Name("x".into()), Q::Int(9)]),
                    true if g.now.division => g.rounded(&vec![], 2, if goal == Goal::Observe { 7 } else { 0 }),
                    true if g.now.asserts => g.asserting(),
                    true => g.placed(),
                    false => g.condition(&vec![], 3),
                };
                if goal == Goal::Observe && g.r.chance(if small { 0.2 } else { 0.7 }) {
                    inv = op("not", vec![inv]);
                }
                g.add("val", &format!("inv{i}"), inv);
                if g.tame {
                    inductive = format!("ind{i}");
                    g.now.asserts = asserts;
                    let more = g.condition(&vec![], 2);
                    g.add("val", &inductive, more);
                }
                format!("inv{i}")
            };
            let own = [&format!("step{i}"), &what, &inductive].map(|n| g.defs.get(n));
            let choice = |all: bool| own.iter().flatten().map(|d| g.choice_in(d, all)).max().unwrap();
            let (here, somewhere) = (choice(false), choice(true));
            r.push(Check {
                step: format!("step{i}"),
                what,
                goal,
                deadlock: goal != Goal::Steps && inductive.is_empty() && (stuck || g.r.chance(0.6)),
                keep,
                temporal,
                inductive,
                length: g.r.range(0, 3) as usize,
                refuse,
                refuse_nondet: here == Choice::Value,
                refuse_used: somewhere == Choice::Value,
                dropped: own.iter().flatten().any(|d| g.drops_nondet(&d.body, &[])),
                may_refuse: somewhere != Choice::No || asserts || g.now.places || g.now.division,
                division: g.now.division || before,
            });
        }
        (g, r)
    }

    fn text(&self, checks: &[Check]) -> String {
        let mut r = String::from("module Random {\n  type Opt = Some(int) | None\n");
        r.extend(VARS.iter().map(|(n, t)| format!("  var {n}: {}\n", t.show())));
        for d in self.defs.values() {
            let typed = if d.name.starts_with("ind") { format!("{TYPED} and ") } else { String::new() };
            r += &match d.kind {
                "val" => format!("  val {} = {typed}{}\n", d.name, show(&d.body)),
                _ => format!("  {}\n", define(d)),
            };
        }
        r.extend(checks.iter().filter_map(|c| c.temporal.as_ref()).map(|t| format!("  {t}\n")));
        r + "}\n"
    }
}

/// The output of `quint compile`. It is kept, so that the next run with the same specs does not need Quint.
fn compile(quint: &str, file: &Path, checks: &[Check]) {
    let out = file.with_extension("json");
    if out.is_file() {
        return;
    }
    let names = |f: &dyn Fn(&Check) -> Vec<String>, between: &str| checks.iter().flat_map(f).collect::<Vec<_>>().join(between);
    let step = names(&|c| vec![c.step.clone()], ", ");
    let inv = names(&|c| [&c.what, &c.inductive].into_iter().filter(|n| c.goal != Goal::Steps && !n.is_empty()).cloned().collect(), " and ");
    let props = names(&|c| c.temporal.is_some().then(|| format!("prop{}", &c.step[4..])).into_iter().collect(), ",");
    let mut c = Command::new(quint);
    c.args(["compile", "--target=json", &format!("--step=any {{ {step} }}"), &format!("--invariant={inv}")]);
    c.args((!props.is_empty()).then(|| format!("--temporal={props}"))).arg(file);
    let o = c.output().unwrap_or_else(|e| panic!("{quint}: {e}"));
    assert!(o.status.success(), "{}: {}", file.display(), tail(&o.stderr));
    let mut j: J = serde_json::from_slice(&o.stdout).unwrap();
    j.as_object_mut().unwrap().retain(|k, _| ["stage", "main", "errors", "modules", "types"].contains(&&**k));
    for m in j["modules"].as_array_mut().unwrap() {
        // All of them together, which only kept Quint from leaving them out
        m["declarations"].as_array_mut().unwrap().retain(|d| d["name"] != "q::inv" && d["name"] != "q::temporalProps");
    }
    store(&out, &j.to_string());
}

/// Another run at the same time can use the same files, so it must never see an empty one or a half of one.
fn store(file: &Path, text: &str) {
    let part = file.with_extension(format!("{}.part", std::process::id()));
    std::fs::write(&part, text).unwrap();
    std::fs::rename(part, file).unwrap();
}

const PER_FILE: usize = 20;

/// Checks the file for `seed`, and returns the kinds of results and the differences.
pub fn check(quint: &str, bin: &str, dir: &Path, seed: u64, keep: bool) -> (Vec<String>, Vec<String>) {
    let (g, checks) = Gen::spec(seed, PER_FILE);
    let text = g.text(&checks);
    let mut h = DefaultHasher::new();
    text.hash(&mut h);
    let file = dir.join(format!("{seed}-{:016x}.qnt", h.finish()));
    store(&file, &text);
    compile(quint, &file, &checks);
    let states = typed();
    let (mut kinds, mut bad) = (vec![], vec![]);
    for c in &checks {
        let (kind, wrong) = one(&g, c, bin, &file.with_extension("json"), &states);
        kinds.push(kind);
        bad.extend(wrong.map(|w| format!("{} {}: {w}", file.display(), options(c).join(" "))));
    }
    if bad.is_empty() && !keep {
        let _ = (std::fs::remove_file(file.with_extension("json")), std::fs::remove_file(file));
    }
    (kinds, bad)
}

fn options(c: &Check) -> Vec<String> {
    let mut r = vec![format!("--next={}", c.step), format!("--length={}", c.length)];
    r.push(match c.goal {
        Goal::Keep => format!("--inv={}", c.what),
        Goal::Observe => format!("--observation={}", c.what),
        Goal::Steps => format!("--temporal=prop{}", &c.step[4..]),
    });
    r.extend((!c.deadlock).then(|| "--no-deadlock".into()));
    r.extend((!c.inductive.is_empty()).then(|| format!("--inductive-invariant={}", c.inductive)));
    r
}

fn one(g: &Gen, c: &Check, bin: &str, json: &Path, states: &[State]) -> (String, Option<String>) {
    let world = |round: u8, meaning: u64| World {
        defs: &g.defs,
        round,
        meaning,
        unknown: Cell::new(false),
        chosen: Cell::new(false),
        lenient: c.goal == Goal::Observe,
        failed: Cell::new(false),
        plain: false,
        work: Cell::new(0),
    };
    let ask = |w: &World| if c.inductive.is_empty() { w.search(c, c.length) } else { w.induction(c, states) };
    let (mut wants, mut unknown, mut refuse) = (vec![], false, c.refuse || c.refuse_nondet);
    for round in 0..=EARLY {
        for meaning in 0..4 {
            let w = world(round, meaning);
            match ask(&w) {
                Ok(a) => wants.push(a),
                Err(Stop::TooLarge) => return ("too large".into(), None),
                Err(Stop::Assert) => wants.push(Answer::Undecided),
            }
            unknown |= w.unknown.get();
            refuse |= c.refuse_used && w.chosen.get();
            if !w.unknown.get() {
                break;
            }
        }
    }
    let itf = json.with_extension(format!("{}.{}.itf.json", std::process::id(), c.step));
    let mut cmd = Command::new(bin);
    cmd.args(["check", "--quiet", "--timeout=20"]).arg(format!("--out-itf={}", itf.display())).args(options(c)).arg(json);
    let Some(q) = run(&mut cmd, Duration::from_secs(60)) else { return ("timeout".into(), None) };
    let says = |t: &str| String::from_utf8_lossy(&q.stdout).contains(t);
    let observe = c.goal == Goal::Observe;
    let got = match q.status.code() {
        Some(0) if !observe => "ok",
        Some(0) => "violation",
        Some(1) if observe => "ok",
        Some(12) if says("(deadlock)") => "deadlock",
        Some(12) if says("an assert fails") => "assert",
        Some(12) => "violation",
        Some(75) => "unsupported",
        Some(124) => "unknown",
        _ => "failed",
    };
    let trace: Option<Vec<State>> = std::fs::read_to_string(&itf).ok().map(|t| {
        let j: J = serde_json::from_str(&t).unwrap();
        j["states"].as_array().unwrap().iter().map(|s| VARS.iter().map(|(n, _)| (n.to_string(), value(&s[*n]))).collect()).collect()
    });
    let _ = std::fs::remove_file(itf);
    let same = wants.iter().all(|w| *w == wants[0]);
    let want = wants[0];
    let bad = match got {
        "unsupported" if refuse => None,
        _ if refuse && (c.refuse || !c.dropped) => Some("it has to be refused".to_string()),
        "failed" => Some(tail(&q.stderr)),
        "unsupported" | "unknown" => None,
        "ok" => {
            // A deadlock that depends on a value that is not there is not reported (README).
            let fine = |w: &Answer| *w == Answer::Ok || matches!(w, Answer::Deadlock(_)) && (observe || unknown);
            wants.iter().find(|w| !fine(w)).map(|w| format!("the search says {w:?}"))
        }
        // A value that is not there can be anything, so more than these worlds can be wrong.
        _ if unknown => None,
        _ if wants.iter().all(|w| *w == Answer::Ok) => Some("the search finds nothing wrong".to_string()),
        // Here, a wrong "reached" is the mistake that hides a problem.
        _ if observe && wants.iter().any(|w| matches!(w, Answer::Ok | Answer::Deadlock(_))) => Some(format!("not for each way: {wants:?}")),
        _ if !c.inductive.is_empty() => None,
        // An `assert` of the invariant fails in the last state.
        "violation" if want == Answer::Undecided => None,
        _ => {
            let trace = trace.expect("no trace");
            let found: Vec<Option<String>> = (0..=TRACE).filter_map(|r| {
                // A part of the step that fails does not matter for a trace with the others.
                let w = World { lenient: got != "assert", ..world(r, 0) };
                w.replay(c, &trace, got).ok()
            }).collect();
            let long = match want {
                // In the same step, another action can lead to a state that violates the invariant.
                Answer::Fails(n) if got == "violation" => Some(n + 2),
                Answer::Violation(n) | Answer::Fails(n) | Answer::Deadlock(n) => Some(n + 1),
                _ => None,
            };
            let long = long.filter(|_| same && c.goal == Goal::Keep && !c.division);
            if found.iter().any(Option::is_none) {
                long.filter(|n| trace.len() != *n).map(|_| format!("the search says {want:?}, the trace has {} states", trace.len()))
            } else {
                found.into_iter().next().flatten().or(Some("an assert fails in the trace".into()))
            }
        }
    };
    let why = match got {
        "unsupported" if refuse => "refused, as it has to be",
        "unsupported" if unknown => "refused, a place is not there",
        "unsupported" if !same => "refused, the worlds differ",
        "unsupported" if c.may_refuse => "refused, more caution than needed",
        "unsupported" => "refused for no reason",
        g => g,
    };
    let goal = if !c.inductive.is_empty() { " by induction" } else { ["", " (observation)", " (temporal)"][c.goal as usize] };
    (format!("{why}{goal}"), bad)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two runs of `mutants` shared a file. One of them emptied it to write it again, while Quint read it for the other one.
    #[test]
    fn a_file_that_is_stored_again_is_never_empty() {
        let file = std::env::temp_dir().join(format!("rapalache-store-{}.qnt", std::process::id()));
        let text = "module main {}\n".repeat(1000);
        store(&file, &text);
        std::thread::scope(|s| {
            let again = s.spawn(|| (0..2000).for_each(|_| store(&file, &text)));
            while !again.is_finished() {
                assert!(std::fs::read_to_string(&file).unwrap() == text, "half of the file");
            }
        });
        std::fs::remove_file(file).unwrap();
    }

    /// Some specs have more names in one place than there are letters.
    #[test]
    fn names_never_run_out() {
        let mut g = Gen::spec(1, 1).0;
        let mut scope: Scope = vec![];
        for _ in 0..100 {
            let name = g.fresh(&scope);
            scope.push((name, Kind::Hidden));
        }
        let names: BTreeSet<_> = scope.iter().map(|e| &e.0).collect();
        assert!(names.len() == 100);
    }
}

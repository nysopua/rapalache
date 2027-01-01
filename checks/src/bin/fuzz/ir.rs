//! Types and expressions, and their JSON in the format of Apalache.

use serde_json::{json, Value as J};

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Int,
    Bool,
    Str,
    Set(Box<Ty>),
    Seq(Box<Ty>),
    Fun(Box<Ty>, Box<Ty>),
    Tup(Vec<Ty>),
    /// Fields in the order of their names.
    Rec(Vec<(&'static str, Ty)>),
    Var(Vec<(&'static str, Ty)>),
}

pub fn set(t: &Ty) -> Ty {
    Ty::Set(Box::new(t.clone()))
}
pub fn seq(t: &Ty) -> Ty {
    Ty::Seq(Box::new(t.clone()))
}
pub fn fun(k: &Ty, v: &Ty) -> Ty {
    Ty::Fun(Box::new(k.clone()), Box::new(v.clone()))
}

fn list<T>(xs: &[T], separator: &str, f: impl Fn(&T) -> String) -> String {
    xs.iter().map(f).collect::<Vec<_>>().join(separator)
}

pub fn show(t: &Ty) -> String {
    match t {
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Str => "Str".into(),
        Ty::Set(a) => format!("Set({})", show(a)),
        Ty::Seq(a) => format!("Seq({})", show(a)),
        Ty::Fun(a, b) => format!("({} -> {})", show(a), show(b)),
        Ty::Tup(ts) => format!("<<{}>>", list(ts, ", ", show)),
        Ty::Rec(fs) => format!("{{ {} }}", list(fs, ", ", |(n, t)| format!("{n}: {}", show(t)))),
        Ty::Var(os) => list(os, " | ", |(n, t)| format!("{n}({})", show(t))),
    }
}

#[derive(Clone, Debug)]
pub struct Ex {
    pub ty: Ty,
    pub k: K,
}

#[derive(Clone, Debug)]
pub enum K {
    Name(String),
    Int(i64),
    Bool(bool),
    Str(&'static str),
    /// The operators have their names in Apalache's JSON.
    Op(&'static str, Vec<Ex>),
    Let(String, Box<Ex>, Box<Ex>),
    /// An operator as an argument of a fold. `ty` is the type of the result.
    Lambda(Vec<(String, Ty)>, Box<Ex>),
}

pub fn op(ty: &Ty, o: &'static str, args: Vec<Ex>) -> Ex {
    Ex { ty: ty.clone(), k: K::Op(o, args) }
}
pub fn name(ty: &Ty, n: &str) -> Ex {
    Ex { ty: ty.clone(), k: K::Name(n.into()) }
}
pub fn int(i: i64) -> Ex {
    Ex { ty: Ty::Int, k: K::Int(i) }
}
pub fn string(s: &'static str) -> Ex {
    Ex { ty: Ty::Str, k: K::Str(s) }
}
pub fn lambda(params: Vec<(String, Ty)>, body: Ex) -> Ex {
    Ex { ty: body.ty.clone(), k: K::Lambda(params, Box::new(body)) }
}

impl Ex {
    pub fn name(&self) -> &str {
        match &self.k {
            K::Name(n) => n,
            K::Str(n) => n,
            _ => panic!("not a name: {self:?}"),
        }
    }
}

pub struct Spec {
    pub vars: Vec<(String, Ty)>,
    pub init: Ex,
    pub next: Ex,
    pub inv: Ex,
    /// A temporal property to check instead of the invariant.
    pub prop: Option<Ex>,
    /// To check with `--inductive-invariant`, if there is one
    pub ind: Option<Ex>,
    /// If the spec can use values that TLA+ does not specify: a number that decides which ones the search takes.
    pub outside: Option<u64>,
    /// Is it an error if no execution can go on?
    pub deadlock: bool,
}

fn node(ty: &str, kind: &str, rest: J) -> J {
    let mut j = json!({"type": ty, "kind": kind, "source": "UNKNOWN"});
    j.as_object_mut().unwrap().extend(rest.as_object().unwrap().clone());
    j
}

/// Names of LET definitions are operators in the JSON, so they are applied: `x()`. All names in a spec are different.
fn ex(e: &Ex, lets: &mut Vec<String>) -> J {
    let ty = show(&e.ty);
    let value = |kind: &str, v: J| node(&ty, "ValEx", json!({"value": {"kind": kind, "value": v}}));
    match &e.k {
        K::Name(n) if lets.contains(n) => {
            let f = node(&format!("(() => {ty})"), "NameEx", json!({"name": n}));
            node(&ty, "OperEx", json!({"oper": "OPER_APP", "args": [f]}))
        }
        K::Name(n) => node(&ty, "NameEx", json!({"name": n})),
        K::Int(i) => value("TlaInt", json!(i)),
        K::Bool(b) => value("TlaBool", json!(b)),
        K::Str(s) => value("TlaStr", json!(s)),
        K::Op(o, a) => {
            let args: Vec<J> = a.iter().map(|x| ex(x, lets)).collect();
            node(&ty, "OperEx", json!({"oper": o, "args": args}))
        }
        K::Let(x, v, b) => {
            let d = decl(x, v, lets);
            lets.push(x.clone());
            node(&ty, "LetInEx", json!({"decls": [d], "body": ex(b, lets)}))
        }
        K::Lambda(ps, b) => {
            let f = format!("(({}) => {ty})", list(ps, ", ", |p| show(&p.1)));
            let n = format!("L_{}", ps[0].0);
            let params: Vec<J> = ps.iter().map(|p| json!({"kind": "OperParam", "name": p.0, "arity": 0})).collect();
            let d = json!({"name": n, "isRecursive": false, "formalParams": params, "body": ex(b, lets)});
            let d = node(&f, "TlaOperDecl", d);
            node(&f, "LetInEx", json!({"decls": [d], "body": node(&f, "NameEx", json!({"name": n}))}))
        }
    }
}

fn decl(n: &str, body: &Ex, lets: &mut Vec<String>) -> J {
    let j = json!({"name": n, "isRecursive": false, "formalParams": [], "body": ex(body, lets)});
    node(&format!("(() => {})", show(&body.ty)), "TlaOperDecl", j)
}

/// `obs` is one more definition, for a search for an observation.
pub fn module(s: &Spec, obs: Option<&Ex>) -> J {
    let mut ds: Vec<J> = s.vars.iter().map(|(n, t)| node(&show(t), "TlaVarDecl", json!({"name": n}))).collect();
    for (n, e) in [("Init", &s.init), ("Next", &s.next), ("Inv", &s.inv)].into_iter().chain(obs.map(|e| ("Obs", e))) {
        ds.push(decl(n, e, &mut vec![]));
    }
    ds.extend(s.prop.iter().map(|e| decl("Prop", e, &mut vec![])));
    ds.extend(s.ind.iter().map(|e| decl("Ind", e, &mut vec![])));
    json!({"name": "ApalacheIR", "version": "1.0", "description": "https://apalache-mc.org/docs/adr/005adr-json.html",
           "modules": [{"kind": "TlaModule", "name": "Fuzz", "declarations": ds}]})
}

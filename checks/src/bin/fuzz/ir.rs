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
    general(t, None)
}

/// The type, with the type variable `a` for each `u`.
fn general(t: &Ty, u: Option<&Ty>) -> String {
    let show = |t: &Ty| general(t, u);
    match t {
        _ if Some(t) == u => "a".into(),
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

/// The type of the elements, for an operator that does the same for elements of each type.
fn element(o: &str, ty: &Ty, args: &[Ex]) -> Option<Ty> {
    let t = match o {
        "EQ" | "NE" | "IF_THEN_ELSE" | "SET_IN" | "SET_SUBSET_EQ" | "FiniteSets!Cardinality" | "Sequences!Len" => &args.last()?.ty,
        "SET_ENUM" | "SET_UNION2" | "SET_INTERSECT" | "SET_MINUS" | "TUPLE" | "Sequences!Append" | "Sequences!Concat" => ty,
        "Sequences!Head" | "Sequences!Tail" | "FUN_APP" | "DOMAIN" => &args[0].ty,
        _ => return None,
    };
    match t {
        Ty::Set(t) | Ty::Seq(t) | Ty::Fun(_, t) => Some((**t).clone()),
        t if matches!(o, "EQ" | "NE" | "IF_THEN_ELSE") => Some(t.clone()),
        _ => None,
    }
}

/// Is this a plain value? An action has to stay where it is, and `Gen` cannot be in an argument.
fn is_value(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => !matches!(*o, "PRIME" | "UNCHANGED" | "rapalache!Assert" | "Apalache!Gen") && a.iter().all(is_value),
        K::Let(_, v, b) => is_value(v) && is_value(b),
        K::Lambda(_, b) => is_value(b),
        _ => true,
    }
}

/// Does `Gen(2)` give each value of this type?
fn fits(t: &Ty) -> bool {
    match t {
        Ty::Int | Ty::Bool | Ty::Str => true,
        Ty::Set(t) => **t == Ty::Bool,
        Ty::Seq(_) => false,
        Ty::Fun(a, b) => **a == Ty::Bool && fits(b),
        Ty::Tup(ts) => ts.iter().all(fits),
        Ty::Rec(fs) | Ty::Var(fs) => fs.iter().all(|f| fits(&f.1)),
    }
}

/// The same set of integers with the help of an infinite one, in one of eight ways. `n` is another number each time.
fn in_integers(s: Ex, way: usize, n: usize) -> Ex {
    let t = s.ty.clone();
    let all = op(&t, "Int", vec![]);
    let minus = |a: Ex, b: Ex| op(&t, "SET_MINUS", vec![a, b]);
    let (q, r, i) = (format!("inf_q{n}"), format!("inf_r{n}"), format!("inf_i{n}"));
    let (named, infinite, one) = (name(&t, &q), name(&t, &r), name(&Ty::Int, &i));
    let define = |x: &String, v: Ex, b: Ex| Ex { ty: t.clone(), k: K::Let(x.clone(), Box::new(v), Box::new(b)) };
    // { i \in Int: i \in q }
    let filter = op(&t, "SET_FILTER", vec![one.clone(), all.clone(), op(&Ty::Bool, "SET_IN", vec![one.clone(), named.clone()])]);
    match way % 8 {
        0 => op(&t, "SET_INTERSECT", vec![all, s]),
        1 => op(&t, "SET_INTERSECT", vec![s, all]),
        2 => minus(all.clone(), minus(all, s)),
        3 => define(&q, s, filter),
        4 => define(&q, s, define(&r, filter, infinite)),
        5 => define(&r, minus(all.clone(), s), minus(all, infinite)),
        6 => {
            let none = op(&t, "SET_ENUM", vec![]);
            op(&t, "SET_UNARY_UNION", vec![op(&set(&t), "SET_ENUM", vec![none, minus(all.clone(), minus(all, s))])])
        }
        // { i + 1: i \in { i \in Int: i + 1 \in q } }
        _ => {
            let more = op(&Ty::Int, "PLUS", vec![one.clone(), int(1)]);
            let before = op(&t, "SET_FILTER", vec![one.clone(), all, op(&Ty::Bool, "SET_IN", vec![more, named.clone()])]);
            let last = name(&Ty::Int, &format!("inf_j{n}"));
            define(&q, s, op(&t, "SET_MAP", vec![op(&Ty::Int, "PLUS", vec![last.clone(), int(1)]), last, before]))
        }
    }
}

/// Writes every third `x \in S` about integers with an infinite set.
fn with_infinite(e: &Ex, n: &mut usize) -> Ex {
    let k = match &e.k {
        K::Op(o, a) => {
            let mut a: Vec<Ex> = a.iter().map(|x| with_infinite(x, n)).collect();
            if matches!(*o, "SET_IN" | "SET_NOT_IN") && a[1].ty == set(&Ty::Int) {
                *n += 1;
                if *n % 3 == 1 {
                    // Nothing can list the elements of the last one.
                    a[1] = in_integers(a[1].clone(), *n / 3 % 7, *n);
                }
            }
            K::Op(o, a)
        }
        K::Let(x, v, b) => K::Let(x.clone(), Box::new(with_infinite(v, n)), Box::new(with_infinite(b, n))),
        K::Lambda(ps, b) => K::Lambda(ps.clone(), Box::new(with_infinite(b, n))),
        k => k.clone(),
    };
    Ex { ty: e.ty.clone(), k }
}

/// Writes every second `\E x \in S: A` of an action as `\E x \in { Gen(2) }: x \in S /\ A`, which has the same steps.
/// Some of the others get an infinite set.
fn with_gen(e: &Ex, n: &mut usize) -> Ex {
    let K::Op(o, a) = &e.k else { return e.clone() };
    let mut a = a.clone();
    match *o {
        "AND" | "OR" => a = a.iter().map(|x| with_gen(x, n)).collect(),
        "IF_THEN_ELSE" => {
            for x in &mut a[1..] {
                *x = with_gen(x, n);
            }
        }
        "EXISTS3" => {
            a[2] = with_gen(&a[2], n);
            if matches!(a[0].k, K::Name(_)) && fits(&a[0].ty) {
                *n += 1;
                if *n % 2 == 1 {
                    let one = op(&a[1].ty, "SET_ENUM", vec![op(&a[0].ty, "Apalache!Gen", vec![int(2)])]);
                    let set = std::mem::replace(&mut a[1], one);
                    let inside = op(&Ty::Bool, "SET_IN", vec![a[0].clone(), set]);
                    a[2] = op(&Ty::Bool, "AND", vec![inside, a[2].clone()]);
                } else if *n % 4 == 2 && a[0].ty == Ty::Int {
                    a[1] = in_integers(a[1].clone(), *n / 4, *n + 1_000_000);
                }
            }
        }
        _ => {}
    }
    op(&e.ty, o, a)
}

#[derive(Default)]
struct Json {
    lets: Vec<String>,
    /// How many operators could have been replaced by a definition with a type variable?
    values: usize,
    /// These definitions. Some of them have such a definition inside.
    general: Vec<J>,
}

/// Names of LET definitions are operators in the JSON, so they are applied: `x()`. All names in a spec are different.
impl Json {
fn ex(&mut self, e: &Ex) -> J {
    let ty = show(&e.ty);
    let value = |kind: &str, v: J| node(&ty, "ValEx", json!({"value": {"kind": kind, "value": v}}));
    match &e.k {
        K::Name(n) if self.lets.contains(n) => {
            let f = node(&format!("(() => {ty})"), "NameEx", json!({"name": n}));
            node(&ty, "OperEx", json!({"oper": "OPER_APP", "args": [f]}))
        }
        K::Name(n) => node(&ty, "NameEx", json!({"name": n})),
        K::Int(i) => value("TlaInt", json!(i)),
        K::Bool(b) => value("TlaBool", json!(b)),
        K::Str(s) => value("TlaStr", json!(s)),
        K::Op("Int", _) => node(&ty, "ValEx", json!({"value": {"kind": "TlaIntSet"}})),
        K::Op(o, a) => {
            let args: Vec<J> = a.iter().map(|x| self.ex(x)).collect();
            let plain = json!({"oper": o, "args": args});
            let Some(u) = element(o, &e.ty, a).filter(|_| is_value(e)) else { return node(&ty, "OperEx", plain) };
            self.values += 1;
            if self.values % 5 != 0 {
                return node(&ty, "OperEx", plain);
            }
            // G(p1, p2) == p1 \\union p2, with the type (Set(a), Set(a)) => Set(a), and here G(x, y)
            let g = format!("G_{}", self.general.len());
            let (r, ts) = (general(&e.ty, Some(&u)), list(a, ", ", |x| general(&x.ty, Some(&u))));
            let names: Vec<String> = (1..=a.len()).map(|i| format!("{g}_p{i}")).collect();
            let params: Vec<J> = names.iter().map(|n| json!({"kind": "OperParam", "name": n, "arity": 0})).collect();
            let inside = names.iter().zip(a).map(|(n, x)| node(&general(&x.ty, Some(&u)), "NameEx", json!({"name": n})));
            let body = node(&r, "OperEx", json!({"oper": o, "args": inside.collect::<Vec<_>>()}));
            let d = json!({"name": g, "isRecursive": false, "formalParams": params, "body": body});
            self.general.push(node(&format!("(({ts}) => {r})"), "TlaOperDecl", d));
            let f = node(&format!("(({}) => {ty})", list(a, ", ", |x| show(&x.ty))), "NameEx", json!({"name": g}));
            let args = [vec![f], args].concat();
            node(&ty, "OperEx", json!({"oper": "OPER_APP", "args": args}))
        }
        K::Let(x, v, b) => {
            let d = self.decl(x, v);
            self.lets.push(x.clone());
            node(&ty, "LetInEx", json!({"decls": [d], "body": self.ex(b)}))
        }
        K::Lambda(ps, b) => {
            let f = format!("(({}) => {ty})", list(ps, ", ", |p| show(&p.1)));
            let n = format!("L_{}", ps[0].0);
            let params: Vec<J> = ps.iter().map(|p| json!({"kind": "OperParam", "name": p.0, "arity": 0})).collect();
            let d = json!({"name": n, "isRecursive": false, "formalParams": params, "body": self.ex(b)});
            let d = node(&f, "TlaOperDecl", d);
            node(&f, "LetInEx", json!({"decls": [d], "body": node(&f, "NameEx", json!({"name": n}))}))
        }
    }
}

fn decl(&mut self, n: &str, body: &Ex) -> J {
    let j = json!({"name": n, "isRecursive": false, "formalParams": [], "body": self.ex(body)});
    node(&format!("(() => {})", show(&body.ty)), "TlaOperDecl", j)
}
}

/// `e`, where each variable is the field of a state, which is a record.
fn in_state(e: &Ex, vars: &[(String, Ty)], state: &Ex) -> Ex {
    let go = |x: &Ex| in_state(x, vars, state);
    let k = match &e.k {
        K::Name(n) if vars.iter().any(|v| v.0 == *n) => {
            K::Op("FUN_APP", vec![state.clone(), string(n.clone().leak())])
        }
        K::Op(o, a) => K::Op(o, a.iter().map(go).collect()),
        K::Let(n, v, b) => K::Let(n.clone(), Box::new(go(v)), Box::new(go(b))),
        K::Lambda(ps, b) => K::Lambda(ps.clone(), Box::new(go(b))),
        k => k.clone(),
    };
    Ex { ty: e.ty.clone(), k }
}

/// How the invariant is written. All ways have the same answer, since a search stops at the first violation.
#[derive(Clone, Copy, PartialEq)]
pub enum History {
    No,
    /// `Inv(h)` is about the last state of h.
    Last,
    /// `Inv(h)` is about all states of h.
    All,
}

/// The invariant as a trace invariant
fn with_history(inv: &Ex, vars: &[(String, Ty)], history: History, j: &mut Json) -> J {
    let record = Ty::Rec(vars.iter().map(|(n, t)| (&*n.clone().leak(), t.clone())).collect());
    let h = name(&seq(&record), "h_history");
    let at = |i: Ex| in_state(inv, vars, &op(&record, "FUN_APP", vec![h.clone(), i]));
    let body = if history == History::Last {
        at(op(&Ty::Int, "Sequences!Len", vec![h.clone()]))
    } else {
        let i = name(&Ty::Int, "i_history");
        op(&Ty::Bool, "FORALL3", vec![i.clone(), op(&set(&Ty::Int), "DOMAIN", vec![h.clone()]), at(i)])
    };
    let param = json!([{"kind": "OperParam", "name": h.name(), "arity": 0}]);
    let d = json!({"name": "Inv", "isRecursive": false, "formalParams": param, "body": j.ex(&body)});
    node(&format!("(({}) => Bool)", show(&h.ty)), "TlaOperDecl", d)
}

/// `obs` is one more definition, for a search for an observation.
pub fn module(s: &Spec, obs: Option<&Ex>, history: History) -> J {
    let mut j = Json::default();
    let mut ds: Vec<J> = s.vars.iter().map(|(n, t)| node(&show(t), "TlaVarDecl", json!({"name": n}))).collect();
    // Temporal properties need all steps at once, and a number from an infinite set has no limits that an interval could use.
    let n = &mut 0;
    let (init, next) = match s.prop {
        None => (with_infinite(&s.init, n), with_infinite(&with_gen(&s.next, &mut 0), n)),
        Some(_) => (s.init.clone(), s.next.clone()),
    };
    let inv = with_infinite(&s.inv, n);
    for (n, e) in [("Init", &init), ("Next", &next)].into_iter().chain(obs.map(|e| ("Obs", e))) {
        ds.push(j.decl(n, e));
    }
    ds.push(if history == History::No { j.decl("Inv", &inv) } else { with_history(&inv, &s.vars, history, &mut j) });
    ds.extend(s.prop.iter().map(|e| j.decl("Prop", e)));
    ds.extend(s.vars.iter().map(|(n, t)| j.decl(&format!("View_{n}"), &name(t, n))));
    ds.extend(s.ind.iter().map(|e| j.decl("Ind", e)));
    ds.extend(j.general);
    json!({"name": "ApalacheIR", "version": "1.0", "description": "https://apalache-mc.org/docs/adr/005adr-json.html",
           "modules": [{"kind": "TlaModule", "name": "Fuzz", "declarations": ds}]})
}

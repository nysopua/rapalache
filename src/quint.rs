//! Reads the output of `quint compile --target=json`, and expresses Quint's operators by those of TLA+.
//! The translation is the one of Apalache (`Quint.scala`).

use crate::ir::*;
use crate::prep::MATCHED;
use serde_json::Value as J;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

struct Reader<'a> {
    types: &'a J,
    /// Names of definitions, parameters and variables. Any other name is an operator of the language.
    known: HashSet<String>,
}

const UNIT: &str = "UNIT";

/// The fields, and the variable for more of them
fn row(j: &J) -> Option<(Vec<(String, Ty)>, Option<String>)> {
    match j["kind"].as_str()? {
        "empty" => Some((vec![], None)),
        "var" => Some((vec![], Some(j["name"].as_str()?.to_string()))),
        "row" => {
            let (mut fs, mut more) = (vec![], None);
            for f in j["fields"].as_array()? {
                fs.push((f["fieldName"].as_str()?.to_string(), ty(&f["fieldType"])));
            }
            if !j["other"].is_null() {
                let (others, var) = row(&j["other"])?;
                fs.extend(others);
                more = var;
            }
            Some((fs, more))
        }
        _ => None,
    }
}

fn ty(j: &J) -> Ty {
    let other = || Ty::Other(j["name"].as_str().or(j["kind"].as_str()).unwrap_or("unknown").to_string());
    match j["kind"].as_str().unwrap_or("") {
        "int" => Ty::Int,
        "bool" => Ty::Bool,
        "str" => Ty::Str,
        "set" => Ty::Set(Rc::new(ty(&j["elem"]))),
        "list" => Ty::Seq(Rc::new(ty(&j["elem"]))),
        "fun" => Ty::Fun(Rc::new(ty(&j["arg"])), Rc::new(ty(&j["res"]))),
        // An uninterpreted type has a name in capitals. Its values are strings to rapalache.
        "const" => j["name"].as_str().map_or_else(other, |n| Ty::Const(n.to_string())),
        "tup" => match row(&j["fields"]) {
            Some((fs, None)) if fs.is_empty() => Ty::Rec(vec![("tag".into(), Ty::Str)]),
            Some((fs, None)) => Ty::Tup(fs.into_iter().map(|f| f.1).collect()),
            _ => other(),
        },
        "rec" | "sum" => match row(&j["fields"]) {
            Some((fs, more)) => {
                let fs = fields(fs);
                let t = if j["kind"] == "rec" { Ty::Rec(fs) } else { Ty::Variant(fs) };
                if let Some(v) = more { Ty::Open(Rc::new(t), v) } else { t }
            }
            None => other(),
        },
        "var" => j["name"].as_str().map_or_else(other, |n| Ty::Var(n.to_string())),
        "oper" => Ty::Oper(j["args"].as_array().into_iter().flatten().map(ty).collect(), Rc::new(ty(&j["res"]))),
        _ => other(),
    }
}

fn int(i: i64) -> E {
    mk(Ty::Int, K::Int(i.to_string()))
}
fn string(s: &str) -> E {
    mk(Ty::Str, K::Str(s.into()))
}
fn def(n: &str, ty: Ty, params: Vec<(Rc<str>, usize)>, body: E) -> Rc<Def> {
    Rc::new(Def { name: n.into(), ty, params, body, recursive: false })
}

/// Quint's operators that have the same arguments as one of TLA+.
fn same(o: &str) -> Option<Syntax> {
    let o = match o {
        "eq" => Op::Eq,
        "neq" => Op::Ne,
        "iff" => Op::Equiv,
        "implies" => Op::Implies,
        "not" | "fail" => Op::Not,
        "and" | "actionAll" => Op::And,
        "or" => Op::Or,
        "actionAny" => Op::Any,
        "iadd" => Op::Arith(Arith::Plus),
        "isub" => Op::Arith(Arith::Minus),
        "imul" => Op::Arith(Arith::Mult),
        "idiv" => Op::Quotient,
        "imod" => Op::Remainder,
        "ipow" => Op::Arith(Arith::Pow),
        "ilt" => Op::Compare(Compare::Lt),
        "igt" => Op::Compare(Compare::Gt),
        "ilte" => Op::Compare(Compare::Le),
        "igte" => Op::Compare(Compare::Ge),
        "iuminus" => Op::Negate,
        "Set" => Op::Set,
        "in" => Op::In,
        "notin" => Op::NotIn,
        "union" => Op::Union,
        "intersect" => Op::Intersect,
        "exclude" => Op::SetMinus,
        "subseteq" => Op::SubsetEq,
        "powerset" => Op::Powerset,
        "flatten" => Op::BigUnion,
        "allLists" => Op::Seqs,
        "isFinite" => Op::IsFinite,
        "size" => Op::Cardinality,
        "to" => Op::Interval,
        "List" => Op::Tuple,
        "append" => Op::Append,
        "concat" => Op::Concat,
        "head" => Op::Head,
        "tail" => Op::Rest,
        "length" => Op::Len,
        "tuples" => Op::Times,
        "item" | "field" | "get" => Op::Apply,
        "keys" | "fieldNames" => Op::Domain,
        "Rec" => Op::Record,
        "variant" => Op::Variant,
        "setToMap" => Op::SetAsFun,
        "setOfMaps" => Op::FunSet,
        "next" => return Some(Form::Prime.into()),
        "orKeep" => return Some(Form::Bracket(Bracket::KeepOr).into()),
        "mustChange" => return Some(Form::Bracket(Bracket::MustChange).into()),
        "ite" => Op::If,
        "always" => Op::Temporal(Temporal::Always),
        "eventually" => Op::Temporal(Temporal::Eventually),
        "leadsTo" => Op::Temporal(Temporal::LeadsTo),
        "weakFair" => Op::Temporal(Temporal::WeakFairness),
        "strongFair" => Op::Temporal(Temporal::StrongFairness),
        "enabled" => return Some(Form::Enabled.into()),
        _ => return None,
    };
    Some(o.into())
}

/// Operators that take another operator for each element: (name in TLA+, does the body come first?)
fn binder(o: &str) -> Option<(Form, bool)> {
    Some(match o {
        "exists" => (Form::Each(Each::Exists), false),
        "forall" => (Form::Each(Each::Forall), false),
        "filter" => (Form::Each(Each::Filter), false),
        "map" => (Form::Build(Build::Map), true),
        "mapBy" => (Form::Build(Build::Fun), true),
        _ => return None,
    })
}

fn is_boolean(o: Syntax) -> bool {
    match o {
        Syntax::Op(o) => matches!(
            o,
            Op::Eq | Op::Ne | Op::Equiv | Op::Implies | Op::Not | Op::And | Op::Or | Op::Any | Op::Compare(_) | Op::In | Op::NotIn
                | Op::SubsetEq | Op::IsFinite | Op::Temporal(_)
        ),
        Syntax::Form(f) => matches!(f, Form::Each(Each::Exists | Each::Forall) | Form::Bracket(_) | Form::Enabled),
    }
}

impl Reader<'_> {
    fn id(j: &J) -> String {
        j["id"].to_string()
    }
    fn type_of(&self, j: &J) -> Ty {
        ty(&self.types[Self::id(j)]["type"])
    }

    fn param(&self, p: &J) -> Res<E> {
        let n = match text(p, "name")? {
            "_" => format!("_{}", Self::id(p)),
            n => n.to_string(),
        };
        Ok(name(self.type_of(p), &n))
    }

    fn lambda(&self, j: &J, n: &str) -> Res<Rc<Def>> {
        let ps = list(j, "params")?.iter().map(|p| self.param(p)).collect::<Res<Vec<_>>>()?;
        // A parameter that is an operator itself has an operator type.
        let arity = |p: &J| self.types[Self::id(p)]["type"]["args"].as_array().map_or(0, Vec::len);
        let ps = ps.iter().zip(list(j, "params")?).map(|(e, p)| (e.as_name().unwrap().clone(), arity(p))).collect();
        Ok(def(n, self.type_of(j), ps, self.ex(&j["expr"])?))
    }

    /// An argument that is an operator.
    fn operator(&self, j: &J) -> Res<E> {
        let t = self.type_of(j);
        match text(j, "kind")? {
            "lambda" => {
                let n = format!("lambda_{}", Self::id(j));
                Ok(mk(t.clone(), K::Let(vec![self.lambda(j, &n)?], name(t, &n))))
            }
            "name" if self.known.contains(text(j, "name")?) => Ok(name(t, text(j, "name")?)),
            // An operator of the language, such as `iadd` in `fold(0, iadd)`.
            "name" => {
                let (o, sig) = (text(j, "name")?, &self.types[Self::id(j)]["type"]);
                let Some(args) = sig["args"].as_array() else { return unsupported(format!("{o} as an operator")) };
                let ps: Vec<E> = args.iter().enumerate().map(|(i, t)| name(ty(t), &format!("arg_{i}"))).collect();
                let body = self.apply(o, ty(&sig["res"]), ps.clone())?;
                let n = format!("lambda_{}", Self::id(j));
                let ps = ps.iter().map(|p| (p.as_name().unwrap().clone(), 0)).collect();
                Ok(mk(t.clone(), K::Let(vec![def(&n, t.clone(), ps, body)], name(t, &n))))
            }
            _ => unsupported("an operator that is the result of an expression"),
        }
    }

    /// Applies an operator argument to expressions.
    fn call(&self, f: &J, ty: Ty, args: Vec<E>) -> Res<E> {
        let mut a = vec![self.operator(f)?];
        a.extend(args);
        Ok(op(ty, Form::OperApp, a))
    }

    fn ex(&self, j: &J) -> Res<E> {
        match text(j, "kind")? {
            "bool" => Ok(boolean(j["value"].as_bool().unwrap_or(false))),
            "int" => Ok(mk(Ty::Int, K::Int(j["value"].to_string()))),
            "str" => Ok(string(text(j, "value")?)),
            "name" => {
                let n = text(j, "name")?;
                Ok(match n {
                    _ if self.known.contains(n) => name(self.type_of(j), n),
                    "Bool" => mk(Ty::Set(Rc::new(Ty::Bool)), K::BoolSet),
                    "Int" => mk(Ty::Set(Rc::new(Ty::Int)), K::IntSet),
                    "Nat" => mk(Ty::Set(Rc::new(Ty::Int)), K::NatSet),
                    _ => return unsupported(format!("the name {n}")),
                })
            }
            "let" => {
                let d = &j["opdef"];
                let n = text(d, "name")?;
                if d["qualifier"] == "nondet" {
                    let e = &d["expr"];
                    let (x, t) = (self.ex(&list(e, "args")?[0])?, self.type_of(e));
                    let set = match e["opcode"].as_str() {
                        Some("oneOf") => x,
                        Some("apalache::generate") => {
                            op(Ty::Set(Rc::new(t.clone())), Op::Set, vec![op(t.clone(), Op::Gen, vec![x])])
                        }
                        _ => return unsupported(format!("nondet {n} without oneOf or apalache::generate")),
                    };
                    return Ok(op(Ty::Bool, Form::Each(Each::Exists), vec![name(t, n), set, self.ex(&j["expr"])?]));
                }
                Ok(mk(self.type_of(j), K::Let(vec![self.def(d)?], self.ex(&j["expr"])?)))
            }
            "app" => self.app(j),
            "lambda" => unsupported("an operator as a value"),
            o => unsupported(format!("Quint expressions of kind {o}")),
        }
    }

    fn def(&self, d: &J) -> Res<Rc<Def>> {
        let (n, e) = (text(d, "name")?, &d["expr"]);
        if e["kind"] == "lambda" {
            self.lambda(e, n)
        } else {
            Ok(Def::value(n.into(), self.ex(e)?))
        }
    }

    fn app(&self, j: &J) -> Res<E> {
        let (o, args, t) = (text(j, "opcode")?, list(j, "args")?, self.type_of(j));
        if self.known.contains(o) {
            let at = Ty::Oper(args.iter().map(|x| self.type_of(x)).collect(), Rc::new(t.clone()));
            let mut a = vec![name(at, o)];
            for x in args {
                // Only an operator can take an operator, and its type says so.
                let is_op = x["kind"] == "lambda" || self.types[Self::id(x)]["type"]["kind"] == "oper";
                a.push(if is_op { self.operator(x)? } else { self.ex(x)? });
            }
            return Ok(op(t, Form::OperApp, a));
        }
        if let (Some((tla, body_first)), [set, f]) = (binder(o), &args[..]) {
            let t = if is_boolean(tla.into()) { Ty::Bool } else { t };
            let (pat, body) = if f["kind"] == "lambda" {
                let mut ps = list(f, "params")?.iter().map(|p| self.param(p)).collect::<Res<Vec<_>>>()?;
                let pat = if ps.len() == 1 {
                    ps.remove(0)
                } else {
                    op(Ty::Tup(ps.iter().map(|p| p.ty.clone()).collect()), Op::Tuple, ps)
                };
                (pat, self.ex(&f["expr"])?)
            } else {
                let sig = &self.types[Self::id(f)]["type"];
                let Some(ts) = sig["args"].as_array() else { return unsupported(format!("this argument of {o}")) };
                let mut ps: Vec<E> =
                    ts.iter().enumerate().map(|(i, t)| name(ty(t), &format!("arg_{}_{i}", Self::id(f)))).collect();
                let body = self.call(f, ty(&sig["res"]), ps.clone())?;
                let pat = if ps.len() == 1 {
                    ps.remove(0)
                } else {
                    op(Ty::Tup(ps.iter().map(|p| p.ty.clone()).collect()), Op::Tuple, ps)
                };
                (pat, body)
            };
            let set = self.ex(set)?;
            return Ok(op(t, tla, if body_first { vec![body, pat, set] } else { vec![pat, set, body] }));
        }
        match (o, &args[..]) {
            ("fold", [s, z, f]) => {
                Ok(op(t, Form::Fold(Fold::Set), vec![self.operator(f)?, self.ex(z)?, self.ex(s)?]))
            }
            ("foldl", [s, z, f]) => {
                Ok(op(t, Form::Fold(Fold::Left), vec![self.operator(f)?, self.ex(z)?, self.ex(s)?]))
            }
            ("foldr", [s, z, f]) => Ok(op(t, Form::Fold(Fold::Right), vec![self.operator(f)?, self.ex(z)?, self.ex(s)?])),
            ("select", [s, f]) => Ok(op(t, Form::Select, vec![self.ex(s)?, self.operator(f)?])),
            ("setBy", [m, k, f]) => {
                // LET m == ... IN Replace(m, k, f(m[k]))
                let (m, k) = (self.ex(m)?, self.ex(k)?);
                let v = if let Ty::Fun(_, v) = &t { (**v).clone() } else { Ty::Other("value".into()) };
                let n = format!("map_{}", Self::id(j));
                let m2 = name(t.clone(), &n);
                let new = self.call(f, v.clone(), vec![op(v, Op::Apply, vec![m2.clone(), k.clone()])])?;
                let path = op(Ty::Tup(vec![k.ty.clone()]), Op::Tuple, vec![k]);
                let body = op(t.clone(), Op::Replace, vec![m2, path, new]);
                Ok(mk(t, K::Let(vec![Def::value(n.into(), m)], body)))
            }
            ("matchVariant", [v, cases @ ..]) => {
                let v = self.ex(v)?;
                let n = format!("{MATCHED}{}", Self::id(j));
                let x = name(v.ty.clone(), &n);
                let (mut arms, mut other) = (vec![], None);
                for c in cases.chunks(2) {
                    let tag = text(&c[0], "value")?;
                    if tag == "_" {
                        let any = op(Ty::Set(Rc::new(Ty::Int)), Op::Set, vec![]);
                        other = Some(self.call(&c[1], t.clone(), vec![any])?);
                        break;
                    }
                    let vt = match &v.ty {
                        Ty::Variant(o) => o.iter().find(|o| o.0 == tag).map(|o| o.1.clone()),
                        _ => None,
                    };
                    let value = op(
                        vt.unwrap_or(Ty::Other("value".into())),
                        Op::Payload,
                        vec![string(tag), x.clone()],
                    );
                    let is = op(Ty::Str, Op::VariantTag, vec![x.clone()]);
                    arms.push(op(Ty::Bool, Op::Eq, vec![is, string(tag)]));
                    arms.push(self.call(&c[1], t.clone(), vec![value])?);
                }
                let body = match other {
                    Some(e) if arms.is_empty() => e,
                    Some(e) => {
                        arms.insert(0, e);
                        op(t.clone(), Op::CaseOther, arms)
                    }
                    None => op(t.clone(), Op::Case, arms),
                };
                Ok(mk(t, K::Let(vec![Def::value(n.into(), v)], body)))
            }
            _ => {
                let a = args.iter().map(|x| self.ex(x)).collect::<Res<Vec<_>>>()?;
                self.apply(o, t, a)
            }
        }
    }

    /// An operator of the language whose arguments are all values.
    fn apply(&self, o: &str, t: Ty, mut a: Vec<E>) -> Res<E> {
        if o == "Tup" && a.is_empty() {
            return Ok(op(t, Op::Record, vec![string("tag"), string(UNIT)]));
        }
        if let Some(tla) = same(o) {
            return Ok(op(if is_boolean(tla.into()) { Ty::Bool } else { t }, tla, a));
        }
        let plus1 = |x: &E| match &x.k {
            K::Int(s) if s.parse::<i32>().is_ok() => int(s.parse::<i64>().unwrap() + 1),
            _ => op(Ty::Int, Op::Arith(Arith::Plus), vec![x.clone(), int(1)]),
        };
        let except = |o: Op, f: &E, k: E, v: &E| {
            op(t.clone(), o, vec![f.clone(), op(Ty::Tup(vec![k.ty.clone()]), Op::Tuple, vec![k]), v.clone()])
        };
        Ok(match (o, &a[..]) {
            ("Tup", _) => op(t, Op::Tuple, a),
            ("contains", [s, x]) => op(Ty::Bool, Op::In, vec![x.clone(), s.clone()]),
            ("assign", [x, v]) => {
                op(Ty::Bool, Op::Assign, vec![op(x.ty.clone(), Form::Prime, vec![x.clone()]), v.clone()])
            }
            ("assert", _) => op(Ty::Bool, Op::Assert, a),
            ("q::debug", [_, x]) => x.clone(),
            ("chooseSome" | "getOnlyElement", [s]) => {
                op(t.clone(), Form::Each(Each::Choose), vec![name(t, "some"), s.clone(), boolean(true)])
            }
            ("nth", [s, i]) => op(t, Op::Apply, vec![s.clone(), plus1(i)]),
            ("replaceAt", [s, i, x]) => except(Op::Replace, s, plus1(i), x),
            ("slice", [s, i, j]) => op(t, Op::Slice, vec![s.clone(), plus1(i), j.clone()]),
            ("with", [f, k, v]) => except(Op::Except, f, k.clone(), v),
            ("set", [f, k, v]) => except(Op::Replace, f, k.clone(), v),
            ("indices", [s]) => {
                let i = name(Ty::Int, "index");
                let dom = op(t.clone(), Op::Domain, vec![s.clone()]);
                op(t, Form::Build(Build::Map), vec![op(Ty::Int, Op::Arith(Arith::Minus), vec![i.clone(), int(1)]), i, dom])
            }
            ("range", [lo, hi]) => {
                // MkSeq(hi - lo, LAMBDA i: lo + i - 1)
                let i = name(Ty::Int, "index");
                let x = op(Ty::Int, Op::Arith(Arith::Minus), vec![op(Ty::Int, Op::Arith(Arith::Plus), vec![lo.clone(), i]), int(1)]);
                let oper = Ty::Oper(vec![Ty::Int], Rc::new(Ty::Int));
                let f = mk(oper.clone(), K::Let(vec![def("at", oper.clone(), vec![("index".into(), 0)], x)], name(oper, "at")));
                let n = op(Ty::Int, Op::Arith(Arith::Minus), vec![hi.clone(), lo.clone()]);
                // Quint does not say what it is if hi < lo.
                op(t.clone(), Op::Range, vec![op(Ty::Bool, Op::Compare(Compare::Le), vec![lo.clone(), hi.clone()]), op(t, Form::MkSeq, vec![n, f])])
            }
            ("Map", _) => {
                let pairs = match &t {
                    Ty::Fun(k, v) => Ty::Set(Rc::new(Ty::Tup(vec![(**k).clone(), (**v).clone()]))),
                    _ => Ty::Other("pairs".into()),
                };
                op(t, Op::SetAsFun, vec![op(pairs, Op::Set, std::mem::take(&mut a))])
            }
            ("put", [m, k, v]) => op(t, Op::Put, vec![m.clone(), k.clone(), v.clone()]),
            _ => return unsupported(format!("the Quint operator {o}")),
        })
    }
}

/// All names that the module introduces itself.
fn names(j: &J, out: &mut HashSet<String>) {
    match j {
        J::Array(a) => a.iter().for_each(|x| names(x, out)),
        J::Object(o) => {
            let introduces = o.contains_key("qualifier") || matches!(j["kind"].as_str(), Some("var" | "const" | "assume"));
            if introduces {
                if let Some(n) = j["name"].as_str() {
                    out.insert(n.to_string());
                }
            }
            for p in j["params"].as_array().into_iter().flatten() {
                if let Some(n) = p["name"].as_str() {
                    out.insert(n.to_string());
                }
            }
            o.values().for_each(|x| names(x, out));
        }
        _ => (),
    }
}

/// The value of `nondet x = S.oneOf()` is one that `quint run` picks at random. In an action, this is a step for each of them.
/// But in a value, such as an invariant, checkers that do not pick take it as `S.exists(x => ...)`, and find nothing wrong.
struct Choices<'a> {
    defs: HashMap<&'a str, &'a J>,
    /// What each place can see: the actions with a `nondet`, also by using another one
    top: Names<'a>,
}

/// What the names at some place mean
#[derive(Clone, Default)]
struct Names<'a> {
    /// They stand for an action with a `nondet`.
    steps: HashSet<&'a str>,
    /// For the names that are not from the module: an action with what it can see, or `None` for anything else
    local: HashMap<&'a str, Option<Rc<(&'a J, Names<'a>)>>>,
}

fn args(j: &J) -> &[J] {
    j["args"].as_array().map_or(&[], |a| a)
}
fn params(j: &J) -> impl Iterator<Item = &str> {
    j["params"].as_array().into_iter().flatten().filter_map(|p| p["name"].as_str())
}

/// `names` inside of a definition or a lambda with these parameters
fn without<'a>(names: &Names<'a>, hidden: impl Iterator<Item = &'a str>) -> Names<'a> {
    let mut r = names.clone();
    for x in hidden {
        r.steps.remove(x);
        r.local.insert(x, None);
    }
    r
}

impl<'a> Choices<'a> {
    fn new(ds: &'a [J]) -> Self {
        let defs: HashMap<&str, &J> = ds.iter().filter(|d| d["kind"] == "def").map(|d| (d["name"].as_str().unwrap_or(""), d)).collect();
        let mut r = Choices { defs, top: Names::default() };
        loop {
            let more = r.defs.iter().filter(|(n, d)| d["qualifier"] == "action" && !r.top.steps.contains(*n));
            let more: Vec<&str> = more.filter(|(_, d)| r.has(&d["expr"], &r.top)).map(|x| *x.0).collect();
            if more.is_empty() {
                return r;
            }
            r.top.steps.extend(more);
        }
    }

    /// What `d`, a definition inside of an expression, adds to or hides from the names.
    fn with(&self, d: &'a J, names: &Names<'a>) -> Names<'a> {
        let (mut r, n) = (names.clone(), d["name"].as_str().unwrap_or(""));
        let action = d["qualifier"] == "action";
        if action && self.has(&d["expr"], names) { r.steps.insert(n) } else { r.steps.remove(n) };
        r.local.insert(n, action.then(|| Rc::new((d, names.clone()))));
        r
    }

    /// Does the value of `j` need a `nondet`?
    fn has(&self, j: &'a J, names: &Names<'a>) -> bool {
        match j["kind"].as_str() {
            Some("name") => names.steps.contains(j["name"].as_str().unwrap_or("")),
            Some("lambda") => {
                let names = without(names, params(j));
                self.has(&j["expr"], &names)
            }
            Some("let") => {
                let d = &j["opdef"];
                d["qualifier"] == "nondet"
                    || (d["qualifier"] != "action" && self.has(&d["expr"], names))
                    || self.has(&j["expr"], &self.with(d, names))
            }
            Some("app") => names.steps.contains(j["opcode"].as_str().unwrap_or("")) || args(j).iter().any(|x| self.has(x, names)),
            _ => false,
        }
    }

    /// Is there a `nondet` only where it is a step of its own? `j` itself is at such a place.
    fn check(&self, j: &'a J, names: &Names<'a>) -> Res<()> {
        let all = |a: &'a [J]| a.iter().try_for_each(|x| self.check(x, names));
        match (j["kind"].as_str().unwrap_or(""), j["opcode"].as_str().unwrap_or("")) {
            ("lambda", _) => {
                let names = without(names, params(j));
                self.check(&j["expr"], &names)
            }
            ("let", _) => {
                let d = &j["opdef"];
                if d["qualifier"] == "action" { self.check(&d["expr"], names)? } else { self.value(&d["expr"], names)? };
                self.check(&j["expr"], &self.with(d, names))
            }
            ("app", "actionAll" | "actionAny" | "and" | "or") => all(args(j)),
            ("app", "ite" | "matchVariant") => {
                self.value(&args(j)[0], names)?;
                all(&args(j)[1..])
            }
            ("app", o) => {
                for (i, x) in args(j).iter().enumerate() {
                    if self.has(x, names) && self.is_step(o, i, names) { self.check(x, names)? } else { self.value(x, names)? };
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Is this parameter of an action only used where a `nondet` is a step of its own?
    fn is_step(&self, action: &str, param: usize, names: &Names<'a>) -> bool {
        let (d, sees) = match names.local.get(action) {
            Some(Some(x)) => (x.0, &x.1),
            Some(None) => return false,
            None => match self.defs.get(action) {
                Some(d) if d["qualifier"] == "action" => (*d, &self.top),
                _ => return false,
            },
        };
        let Some(name) = params(&d["expr"]).nth(param) else { return false };
        let mut names = without(sees, params(&d["expr"]));
        names.steps.insert(name);
        self.check(&d["expr"]["expr"], &names).is_ok()
    }

    /// In a temporal property, the first argument of `orKeep` and `mustChange` is an action.
    fn property(&self, j: &'a J, names: &Names<'a>) -> Res<()> {
        match (j["kind"].as_str().unwrap_or(""), j["opcode"].as_str().unwrap_or("")) {
            ("app", "orKeep" | "mustChange") => {
                self.check(&args(j)[0], names)?;
                self.value(&args(j)[1], names)
            }
            ("app", o) if !names.steps.contains(o) => args(j).iter().try_for_each(|x| self.property(x, names)),
            ("lambda", _) => self.property(&j["expr"], &without(names, params(j))),
            ("let", _) if j["opdef"]["qualifier"] != "nondet" => {
                let d = &j["opdef"];
                if d["qualifier"] == "action" { self.check(&d["expr"], names)? } else { self.property(&d["expr"], names)? };
                self.property(&j["expr"], &self.with(d, names))
            }
            _ => self.value(j, names),
        }
    }

    fn value(&self, j: &'a J, names: &Names<'a>) -> Res<()> {
        if self.has(j, names) {
            return unsupported(
                "nondet in a value. quint run picks one element, and others try all of them. \
                 Use nondet only in an action, or write `S.exists(x => ...)`",
            );
        }
        Ok(())
    }

    fn definition(&self, d: &'a J) -> Res<()> {
        match d["qualifier"].as_str() {
            Some("action") => self.check(&d["expr"], &self.top),
            // A property can be about the steps of an action.
            Some("temporal") => self.property(&d["expr"], &Names::default()),
            _ => self.value(&d["expr"], &self.top),
        }
    }
}

pub fn module(j: &J) -> Res<Module> {
    if j["errors"].as_array().is_some_and(|e| !e.is_empty()) {
        return input("Quint found mistakes in the spec");
    }
    let main = text(j, "main")?;
    let Some(m) = list(j, "modules")?.iter().find(|m| m["name"] == main) else {
        return input(format!("the JSON has no module {main}"));
    };
    let mut known = HashSet::new();
    names(&m["declarations"], &mut known);
    let r = Reader { types: &j["types"], known };
    let choices = Choices::new(list(m, "declarations")?);
    let read = |d: &J| {
        choices.definition(d)?;
        r.def(d)
    };
    let mut out = Module { quint: true, ..Module::default() };
    for d in list(m, "declarations")? {
        match text(d, "kind")? {
            "var" => out.vars.push(text(d, "name")?.into()),
            "const" => out.consts.push(text(d, "name")?.into()),
            "def" if d["qualifier"] == "run" => (),
            "def" => out.defs.push(match read(d) {
                Ok(x) => x,
                // Only a definition that is used has to be readable.
                Err(e) => Def::not_read(text(d, "name")?, &e),
            }),
            "assume" => {
                choices.value(&d["assumption"], &choices.top)?;
                out.assumes.push(r.ex(&d["assumption"])?)
            }
            "typedef" => (),
            o => return unsupported(format!("Quint declarations of kind {o}")),
        }
    }
    Ok(out)
}

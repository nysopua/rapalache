//! The intermediate representation of Apalache, and a reader for its JSON form
//! (`apalache-mc typecheck --output=spec.json`).

pub use crate::operator::*;
use serde_json::Value as J;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

/// Why a check could not give an answer. It is never turned into "no error found".
#[derive(Debug, Clone)]
pub enum Error {
    /// The spec uses a feature that rapalache does not have yet.
    Unsupported(String),
    /// The spec or the command line is wrong.
    Input(String),
}
pub type Res<T> = Result<T, Error>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Unsupported(m) => write!(f, "Unsupported: {m}"),
            Error::Input(m) => write!(f, "Input error: {m}"),
        }
    }
}

pub fn unsupported<T>(m: impl Into<String>) -> Res<T> {
    Err(Error::Unsupported(m.into()))
}
pub fn input<T>(m: impl Into<String>) -> Res<T> {
    Err(Error::Input(m.into()))
}

/// Type 1.2 of Apalache, as far as rapalache looks at it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    Bool,
    Str,
    /// An uninterpreted type, such as `PROC`.
    Const(String),
    Set(Rc<Ty>),
    Tup(Vec<Ty>),
    /// A record whose fields are all known, sorted by name.
    Rec(Vec<(String, Ty)>),
    Fun(Rc<Ty>, Rc<Ty>),
    Seq(Rc<Ty>),
    /// A sum type: each tag with the type of its value.
    Variant(Vec<(String, Ty)>),
    /// A type variable, such as the `a` of `Seq(a)`. `Prep` replaces it where an operator is used.
    Var(String),
    /// An operator: the types of its parameters, and the one of its result.
    Oper(Vec<Ty>, Rc<Ty>),
    /// A record or a variant that can have more fields or tags, and the variable for these.
    Open(Rc<Ty>, String),
    /// Anything else, as it was written.
    Other(String),
}

impl Ty {
    /// Can something of this type be used at a place with the type `place`?
    pub fn fits(&self, place: &Ty) -> bool {
        self.matches(place, &mut HashMap::new())
    }

    /// `x` and `x()` are the same.
    pub fn result(&self) -> &Ty {
        match self {
            Ty::Oper(ps, r) if ps.is_empty() => r,
            t => t,
        }
    }

    /// Is it a type without anything that is not known, such as a type variable?
    pub fn is_known(&self) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::Str | Ty::Const(_) => true,
            Ty::Set(t) | Ty::Seq(t) => t.is_known(),
            Ty::Fun(s, t) => s.is_known() && t.is_known(),
            Ty::Tup(ts) => ts.iter().all(Ty::is_known),
            Ty::Rec(ts) | Ty::Variant(ts) => ts.iter().all(|t| t.1.is_known()),
            Ty::Var(_) | Ty::Oper(..) | Ty::Open(..) | Ty::Other(_) => false,
        }
    }

    /// The type with other types inside of it changed by `f`.
    fn map(&self, f: &mut impl FnMut(&Ty) -> Ty) -> Ty {
        let fields = |ts: &[(String, Ty)], f: &mut dyn FnMut(&Ty) -> Ty| ts.iter().map(|(n, t)| (n.clone(), f(t))).collect();
        match self {
            Ty::Set(t) => Ty::Set(Rc::new(f(t))),
            Ty::Seq(t) => Ty::Seq(Rc::new(f(t))),
            Ty::Fun(s, t) => Ty::Fun(Rc::new(f(s)), Rc::new(f(t))),
            Ty::Tup(ts) => Ty::Tup(ts.iter().map(f).collect()),
            Ty::Rec(ts) => Ty::Rec(fields(ts, f)),
            Ty::Variant(ts) => Ty::Variant(fields(ts, f)),
            Ty::Oper(ps, r) => Ty::Oper(ps.iter().map(&mut *f).collect(), Rc::new(f(r))),
            Ty::Open(t, v) => Ty::Open(Rc::new(f(t)), v.clone()),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Const(_) | Ty::Var(_) | Ty::Other(_) => self.clone(),
        }
    }

    /// The type with the types in `at` for its variables.
    fn instance(&self, at: &HashMap<String, Ty>) -> Ty {
        match self {
            Ty::Var(v) => at.get(v).unwrap_or(self).clone(),
            Ty::Open(t, v) => {
                let (t, more) = (t.instance(at), at.get(v));
                match (&t, more) {
                    (Ty::Rec(a), Some(Ty::Rec(b))) => Ty::Rec(joined(a, b)),
                    (Ty::Variant(a), Some(Ty::Variant(b))) => Ty::Variant(joined(a, b)),
                    (Ty::Rec(a), Some(Ty::Open(b, v))) => match &**b {
                        Ty::Rec(b) => Ty::Open(Rc::new(Ty::Rec(joined(a, b))), v.clone()),
                        _ => self.clone(),
                    },
                    (Ty::Variant(a), Some(Ty::Open(b, v))) => match &**b {
                        Ty::Variant(b) => Ty::Open(Rc::new(Ty::Variant(joined(a, b))), v.clone()),
                        _ => self.clone(),
                    },
                    _ => Ty::Open(Rc::new(t), v.clone()),
                }
            }
            _ => self.map(&mut |t| t.instance(at)),
        }
    }

    /// Finds the types for the variables of `self` that make it `to`. False if there are none.
    fn matches(&self, to: &Ty, at: &mut HashMap<String, Ty>) -> bool {
        let mut set = |v: &String, t: Ty| match at.get(v) {
            Some(old) if *old == t || !t.is_known() => true,
            Some(old) if old.is_known() => false,
            _ => {
                at.insert(v.clone(), t);
                true
            }
        };
        match (self, to) {
            (Ty::Var(v), _) => set(v, to.clone()),
            // Nothing to learn from these
            (_, Ty::Var(_) | Ty::Other(_)) | (Ty::Other(_), _) => true,
            (Ty::Set(a), Ty::Set(b)) | (Ty::Seq(a), Ty::Seq(b)) => a.matches(b, at),
            (Ty::Fun(a, b), Ty::Fun(c, d)) => a.matches(c, at) && b.matches(d, at),
            (Ty::Tup(a), Ty::Tup(b)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.matches(b, at)),
            (Ty::Oper(a, r), Ty::Oper(b, s)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.matches(b, at)) && r.matches(s, at)
            }
            (Ty::Rec(a), Ty::Rec(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.0 == b.0 && a.1.matches(&b.1, at))
            }
            (Ty::Open(a, v), _) => {
                let (b, more) = if let Ty::Open(b, w) = to { (&**b, Some(w)) } else { (to, None) };
                let (fs, gs, variant) = match (&**a, b) {
                    (Ty::Rec(fs), Ty::Rec(gs)) => (fs, gs, false),
                    (Ty::Variant(fs), Ty::Variant(gs)) => (fs, gs, true),
                    _ => return false,
                };
                let rest: Vec<_> = gs.iter().filter(|g| fs.iter().all(|f| f.0 != g.0)).cloned().collect();
                let rest = if variant { Ty::Variant(rest) } else { Ty::Rec(rest) };
                set(v, more.map_or(rest.clone(), |w| Ty::Open(Rc::new(rest), w.clone())))
                    && fs.iter().all(|f| gs.iter().find(|g| g.0 == f.0).is_some_and(|g| f.1.matches(&g.1, at)))
            }
            _ => self == to,
        }
    }
}

fn joined(a: &[(String, Ty)], b: &[(String, Ty)]) -> Vec<(String, Ty)> {
    fields([a, b].concat())
}

/// The fields of a record or the tags of a variant, sorted. The rest `o` of `{ x: int | o }` can name `x` again, and then it is the same one.
pub fn fields(mut fs: Vec<(String, Ty)>) -> Vec<(String, Ty)> {
    fs.sort_by(|a, b| a.0.cmp(&b.0));
    fs.dedup_by(|a, b| a.0 == b.0);
    fs
}

#[derive(Debug, Clone)]
pub struct Ex {
    pub ty: Ty,
    pub k: K,
}
pub type E = Rc<Ex>;

#[derive(Debug, Clone)]
pub enum K {
    Name(Rc<str>),
    Int(String),
    Bool(bool),
    Str(String),
    IntSet,
    NatSet,
    BoolSet,
    StrSet,
    Op(Syntax, Vec<E>),
    Let(Vec<Rc<Def>>, E),
}

/// An operator definition: `name(params) == body`.
#[derive(Debug, Clone)]
pub struct Def {
    pub name: Rc<str>,
    /// With type variables, if it can be used for values of several types
    pub ty: Ty,
    /// Each parameter with its arity. An arity above 0 means a higher-order parameter.
    pub params: Vec<(Rc<str>, usize)>,
    pub body: E,
    pub recursive: bool,
}

impl Def {
    /// A definition without parameters
    pub fn value(name: Rc<str>, body: E) -> Rc<Def> {
        Rc::new(Def { name, ty: body.ty.clone(), params: vec![], body, recursive: false })
    }

    /// One that could not be read. The spec is refused if it is used.
    pub fn not_read(name: &str, why: &Error) -> Rc<Def> {
        Def::value(name.into(), op(Ty::Bool, Form::Unreadable, vec![mk(Ty::Str, K::Str(why.to_string()))]))
    }

    /// Why it could not be read, if so
    pub fn unreadable(&self) -> Option<&str> {
        match self.body.as_op()? {
            (Syntax::Form(Form::Unreadable), [x]) => match &x.k {
                K::Str(why) => Some(why),
                _ => None,
            },
            _ => None,
        }
    }

    /// The definition for a place where it has the type `ty`, if its own type has variables. If the types do not fit, this is
    /// `None`, and the variables stay. Then the spec is refused if a value of such a type is needed.
    pub fn instance(&self, ty: &Ty) -> Option<Rc<Def>> {
        let mut at = HashMap::new();
        if self.ty.is_known() || !self.ty.result().matches(ty.result(), &mut at) {
            return None;
        }
        at.retain(|v, t| *t != Ty::Var(v.clone()));
        (!at.is_empty()).then(|| Rc::new(self.at(&at)))
    }

    fn at(&self, at: &HashMap<String, Ty>) -> Def {
        Def { ty: self.ty.instance(at), body: self.body.at(at), ..self.clone() }
    }
}

#[derive(Debug, Default)]
pub struct Module {
    pub vars: Vec<Rc<str>>,
    pub consts: Vec<Rc<str>>,
    /// Only for TLA+
    pub const_types: HashMap<Rc<str>, Ty>,
    pub defs: Vec<Rc<Def>>,
    pub assumes: Vec<E>,
    /// From `quint compile`, so that the names to check are `q::init`, `q::step` and `q::inv`.
    pub quint: bool,
}

impl Module {
    /// The constants that these definitions use, also through other definitions, and those in an ASSUME.
    pub fn constants_of(&self, roots: &[&str]) -> Vec<Rc<str>> {
        fn walk(e: &E, seen: &mut HashSet<Rc<str>>, todo: &mut Vec<Rc<str>>) {
            match &e.k {
                K::Name(n) if seen.insert(n.clone()) => todo.push(n.clone()),
                K::Op(_, a) => a.iter().for_each(|x| walk(x, seen, todo)),
                K::Let(ds, x) => {
                    ds.iter().for_each(|d| walk(&d.body, seen, todo));
                    walk(x, seen, todo);
                }
                _ => (),
            }
        }
        let mut todo: Vec<Rc<str>> = roots.iter().map(|&r| r.into()).collect();
        let mut seen: HashSet<Rc<str>> = todo.iter().cloned().collect();
        self.assumes.iter().for_each(|a| walk(a, &mut seen, &mut todo));
        while let Some(n) = todo.pop() {
            self.defs.iter().filter(|d| d.name == n).for_each(|d| walk(&d.body, &mut seen, &mut todo));
        }
        self.consts.iter().filter(|c| seen.contains(*c)).cloned().collect()
    }

    /// All variant types that are fully written somewhere in the module.
    pub fn variants(&self) -> Vec<Ty> {
        fn in_type(t: &Ty, out: &mut Vec<Ty>) {
            match t {
                Ty::Set(a) | Ty::Seq(a) => in_type(a, out),
                Ty::Fun(a, b) => {
                    in_type(a, out);
                    in_type(b, out);
                }
                Ty::Tup(ts) => ts.iter().for_each(|t| in_type(t, out)),
                Ty::Rec(ts) | Ty::Variant(ts) => ts.iter().for_each(|t| in_type(&t.1, out)),
                Ty::Oper(ps, r) => ps.iter().chain([&**r]).for_each(|t| in_type(t, out)),
                _ => (),
            }
            if matches!(t, Ty::Variant(_)) && t.is_known() && !out.contains(t) {
                out.push(t.clone());
            }
        }
        fn in_expr(e: &Ex, out: &mut Vec<Ty>) {
            in_type(&e.ty, out);
            match &e.k {
                K::Op(_, a) => a.iter().for_each(|x| in_expr(x, out)),
                K::Let(ds, b) => {
                    ds.iter().for_each(|d| in_expr(&d.body, out));
                    in_expr(b, out);
                }
                _ => (),
            }
        }
        let mut out = vec![];
        self.defs.iter().for_each(|d| in_expr(&d.body, &mut out));
        out
    }
}

pub fn mk(ty: Ty, k: K) -> E {
    Rc::new(Ex { ty, k })
}
pub fn op(ty: Ty, o: impl Into<Syntax>, args: Vec<E>) -> E {
    mk(ty, K::Op(o.into(), args))
}
pub fn name(ty: Ty, n: &str) -> E {
    mk(ty, K::Name(n.into()))
}
pub fn boolean(b: bool) -> E {
    mk(Ty::Bool, K::Bool(b))
}

impl Ex {
    fn at(&self, at: &HashMap<String, Ty>) -> E {
        let k = match &self.k {
            K::Op(o, a) => K::Op(*o, a.iter().map(|x| x.at(at)).collect()),
            K::Let(ds, b) => K::Let(ds.iter().map(|d| Rc::new(d.at(at))).collect(), b.at(at)),
            k => k.clone(),
        };
        mk(self.ty.instance(at), k)
    }
    pub fn as_op(&self) -> Option<(Syntax, &[E])> {
        match &self.k {
            K::Op(o, a) => Some((*o, a)),
            _ => None,
        }
    }
    /// Is this name anywhere in it? It can be the name of something else there.
    pub fn mentions(&self, name: &str) -> bool {
        match &self.k {
            K::Name(n) => **n == *name,
            K::Op(_, a) => a.iter().any(|x| x.mentions(name)),
            K::Let(ds, b) => b.mentions(name) || ds.iter().any(|d| d.body.mentions(name)),
            _ => false,
        }
    }

    pub fn as_name(&self) -> Option<&Rc<str>> {
        match &self.k {
            K::Name(n) => Some(n),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------- types

struct TyParser<'a> {
    s: &'a [u8],
    i: usize,
}

pub fn parse_type(s: &str) -> Ty {
    let mut p = TyParser { s: s.as_bytes(), i: 0 };
    match p.ty() {
        Some(t) if p.at_end() => t,
        _ => Ty::Other(s.to_string()),
    }
}

fn is_var(n: &str) -> bool {
    n.starts_with(|c: char| c.is_ascii_lowercase())
}
fn open(t: Ty, more: Option<String>) -> Ty {
    match more {
        Some(v) => Ty::Open(Rc::new(t), v),
        None => t,
    }
}

impl TyParser<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }
    fn at_end(&mut self) -> bool {
        self.ws();
        self.i == self.s.len()
    }
    fn eat(&mut self, t: &str) -> bool {
        self.ws();
        let ok = self.s[self.i..].starts_with(t.as_bytes());
        if ok {
            self.i += t.len();
        }
        ok
    }
    fn ident(&mut self) -> Option<String> {
        self.ws();
        let st = self.i;
        while self.i < self.s.len() && (self.s[self.i].is_ascii_alphanumeric() || self.s[self.i] == b'_') {
            self.i += 1;
        }
        (self.i > st).then(|| String::from_utf8_lossy(&self.s[st..self.i]).into_owned())
    }
    fn fields(&mut self, close: &str) -> Option<Ty> {
        let (mut fs, mut more) = (vec![], None);
        if !self.eat(close) {
            loop {
                let f = self.ident()?;
                if !self.eat(":") {
                    // An open row, such as `{ a: Int, c }`
                    if !is_var(&f) || !self.eat(close) {
                        return None;
                    }
                    more = Some(f);
                    break;
                }
                fs.push((f, self.ty()?));
                if self.eat(close) {
                    break;
                }
                if !self.eat(",") {
                    return None;
                }
            }
        }
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        Some(open(Ty::Rec(fs), more))
    }
    fn ty(&mut self) -> Option<Ty> {
        let t = self.part()?;
        if self.eat("->") {
            return Some(Ty::Fun(Rc::new(t), Rc::new(self.ty()?)));
        }
        Some(t)
    }
    /// `A(Int) | B({ x: Int })`, after the name of the first tag.
    fn variant(&mut self, tag: String) -> Option<Ty> {
        let (mut opts, mut more) = (vec![], None);
        let mut tag = tag;
        loop {
            if !self.eat("(") {
                // `A(Int) | c`
                more = Some(tag).filter(|t| is_var(t));
                more.as_ref()?;
                break;
            }
            opts.push((tag, self.ty()?));
            if !self.eat(")") {
                return None;
            }
            if !self.eat("|") {
                break;
            }
            tag = self.ident()?;
        }
        opts.sort_by(|a, b| a.0.cmp(&b.0));
        Some(open(Ty::Variant(opts), more))
    }
    fn part(&mut self) -> Option<Ty> {
        if self.eat("<<") {
            let mut ts = vec![];
            if !self.eat(">>") {
                loop {
                    ts.push(self.ty()?);
                    if self.eat(">>") {
                        break;
                    }
                    if !self.eat(",") {
                        return None;
                    }
                }
            }
            return Some(Ty::Tup(ts));
        }
        if self.eat("{") {
            return self.fields("}");
        }
        if self.eat("[") {
            return self.fields("]");
        }
        if self.eat("(") {
            let mut ts = vec![];
            while !self.eat(")") {
                if !ts.is_empty() && !self.eat(",") {
                    return None;
                }
                ts.push(self.ty()?);
            }
            if self.eat("=>") {
                return Some(Ty::Oper(ts, Rc::new(self.ty()?)));
            }
            return if ts.len() == 1 { ts.pop() } else { None };
        }
        match self.ident()?.as_str() {
            "Int" => Some(Ty::Int),
            "Bool" => Some(Ty::Bool),
            "Str" => Some(Ty::Str),
            "Set" => {
                if !self.eat("(") {
                    return None;
                }
                let t = self.ty()?;
                self.eat(")").then(|| Ty::Set(Rc::new(t)))
            }
            "Seq" => {
                if !self.eat("(") {
                    return None;
                }
                let t = self.ty()?;
                self.eat(")").then(|| Ty::Seq(Rc::new(t)))
            }
            n if {
                self.ws();
                self.s.get(self.i) == Some(&b'(')
            } =>
            {
                self.variant(n.to_string())
            }
            n if n.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') => {
                Some(Ty::Const(n.to_string()))
            }
            n if is_var(n) => Some(Ty::Var(n.to_string())),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------- JSON

pub fn text<'a>(j: &'a J, key: &str) -> Res<&'a str> {
    match j[key].as_str() {
        Some(s) => Ok(s),
        None => input(format!("the JSON has no text field `{key}` where one is needed")),
    }
}
pub fn list<'a>(j: &'a J, key: &str) -> Res<&'a Vec<J>> {
    match j[key].as_array() {
        Some(s) => Ok(s),
        None => input(format!("the JSON has no list `{key}` where one is needed")),
    }
}

fn read_ex(j: &J) -> Res<E> {
    let ty = parse_type(j["type"].as_str().unwrap_or("Untyped"));
    let k = match text(j, "kind")? {
        "NameEx" => K::Name(text(j, "name")?.into()),
        "ValEx" => {
            let v = &j["value"];
            match text(v, "kind")? {
                "TlaInt" => {
                    let n = &v["value"];
                    let s = match n["bigInt"].as_str() {
                        Some(s) => s.to_string(),
                        None => n.to_string(),
                    };
                    if s.strip_prefix('-').unwrap_or(&s).bytes().any(|b| !b.is_ascii_digit()) {
                        return input(format!("not an integer: {s}"));
                    }
                    K::Int(s)
                }
                "TlaBool" => match v["value"].as_bool() {
                    Some(b) => K::Bool(b),
                    None => return input("a Boolean without a value"),
                },
                "TlaStr" => K::Str(text(v, "value")?.to_string()),
                "TlaIntSet" => K::IntSet,
                "TlaNatSet" => K::NatSet,
                "TlaBoolSet" => K::BoolSet,
                "TlaStrSet" => K::StrSet,
                o => return unsupported(format!("values of kind {o}")),
            }
        }
        "OperEx" => {
            let n = text(j, "oper")?;
            let mut args = list(j, "args")?.iter().map(read_ex).collect::<Res<Vec<_>>>()?;
            let o = Syntax::read(n).unwrap_or_else(|| {
                args.insert(0, mk(Ty::Str, K::Str(n.into())));
                Op::Unknown.into()
            });
            K::Op(o, args)
        }
        "LetInEx" => K::Let(list(j, "decls")?.iter().map(read_def).collect::<Res<_>>()?, read_ex(&j["body"])?),
        o => return unsupported(format!("expressions of kind {o}")),
    };
    Ok(mk(ty, k))
}

fn read_def(j: &J) -> Res<Rc<Def>> {
    let params = list(j, "formalParams")?
        .iter()
        .map(|p| Ok((text(p, "name")?.into(), p["arity"].as_u64().unwrap_or(0) as usize)))
        .collect::<Res<_>>()?;
    Ok(Rc::new(Def {
        name: text(j, "name")?.into(),
        ty: parse_type(j["type"].as_str().unwrap_or("Untyped")),
        params,
        body: read_ex(&j["body"])?,
        recursive: j["isRecursive"].as_bool().unwrap_or(false),
    }))
}

/// Reads the IR of Apalache, or the output of `quint compile --target=json`.
/// Reads JSON of any depth, since long expressions are nested deeply.
pub fn json(src: &str) -> Res<J> {
    let mut de = serde_json::Deserializer::from_str(src);
    de.disable_recursion_limit();
    serde::Deserialize::deserialize(&mut de).or_else(|e| input(format!("cannot read the JSON: {e}")))
}

pub fn read_module(src: &str) -> Res<Module> {
    let j = json(src)?;
    if j["stage"].is_string() && j["types"].is_object() {
        return crate::quint::module(&j);
    }
    if j["name"].as_str() != Some("ApalacheIR") {
        return input("expected the output of `quint compile --target=json` or of `apalache-mc typecheck --output=spec.json`");
    }
    let [m] = list(&j, "modules")?.as_slice() else {
        return input("expected exactly one module");
    };
    if list(m, "declarations")?.iter().any(|d| d["kind"] == "TlaOperDecl" && d["type"] == "Untyped") {
        return input("the JSON has no types: `apalache-mc typecheck` found a mistake, or did not run");
    }
    let mut r = Module::default();
    for d in list(m, "declarations")? {
        match text(d, "kind")? {
            "TlaVarDecl" => r.vars.push(text(d, "name")?.into()),
            "TlaConstDecl" => {
                let n: Rc<str> = text(d, "name")?.into();
                r.const_types.insert(n.clone(), parse_type(d["type"].as_str().unwrap_or("Untyped")));
                r.consts.push(n);
            }
            "TlaOperDecl" => match read_def(d) {
                Ok(x) => r.defs.push(x),
                // Only a definition that is used has to be readable.
                Err(e) => {
                    r.defs.push(Def::not_read(text(d, "name")?, &e))
                }
            },
            "TlaAssumeDecl" => {
                let body = read_ex(&d["body"])?;
                // The expressions can refer to an assumption by its name.
                if let Some(n) = d["name"].as_str() {
                    r.defs.push(Def::value(n.into(), body.clone()));
                }
                r.assumes.push(body);
            }
            "TlaTheoremDecl" => (),
            o => return unsupported(format!("declarations of kind {o}")),
        }
    }
    Ok(r)
}


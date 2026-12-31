//! The intermediate representation of Apalache, and a reader for its JSON form
//! (`apalache-mc typecheck --output=spec.json`).

use serde_json::Value as J;
use std::collections::HashSet;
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
    /// Anything else, as it was written: operators, type variables, open rows, ...
    Other(String),
}

impl Ty {
    /// Is it a type without anything that is not known, such as a type variable?
    pub fn is_known(&self) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::Str | Ty::Const(_) => true,
            Ty::Set(t) | Ty::Seq(t) => t.is_known(),
            Ty::Fun(s, t) => s.is_known() && t.is_known(),
            Ty::Tup(ts) => ts.iter().all(Ty::is_known),
            Ty::Rec(ts) | Ty::Variant(ts) => ts.iter().all(|t| t.1.is_known()),
            Ty::Other(_) => false,
        }
    }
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
    Op(Rc<str>, Vec<E>),
    Let(Vec<Rc<Def>>, E),
}

/// An operator definition: `name(params) == body`.
#[derive(Debug, Clone)]
pub struct Def {
    pub name: Rc<str>,
    /// Each parameter with its arity. An arity above 0 means a higher-order parameter.
    pub params: Vec<(Rc<str>, usize)>,
    pub body: E,
    pub recursive: bool,
}

#[derive(Debug, Default)]
pub struct Module {
    pub vars: Vec<Rc<str>>,
    pub consts: Vec<Rc<str>>,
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
        fn known(t: &Ty) -> bool {
            match t {
                Ty::Other(_) => false,
                Ty::Set(a) | Ty::Seq(a) => known(a),
                Ty::Fun(a, b) => known(a) && known(b),
                Ty::Tup(ts) => ts.iter().all(known),
                Ty::Rec(ts) | Ty::Variant(ts) => ts.iter().all(|t| known(&t.1)),
                _ => true,
            }
        }
        fn in_type(t: &Ty, out: &mut Vec<Ty>) {
            match t {
                Ty::Set(a) | Ty::Seq(a) => in_type(a, out),
                Ty::Fun(a, b) => {
                    in_type(a, out);
                    in_type(b, out);
                }
                Ty::Tup(ts) => ts.iter().for_each(|t| in_type(t, out)),
                Ty::Rec(ts) | Ty::Variant(ts) => ts.iter().for_each(|t| in_type(&t.1, out)),
                _ => (),
            }
            if matches!(t, Ty::Variant(_)) && known(t) && !out.contains(t) {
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
pub fn op(ty: Ty, name: &str, args: Vec<E>) -> E {
    mk(ty, K::Op(name.into(), args))
}
pub fn name(ty: Ty, n: &str) -> E {
    mk(ty, K::Name(n.into()))
}
pub fn boolean(b: bool) -> E {
    mk(Ty::Bool, K::Bool(b))
}

impl Ex {
    pub fn as_op(&self) -> Option<(&str, &[E])> {
        match &self.k {
            K::Op(o, a) => Some((o, a)),
            _ => None,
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
        let mut fs = vec![];
        if !self.eat(close) {
            loop {
                let f = self.ident()?;
                if !self.eat(":") {
                    return None; // an open row, such as `{ a: Int, c }`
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
        Some(Ty::Rec(fs))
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
        let mut opts = vec![];
        let mut tag = tag;
        loop {
            if !self.eat("(") {
                return None;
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
        Some(Ty::Variant(opts))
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
            let t = self.ty()?;
            return self.eat(")").then_some(t);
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
            n if n.len() > 1 && n.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') => {
                Some(Ty::Const(n.to_string()))
            }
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
        "OperEx" => K::Op(text(j, "oper")?.into(), list(j, "args")?.iter().map(read_ex).collect::<Res<_>>()?),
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
            "TlaConstDecl" => r.consts.push(text(d, "name")?.into()),
            "TlaOperDecl" => match read_def(d) {
                Ok(x) => r.defs.push(x),
                // Only a definition that is used has to be readable.
                Err(e) => r.defs.push(Rc::new(Def {
                    name: text(d, "name")?.into(),
                    params: vec![],
                    body: op(Ty::Bool, UNREADABLE, vec![mk(Ty::Str, K::Str(e.to_string()))]),
                    recursive: false,
                })),
            },
            "TlaAssumeDecl" => {
                let body = read_ex(&d["body"])?;
                // The expressions can refer to an assumption by its name.
                if let Some(n) = d["name"].as_str() {
                    r.defs.push(Rc::new(Def { name: n.into(), params: vec![], body: body.clone(), recursive: false }));
                }
                r.assumes.push(body);
            }
            "TlaTheoremDecl" => (),
            o => return unsupported(format!("declarations of kind {o}")),
        }
    }
    Ok(r)
}

pub const UNREADABLE: &str = "rapalache!Unreadable";

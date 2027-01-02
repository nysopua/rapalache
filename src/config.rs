//! The configuration files of TLC: which definitions to check, and the values of the constants.
//! This follows `TlcConfigParserApalache` and `ConfigurationPassImpl` of Apalache, but what Apalache ignores although it matters is refused.

use crate::ir::*;
use crate::prep::mentions;
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Debug, Default)]
pub struct Config {
    pub init: Option<String>,
    pub next: Option<String>,
    /// SPECIFICATION: a definition of the form `Init /\ [][Next]_vars /\ fairness`
    pub spec: Option<String>,
    pub inv: Vec<String>,
    pub temporal: Vec<String>,
    pub deadlock: Option<bool>,
    bindings: Vec<(String, Binding)>,
    /// What has no influence on the result
    pub ignored: Vec<String>,
}

#[derive(Debug)]
enum Binding {
    /// `N = 3`
    Value(Value),
    /// `N <- Three`, where `Three` is a definition or a constant
    Definition(String),
}

#[derive(Debug)]
enum Value {
    Int(String),
    Bool(bool),
    Str(String),
    /// A name without quotes, which is only equal to itself
    Model(String),
    Set(Vec<Value>),
}

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Word(String),
    Int(String),
    Str(String),
    Sign(&'static str),
}

/// These are not names.
const KEYWORDS: [&str; 20] = [
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "ALIAS",
    "POSTCONDITION",
    "CHECK_DEADLOCK",
    "TRUE",
    "FALSE",
];

fn tokens(s: &str) -> Res<Vec<Token>> {
    let mut r = vec![];
    let mut s = s.trim_start();
    while let Some(c) = s.chars().next() {
        let word = |f: fn(char) -> bool, from: usize| s[from..].find(|c| !f(c)).map_or(s.len(), |i| i + from);
        let n = if s.starts_with("\\*") {
            s.find('\n').unwrap_or(s.len())
        } else if s.starts_with("(*") {
            match s[2..].find("*)") {
                Some(i) => i + 4,
                None => return input("the configuration file has a comment without an end"),
            }
        } else if let Some(t) = ["<-", "=", "{", "}", ","].into_iter().find(|t| s.starts_with(t)) {
            r.push(Token::Sign(t));
            t.len()
        } else if c == '"' {
            let Some(n) = s[1..].find(['"', '\n']).filter(|n| s[1 + n..].starts_with('"')) else {
                return input("the configuration file has a string without an end");
            };
            r.push(Token::Str(s[1..=n].to_string()));
            n + 2
        } else if c.is_ascii_digit() || c == '-' && s[1..].starts_with(|c: char| c.is_ascii_digit()) {
            let n = word(|c| c.is_ascii_digit(), 1);
            r.push(Token::Int(s[..n].to_string()));
            n
        } else if c.is_ascii_alphabetic() || c == '_' {
            let n = word(|c| c.is_ascii_alphanumeric() || c == '_', 0);
            r.push(Token::Word(s[..n].to_string()));
            n
        } else {
            let line = s.lines().next().unwrap_or_default();
            return input(format!("the configuration file has something that is not expected here: {line}"));
        };
        s = s[n..].trim_start();
    }
    Ok(r)
}

/// The rest of the tokens
struct Parser(std::iter::Peekable<std::vec::IntoIter<Token>>);

impl Parser {
    fn name(&mut self, after: &str) -> Res<String> {
        match self.0.next_if(|t| matches!(t, Token::Word(w) if !KEYWORDS.contains(&&**w))) {
            Some(Token::Word(w)) => Ok(w),
            _ => input(format!("the configuration file needs a name after {after}")),
        }
    }

    fn names(&mut self, after: &str) -> Res<Vec<String>> {
        let mut r = vec![self.name(after)?];
        while let Ok(n) = self.name(after) {
            r.push(n);
        }
        Ok(r)
    }

    fn value(&mut self, of: &str) -> Res<Value> {
        Ok(match self.0.next() {
            Some(Token::Int(i)) => Value::Int(i),
            Some(Token::Str(s)) => Value::Str(s),
            Some(Token::Word(w)) if w == "TRUE" || w == "FALSE" => Value::Bool(w == "TRUE"),
            Some(Token::Word(w)) if !KEYWORDS.contains(&&*w) => Value::Model(w),
            Some(Token::Sign("{")) => {
                let mut r = vec![];
                while self.0.next_if_eq(&Token::Sign("}")).is_none() {
                    if !r.is_empty() && self.0.next_if_eq(&Token::Sign(",")).is_none() {
                        return input(format!("the configuration file has a set without an end for {of}"));
                    }
                    r.push(self.value(of)?);
                }
                Value::Set(r)
            }
            _ => return input(format!("the configuration file has no value for {of} that can be read")),
        })
    }
}

fn once(place: &mut Option<String>, n: String, key: &str) -> Res<()> {
    match place.replace(n) {
        None => Ok(()),
        Some(_) => input(format!("the configuration file has {key} twice")),
    }
}

pub fn parse(text: &str) -> Res<Config> {
    let mut p = Parser(tokens(text)?.into_iter().peekable());
    let mut r = Config::default();
    while let Some(t) = p.0.next() {
        let Token::Word(key) = t else {
            return input(format!("the configuration file has {t:?} where a word such as INIT is needed"));
        };
        match &*key {
            "CONSTANT" | "CONSTANTS" => {
                let mut n = p.name(&key)?;
                loop {
                    let b = match p.0.next() {
                        Some(Token::Sign("=")) => Binding::Value(p.value(&n)?),
                        Some(Token::Sign("<-")) => Binding::Definition(p.name("<-")?),
                        _ => return input(format!("the configuration file needs = or <- after {n}")),
                    };
                    if r.bindings.iter().any(|b| b.0 == n) {
                        return input(format!("the configuration file gives {n} two values"));
                    }
                    r.bindings.push((n, b));
                    match p.name(&key) {
                        Ok(next) => n = next,
                        Err(_) => break,
                    }
                }
            }
            "INIT" => once(&mut r.init, p.name(&key)?, &key)?,
            "NEXT" => once(&mut r.next, p.name(&key)?, &key)?,
            "SPECIFICATION" => once(&mut r.spec, p.name(&key)?, &key)?,
            "INVARIANT" | "INVARIANTS" => r.inv.extend(p.names(&key)?),
            "PROPERTY" | "PROPERTIES" => r.temporal.extend(p.names(&key)?),
            "SYMMETRY" | "VIEW" | "ALIAS" => {
                p.name(&key)?;
                r.ignored.push(key);
            }
            "CHECK_DEADLOCK" => match p.0.next() {
                Some(Token::Word(w)) if w == "TRUE" || w == "FALSE" => {
                    if r.deadlock.replace(w == "TRUE").is_some_and(|old| old != (w == "TRUE")) {
                        return input("the configuration file has CHECK_DEADLOCK with TRUE and with FALSE");
                    }
                }
                _ => return input("the configuration file needs TRUE or FALSE after CHECK_DEADLOCK"),
            },
            "CONSTRAINT" | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" | "POSTCONDITION" => {
                return unsupported(format!("{key} in the configuration file. Apalache ignores it, and then the answer is about something else"));
            }
            _ => return input(format!("the configuration file has {key} where a word such as INIT is needed")),
        }
    }
    match (&r.spec, &r.init, &r.next) {
        (Some(_), None, None) | (None, Some(_), Some(_)) => Ok(r),
        _ => input("the configuration file needs INIT and NEXT, or SPECIFICATION"),
    }
}

/// The types of the places that use `n`
fn uses<'a>(e: &'a Ex, n: &str, out: &mut Vec<&'a Ty>) {
    match &e.k {
        K::Name(m) if **m == *n => out.push(&e.ty),
        K::Op(_, a) => a.iter().for_each(|x| uses(x, n, out)),
        K::Let(ds, b) => {
            ds.iter().for_each(|d| uses(&d.body, n, out));
            uses(b, n, out);
        }
        _ => (),
    }
}

impl Value {
    fn read(&self, n: &str, ty: &Ty) -> Res<E> {
        let k = match (self, ty) {
            (Value::Int(i), Ty::Int) => K::Int(i.clone()),
            (Value::Bool(b), Ty::Bool) => K::Bool(*b),
            (Value::Model(m), Ty::Str) => K::Str(format!("ModelValue_{m}")),
            (Value::Str(s), Ty::Str) if uninterpreted(s).is_none() => K::Str(s.clone()),
            (Value::Str(s), Ty::Const(t)) if uninterpreted(s) == Some(t) => K::Str(s.clone()),
            (Value::Set(xs), Ty::Set(t)) => K::Op("SET_ENUM".into(), xs.iter().map(|x| x.read(n, t)).collect::<Res<_>>()?),
            _ => {
                return input(format!(
                    "the value of {n} in the configuration file does not have the type of {n}. A name without quotes is a string for Apalache. \
                     For a value of a type such as PROC, write \"p1_OF_PROC\", or use --cinit"
                ));
            }
        };
        Ok(mk(ty.clone(), k))
    }
}

/// `"1_OF_PROC"` is a value of the uninterpreted type PROC.
fn uninterpreted(s: &str) -> Option<&str> {
    // The first part takes as much as it can, as in the regular expression of Apalache.
    s.match_indices("_OF_")
        .map(|(i, _)| (&s[..i], &s[i + 4..]))
        .filter(|(a, t)| {
            let word = |s: &str, f: fn(u8) -> bool| !s.is_empty() && s.bytes().all(f);
            word(a, |b| b.is_ascii_alphanumeric() || b == b'_')
                && word(t, |b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                && !t.starts_with(|c: char| c.is_ascii_digit())
        })
        .last()
        .map(|x| x.1)
}

/// What to check, after `configure`
pub struct Names {
    pub init: String,
    pub next: String,
    pub cinit: Option<String>,
    /// Does SPECIFICATION have a fairness condition?
    pub fair: bool,
}

const OVERRIDE: &str = "OVERRIDE_";

/// As in Apalache, a definition `OVERRIDE_N` takes the place of `N`, without a configuration file. Then a constant `N` is a definition.
pub fn overrides(m: &mut Module) -> Res<()> {
    let all: Vec<Rc<Def>> = m.defs.iter().filter(|d| d.name.starts_with(OVERRIDE)).cloned().collect();
    for d in all {
        let n: Rc<str> = d.name[OVERRIDE.len()..].into();
        if m.vars.contains(&n) {
            return input(format!("{} cannot replace the variable {n}", d.name));
        }
        let old = m.defs.iter().position(|x| x.name == n);
        let constant = m.const_types.get(&n);
        if old.is_some_and(|i| m.defs[i].params.len() != d.params.len()) || (constant.is_some() && !d.params.is_empty()) {
            return input(format!("{} and {n} do not have the same number of parameters", d.name));
        }
        let fits = match (constant, old) {
            (Some(ty), _) => ty == d.ty.result(),
            (None, Some(_)) => {
                let mut places = vec![];
                m.defs.iter().filter(|x| x.name != n).map(|x| &x.body).chain(&m.assumes).for_each(|x| uses(x, &n, &mut places));
                places.iter().all(|ty| d.ty.result().fits(ty.result()))
            }
            (None, None) => continue,
        };
        if !fits {
            return input(format!("{} has a type that does not fit where {n} is used", d.name));
        }
        if mentions(&d.body, &HashSet::from([n.clone()])) {
            return input(format!("{} uses {n}, which it replaces", d.name));
        }
        let new = Rc::new(Def { name: n.clone(), ..(*d).clone() });
        match old {
            Some(i) => m.defs[i] = new,
            None => {
                m.consts.retain(|c| *c != n);
                m.defs.push(new);
            }
        }
    }
    Ok(())
}

/// Puts the values of the constants and the other definitions into the module.
pub fn configure(c: &Config, m: &mut Module, cinit: Option<&str>) -> Res<Names> {
    let (mut values, mut definitions) = (vec![], vec![]);
    for (n, b) in &c.bindings {
        let constant = m.const_types.get(&**n);
        let old = m.defs.iter().position(|d| *d.name == **n);
        let ty = match (constant, old) {
            (Some(t), _) => t.clone(),
            (None, Some(i)) if m.defs[i].params.is_empty() => m.defs[i].ty.result().clone(),
            (None, Some(_)) => return unsupported(format!("another definition for {n}, which has parameters, in the configuration file")),
            (None, None) => return input(format!("{n} in the configuration file is not a CONSTANT, and not a definition")),
        };
        let e = match b {
            Binding::Value(_) if constant.is_none() && m.defs.iter().any(|d| d.name.strip_prefix(OVERRIDE) == Some(n)) => {
                return input(format!("{n} has a value in the configuration file, and also a definition {OVERRIDE}{n}"));
            }
            Binding::Value(v) => v.read(n, &ty)?,
            Binding::Definition(d) if m.const_types.get(&**d) == Some(&ty) => mk(ty.clone(), K::Name((**d).into())),
            Binding::Definition(d) => match m.defs.iter().find(|x| *x.name == **d) {
                None => return input(format!("the configuration file replaces {n} by {d}, which is not a definition")),
                Some(x) if !x.params.is_empty() => return input(format!("the configuration file replaces {n} by {d}, which has parameters")),
                Some(x) if *x.ty.result() != ty => return input(format!("the configuration file replaces {n} by {d}, which has another type")),
                Some(x) => op(ty.clone(), "OPER_APP", vec![mk(Ty::Oper(vec![], Rc::new(ty.clone())), K::Name(x.name.clone()))]),
            },
        };
        if constant.is_some() {
            let e = op(Ty::Bool, "EQ", vec![mk(ty, K::Name((**n).into())), e]);
            // A definition can use the constants that have a plain value.
            if let Binding::Value(_) = b { &mut values } else { &mut definitions }.push(e);
        } else {
            let i = old.expect("found above");
            m.defs[i] = Rc::new(Def { body: e, recursive: false, ..(*m.defs[i]).clone() });
        }
    }
    let mut cinit = cinit.map(str::to_string);
    values.extend(definitions);
    if !values.is_empty() {
        // As in Apalache, an existing `CInit` also counts.
        let n = cinit.get_or_insert_with(|| "CInit".into());
        match m.defs.iter_mut().find(|d| *d.name == **n) {
            Some(d) if d.params.is_empty() => {
                values.insert(0, d.body.clone());
                *d = Rc::new(Def { body: op(Ty::Bool, "AND", values), ..(**d).clone() });
            }
            Some(_) => return input(format!("{n} has parameters")),
            None => m.defs.push(Def::value((**n).into(), op(Ty::Bool, "AND", values))),
        }
    }
    let (init, next, fair) = match (&c.spec, &c.init, &c.next) {
        (Some(s), _, _) => parts(m, s)?,
        (None, Some(i), Some(n)) => (i.clone(), n.clone(), false),
        _ => unreachable!("the parser needs one of them"),
    };
    Ok(Names { init, next, cinit, fair })
}

/// The variables in a tuple such as `vars`
fn variables(m: &Module, e: &E) -> HashSet<Rc<str>> {
    let (mut todo, mut names, mut variables) = (vec![e], HashSet::new(), HashSet::new());
    while let Some(e) = todo.pop() {
        match (e.as_name(), e.as_op()) {
            (Some(n), _) if m.vars.contains(n) => _ = variables.insert(n.clone()),
            (_, Some(("TUPLE", a))) => todo.extend(a),
            (_, Some(("OPER_APP", [f]))) => {
                if let Some(d) = m.defs.iter().find(|d| Some(&d.name) == f.as_name()) {
                    // The file can replace a definition by itself.
                    if names.insert(d.name.clone()) {
                        todo.push(&d.body);
                    }
                }
            }
            _ => (),
        }
    }
    variables
}

/// `Init` and `Next` of `Init /\ [][Next]_vars /\ fairness`
fn parts(m: &Module, spec: &str) -> Res<(String, String, bool)> {
    fn flat<'a>(e: &'a E, out: &mut Vec<&'a E>) {
        match e.as_op() {
            Some(("AND", a)) => a.iter().for_each(|x| flat(x, out)),
            _ => out.push(e),
        }
    }
    fn applied(e: &E) -> Option<String> {
        match e.as_op() {
            Some(("OPER_APP", [f])) => f.as_name().map(|n| n.to_string()),
            _ => None,
        }
    }
    let Some(d) = m.defs.iter().find(|d| *d.name == *spec) else {
        return input(format!("{spec}, the SPECIFICATION of the configuration file, is not a definition"));
    };
    if !d.params.is_empty() {
        return input(format!("{spec}, the SPECIFICATION of the configuration file, has parameters"));
    }
    let (mut all, mut init, mut next, mut fair) = (vec![], vec![], vec![], false);
    flat(&d.body, &mut all);
    for e in all {
        let step = match e.as_op() {
            Some(("WEAK_FAIRNESS" | "STRONG_FAIRNESS", _)) => {
                fair = true;
                continue;
            }
            Some(("GLOBALLY", [b])) => b.as_op().and_then(|b| if let ("STUTTER", [a, v]) = b { Some((applied(a)?, v)) } else { None }),
            _ => None,
        };
        match (step, applied(e)) {
            (Some((n, v)), _) => {
                let same = variables(m, v);
                // Otherwise, a step can change the other variables in any way.
                if let Some(x) = m.vars.iter().find(|x| !same.contains(*x)) {
                    return unsupported(format!("[][{n}]_v in {spec}, where v is not a tuple with the variable {x}"));
                }
                next.push(n);
            }
            (None, Some(i)) => init.push(i),
            (None, None) => {
                return unsupported(format!("{spec} in another form than Init /\\ [][Next]_vars /\\ WF_vars(A), with names for Init and Next"))
            }
        }
    }
    match (&mut init[..], &mut next[..]) {
        ([i], [n]) => Ok((std::mem::take(i), std::mem::take(n), fair)),
        _ => unsupported(format!("{spec} in another form than Init /\\ [][Next]_vars /\\ WF_vars(A), with names for Init and Next")),
    }
}

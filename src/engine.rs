//! Translates expressions into SMT, after the encoding of Apalache (Konnov, Kukovec, Tran, OOPSLA 2019).
//!
//! A value is a cell of the arena. A Boolean, an integer or a string is an SMT term. A tuple or a record points to
//! the cells of its parts. A set points to the cells that *can* be its elements, each with a guard: an SMT formula
//! that says when the cell is in the set. So a set with n possible elements needs n guards, and no theory of sets.
//!
//! Unlike the Scala code, this translation has no constants and constraints for intermediate results: a guard is a
//! term, and Z3 shares equal terms. The only new constants are those for choices, so that a translation cannot
//! constrain the solver by accident.

use crate::ir::*;
use std::cell::OnceCell;
use std::collections::HashMap;
use std::rc::Rc;
use z3::ast::{Ast, AstKind, Bool, Int};

pub type Id = u32;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum V {
    B(Bool),
    I(Int),
    /// A string, or a value of an uninterpreted type: an index into `Engine::strings`.
    S(Int),
    Tup(Vec<Id>),
    /// Fields, sorted by name.
    Rec(Vec<(Rc<str>, Id)>),
    /// Possible elements with their guards. No cell comes twice, but two cells can be equal in a model.
    Set(Vec<(Id, Bool)>),
    /// `SUBSET S`, not expanded.
    Pow(Id),
    IntSet,
    NatSet,
    StrSet,
}

/// The values of the variables or the constants, by name.
pub type State = HashMap<Rc<str>, Id>;

enum Slot {
    Cell(Id),
    /// A LET definition, which is translated when it is first used.
    Lazy(E, Env, OnceCell<Id>),
}
pub struct Bind {
    name: Rc<str>,
    slot: Slot,
    next: Env,
}
pub type Env = Option<Rc<Bind>>;

pub fn bind(env: &Env, name: &Rc<str>, id: Id) -> Env {
    Some(Rc::new(Bind { name: name.clone(), slot: Slot::Cell(id), next: env.clone() }))
}
pub fn bind_defs(env: &Env, defs: &[Rc<Def>]) -> Env {
    let mut env = env.clone();
    for d in defs {
        let slot = Slot::Lazy(d.body.clone(), env.clone(), OnceCell::new());
        env = Some(Rc::new(Bind { name: d.name.clone(), slot, next: env }));
    }
    env
}

const MAX_POWERSET: usize = 12;
const MAX_PRODUCT: usize = 200_000;

#[derive(Default)]
pub struct Engine {
    cells: Vec<V>,
    ids: HashMap<V, Id>,
    eqs: HashMap<(Id, Id), Bool>,
    pub strings: Vec<String>,
    string_ids: HashMap<String, usize>,
    /// Constraints on the constants for choices. They always have a solution, whatever else holds.
    pub side: Vec<Bool>,
    pub consts: State,
    pub cur: State,
    pub next: State,
}

// ------------------------------------------------ terms, simplified as they are built

fn t(b: bool) -> Bool {
    Bool::from_bool(b)
}
pub fn not(a: &Bool) -> Bool {
    match a.as_bool() {
        Some(b) => t(!b),
        None => a.not(),
    }
}
pub fn and(xs: impl IntoIterator<Item = Bool>) -> Bool {
    junction(xs, true)
}
pub fn or(xs: impl IntoIterator<Item = Bool>) -> Bool {
    junction(xs, false)
}
fn junction(xs: impl IntoIterator<Item = Bool>, unit: bool) -> Bool {
    let mut v: Vec<Bool> = vec![];
    for x in xs {
        match x.as_bool() {
            Some(b) if b == unit => (),
            Some(_) => return t(!unit),
            None if v.last() == Some(&x) => (),
            None => v.push(x),
        }
    }
    match v.len() {
        0 => t(unit),
        1 => v.pop().unwrap(),
        _ if unit => Bool::and(&v),
        _ => Bool::or(&v),
    }
}
fn iff(a: &Bool, b: &Bool) -> Bool {
    if a == b {
        return t(true);
    }
    match (a.as_bool(), b.as_bool()) {
        (Some(x), _) => if x { b.clone() } else { not(b) },
        (_, Some(y)) => if y { a.clone() } else { not(a) },
        _ => a.iff(b),
    }
}
fn ite_bool(c: &Bool, a: &Bool, b: &Bool) -> Bool {
    if a == b {
        return a.clone();
    }
    match (c.as_bool(), a.as_bool(), b.as_bool()) {
        (Some(x), _, _) => if x { a.clone() } else { b.clone() },
        (_, Some(true), _) => or([c.clone(), b.clone()]),
        (_, Some(false), _) => and([not(c), b.clone()]),
        (_, _, Some(true)) => or([not(c), a.clone()]),
        (_, _, Some(false)) => and([c.clone(), a.clone()]),
        _ => c.ite(a, b),
    }
}
fn ite_int(c: &Bool, a: &Int, b: &Int) -> Int {
    if a == b {
        return a.clone();
    }
    match c.as_bool() {
        Some(x) => if x { a.clone() } else { b.clone() },
        None => c.ite(a, b),
    }
}
/// The value of a literal. Literals of more than 128 bits stay with Z3.
fn literal(a: &Int) -> Option<i128> {
    if a.kind() != AstKind::Numeral {
        return None;
    }
    a.as_i64().map(i128::from).or_else(|| a.to_string().parse().ok())
}
fn eq_int(a: &Int, b: &Int) -> Bool {
    if a == b {
        return t(true);
    }
    // Z3 keeps one copy of each term, so different literals are different numbers.
    if a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral {
        return t(false);
    }
    a.eq(b)
}

/// Rules out the evaluation of a big product before it starts.
fn small(n: usize) -> Res<()> {
    if n > MAX_PRODUCT {
        return unsupported(format!("a set with more than {MAX_PRODUCT} possible elements"));
    }
    Ok(())
}

impl Engine {
    pub fn cell(&self, id: Id) -> &V {
        &self.cells[id as usize]
    }

    pub fn add(&mut self, v: V) -> Id {
        if let Some(id) = self.ids.get(&v) {
            return *id;
        }
        let id = self.cells.len() as Id;
        self.cells.push(v.clone());
        self.ids.insert(v, id);
        id
    }

    /// A set from possible elements, where a cell can come several times.
    fn add_set(&mut self, elems: impl IntoIterator<Item = (Id, Bool)>) -> Id {
        let mut pos: HashMap<Id, usize> = HashMap::new();
        let mut v: Vec<(Id, Bool)> = vec![];
        for (e, g) in elems {
            if g.as_bool() == Some(false) {
                continue;
            }
            match pos.get(&e) {
                Some(&i) => v[i].1 = or([v[i].1.clone(), g]),
                None => {
                    pos.insert(e, v.len());
                    v.push((e, g));
                }
            }
        }
        self.add(V::Set(v))
    }

    fn string(&mut self, s: &str) -> Id {
        let n = match self.string_ids.get(s) {
            Some(&n) => n,
            None => {
                self.strings.push(s.to_string());
                self.string_ids.insert(s.to_string(), self.strings.len() - 1);
                self.strings.len() - 1
            }
        };
        self.add(V::S(Int::from_u64(n as u64)))
    }
    fn int(&mut self, i: i64) -> Id {
        self.add(V::I(Int::from_i64(i)))
    }
    fn boolean(&mut self, b: Bool) -> Id {
        self.add(V::B(b))
    }

    fn kind(&self, id: Id) -> &'static str {
        match self.cell(id) {
            V::B(_) => "a Boolean",
            V::I(_) => "an integer",
            V::S(_) => "a string",
            V::Tup(_) => "a tuple",
            V::Rec(_) => "a record",
            V::Set(_) => "a set",
            V::Pow(_) => "a powerset",
            V::IntSet | V::NatSet | V::StrSet => "an infinite set",
        }
    }

    // -------------------------------------------- equality and membership

    pub fn equal(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        let key = (a.min(b), a.max(b));
        if let Some(r) = self.eqs.get(&key) {
            return Ok(r.clone());
        }
        let r = match (self.cell(a).clone(), self.cell(b).clone()) {
            (V::B(x), V::B(y)) => iff(&x, &y),
            (V::I(x), V::I(y)) | (V::S(x), V::S(y)) => eq_int(&x, &y),
            (V::Tup(x), V::Tup(y)) if x.len() == y.len() => {
                let mut c = vec![];
                for (x, y) in x.iter().zip(&y) {
                    c.push(self.equal(*x, *y)?);
                }
                and(c)
            }
            (V::Rec(x), V::Rec(y)) => {
                if x.iter().map(|f| &f.0).ne(y.iter().map(|f| &f.0)) {
                    return unsupported("the comparison of records with different fields");
                }
                let mut c = vec![];
                for (x, y) in x.iter().zip(&y) {
                    c.push(self.equal(x.1, y.1)?);
                }
                and(c)
            }
            (V::Set(_), V::Set(_)) => {
                let x = self.subset(a, b)?;
                if x.as_bool() == Some(false) {
                    x
                } else {
                    and([x, self.subset(b, a)?])
                }
            }
            (V::Pow(x), V::Pow(y)) => self.equal(x, y)?,
            (V::Pow(_), V::Set(_)) | (V::Set(_), V::Pow(_)) => {
                let (a, b) = (self.expand(a)?, self.expand(b)?);
                self.equal(a, b)?
            }
            // Different infinite sets, or an infinite one and a finite one.
            (V::IntSet | V::NatSet, V::IntSet | V::NatSet | V::Set(_)) | (V::Set(_), V::IntSet | V::NatSet) => t(false),
            (V::StrSet, V::Set(_)) | (V::Set(_), V::StrSet) => t(false),
            _ => return unsupported(format!("the comparison of {} with {}", self.kind(a), self.kind(b))),
        };
        self.eqs.insert(key, r.clone());
        Ok(r)
    }

    fn subset(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        let a = self.expand(a)?;
        let V::Set(es) = self.cell(a).clone() else { unreachable!() };
        let mut c = vec![];
        for (e, g) in es {
            let m = self.member(e, b)?;
            let x = or([not(&g), m]);
            if x.as_bool() == Some(false) {
                return Ok(x);
            }
            c.push(x);
        }
        Ok(and(c))
    }

    pub fn member(&mut self, x: Id, set: Id) -> Res<Bool> {
        Ok(match self.cell(set).clone() {
            V::Set(es) => {
                // The cell itself, if its guard is true, needs no comparisons.
                if es.iter().any(|(e, g)| *e == x && g.as_bool() == Some(true)) {
                    return Ok(t(true));
                }
                let mut d = vec![];
                for (e, g) in es {
                    let q = self.equal(x, e)?;
                    d.push(and([g, q]));
                }
                or(d)
            }
            V::Pow(s) => self.subset(x, s)?,
            V::IntSet | V::StrSet => t(true),
            V::NatSet => match self.cell(x) {
                V::I(i) => self.compare("GE", i, &Int::from_i64(0)),
                _ => return input("Nat has only integers"),
            },
            _ => return input(format!("{} is used as a set", self.kind(set))),
        })
    }

    /// `x \in S`, where S need not be computed. This way, S can be infinite or large.
    fn member_of(&mut self, x: Id, set: &E, env: &Env) -> Res<Bool> {
        match set.as_op() {
            Some(("INT_RANGE", [a, b])) => {
                let (V::I(i), lo, hi) = (self.cell(x).clone(), self.integer(a, env)?, self.integer(b, env)?) else {
                    return input("an interval has only integers");
                };
                return Ok(and([self.compare("LE", &lo, &i), self.compare("LE", &i, &hi)]));
            }
            Some(("SET_POWERSET", [s])) => {
                let V::Set(es) = self.cell(x).clone() else { return Ok(self.eval(set, env).and_then(|s| self.member(x, s))?) };
                let mut c = vec![];
                for (e, g) in es {
                    let m = self.member_of(e, s, env)?;
                    c.push(or([not(&g), m]));
                }
                return Ok(and(c));
            }
            Some(("SET_TIMES", ss)) => {
                if let V::Tup(xs) = self.cell(x).clone() {
                    let mut c = vec![];
                    for (x, s) in xs.iter().zip(ss) {
                        c.push(self.member_of(*x, s, env)?);
                    }
                    return Ok(and(c));
                }
            }
            Some(("RECORD_SET", a)) => {
                if let V::Rec(fs) = self.cell(x).clone() {
                    let mut c = vec![];
                    for p in a.chunks(2) {
                        let k = literal_name(&p[0])?;
                        let Some(f) = fs.iter().find(|f| *f.0 == *k) else {
                            return unsupported("a record and a set of records with different fields");
                        };
                        c.push(self.member_of(f.1, &p[1], env)?);
                    }
                    if fs.len() != a.len() / 2 {
                        return unsupported("a record and a set of records with different fields");
                    }
                    return Ok(and(c));
                }
            }
            Some(("SET_UNION2", [a, b])) => {
                let (a, b) = (self.member_of(x, a, env)?, self.member_of(x, b, env)?);
                return Ok(or([a, b]));
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let m = self.member_of(x, s, env)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let p = self.holds(p, &bind(env, v.as_name().unwrap(), x), false, false)?;
                return Ok(and([m, p]));
            }
            _ => (),
        }
        let s = self.eval(set, env)?;
        self.member(x, s)
    }

    /// Turns a powerset into a set of its subsets, and leaves a finite set as it is.
    fn expand(&mut self, set: Id) -> Res<Id> {
        match self.cell(set).clone() {
            V::Set(_) => Ok(set),
            V::Pow(s) => {
                let s = self.expand(s)?;
                let V::Set(es) = self.cell(s).clone() else { unreachable!() };
                if es.len() > MAX_POWERSET {
                    return unsupported(format!("the enumeration of SUBSET S for more than {MAX_POWERSET} possible elements"));
                }
                let mut subsets = vec![];
                for bits in 0u32..1 << es.len() {
                    let part = es.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, x)| x.clone());
                    let (ids, guards): (Vec<_>, Vec<_>) = part.unzip();
                    let sub = self.add_set(ids.into_iter().map(|i| (i, t(true))));
                    subsets.push((sub, and(guards)));
                }
                Ok(self.add_set(subsets))
            }
            V::IntSet | V::NatSet | V::StrSet => unsupported("going through the elements of an infinite set"),
            _ => input(format!("{} is used as a set", self.kind(set))),
        }
    }

    fn elems(&mut self, set: Id) -> Res<Vec<(Id, Bool)>> {
        let s = self.expand(set)?;
        let V::Set(es) = self.cell(s).clone() else { unreachable!() };
        Ok(es)
    }

    // -------------------------------------------- choices

    /// `n` formulas, exactly one of which holds in each model. Which one is up to the solver.
    pub fn oracle(&mut self, n: usize) -> Vec<Bool> {
        let mut r = vec![];
        let mut before = vec![];
        for _ in 1..n {
            let p = Bool::fresh_const("pick");
            r.push(and(before.iter().cloned().chain([p.clone()])));
            // Keep one formula for "none so far", so that the size of all of them together stays linear.
            before = vec![and(before.into_iter().chain([not(&p)]))];
        }
        r.push(and(before));
        r
    }

    /// The cell whose guard holds. If no guard holds, the result is some value of the same shape.
    /// This is CherryPick in Apalache.
    pub fn merge(&mut self, guards: &[Bool], cells: &[Id]) -> Res<Id> {
        let mut gs: Vec<Bool> = vec![];
        let mut cs: Vec<Id> = vec![];
        for (g, c) in guards.iter().zip(cells) {
            match cs.iter().position(|x| x == c) {
                Some(i) => gs[i] = or([gs[i].clone(), g.clone()]),
                None => {
                    gs.push(g.clone());
                    cs.push(*c);
                }
            }
        }
        if cs.len() == 1 {
            return Ok(cs[0]);
        }
        let vs: Vec<V> = cs.iter().map(|c| self.cell(*c).clone()).collect();
        let mixed = |e: &Engine| {
            unsupported(format!("a choice between {} and {}", e.kind(cs[0]), e.kind(*cs.last().unwrap())))
        };
        match &vs[0] {
            V::B(_) => {
                let mut r = None;
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let V::B(b) = v else { return mixed(self) };
                    r = Some(r.map_or(b.clone(), |r| ite_bool(g, b, &r)));
                }
                Ok(self.add(V::B(r.unwrap())))
            }
            V::I(_) | V::S(_) => {
                let is_int = matches!(vs[0], V::I(_));
                let mut r = None;
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let i = match v {
                        V::I(i) if is_int => i,
                        V::S(i) if !is_int => i,
                        _ => return mixed(self),
                    };
                    r = Some(r.map_or(i.clone(), |r| ite_int(g, i, &r)));
                }
                let r = r.unwrap();
                Ok(self.add(if is_int { V::I(r) } else { V::S(r) }))
            }
            V::Tup(first) => {
                let mut parts = vec![];
                for i in 0..first.len() {
                    let mut col = vec![];
                    for v in &vs {
                        match v {
                            V::Tup(x) if x.len() == first.len() => col.push(x[i]),
                            _ => return mixed(self),
                        }
                    }
                    parts.push(self.merge(&gs, &col)?);
                }
                Ok(self.add(V::Tup(parts)))
            }
            V::Rec(first) => {
                let mut parts = vec![];
                for (i, (name, _)) in first.iter().enumerate() {
                    let mut col = vec![];
                    for v in &vs {
                        match v {
                            V::Rec(x) if x.len() == first.len() && x[i].0 == *name => col.push(x[i].1),
                            V::Rec(_) => return unsupported("a choice between records with different fields"),
                            _ => return mixed(self),
                        }
                    }
                    parts.push((name.clone(), self.merge(&gs, &col)?));
                }
                Ok(self.add(V::Rec(parts)))
            }
            _ => {
                let mut sets = vec![];
                for c in &cs {
                    sets.push(self.elems(*c)?);
                }
                // A cell that is in several sets stays as it is.
                let mut count: HashMap<Id, usize> = HashMap::new();
                for (e, _) in sets.iter().flatten() {
                    *count.entry(*e).or_default() += 1;
                }
                let mut out = vec![];
                let mut rest: Vec<Vec<(Id, Bool)>> = vec![];
                for (g, s) in gs.iter().zip(&sets) {
                    let mut own = vec![];
                    for (e, m) in s {
                        let m = and([g.clone(), m.clone()]);
                        if count[e] > 1 { out.push((*e, m)) } else { own.push((*e, m)) }
                    }
                    rest.push(own);
                }
                // Of the others, the i-th cells of all sets share one new cell, since only one set is taken.
                for i in 0..rest.iter().map(Vec::len).max().unwrap_or(0) {
                    let (mut g2, mut c2, mut m2) = (vec![], vec![], vec![]);
                    for (g, own) in gs.iter().zip(&rest) {
                        if let Some((e, m)) = own.get(i) {
                            g2.push(g.clone());
                            c2.push(*e);
                            m2.push(m.clone());
                        }
                    }
                    out.push((self.merge(&g2, &c2)?, or(m2)));
                }
                Ok(self.add_set(out))
            }
        }
    }

    /// A value about which nothing is known, but its shape.
    fn arbitrary(&mut self, like: Id) -> Id {
        let v = match self.cell(like).clone() {
            V::B(_) => V::B(Bool::fresh_const("any")),
            V::I(_) => V::I(Int::fresh_const("any")),
            V::S(_) => V::S(Int::fresh_const("any")),
            V::Tup(xs) => V::Tup(xs.into_iter().map(|x| self.arbitrary(x)).collect()),
            V::Rec(xs) => V::Rec(xs.into_iter().map(|(n, x)| (n, self.arbitrary(x))).collect()),
            V::Set(es) => V::Set(es.into_iter().map(|(e, _)| (e, Bool::fresh_const("any"))).collect()),
            v => v,
        };
        self.add(v)
    }

    fn default(&mut self, ty: &Ty) -> Res<Id> {
        let v = match ty {
            Ty::Int => V::I(Int::from_i64(0)),
            Ty::Bool => V::B(t(false)),
            Ty::Str | Ty::Const(_) => return Ok(self.string("None")),
            Ty::Set(_) => V::Set(vec![]),
            Ty::Tup(ts) => V::Tup(ts.iter().map(|x| self.default(x)).collect::<Res<_>>()?),
            Ty::Rec(fs) => V::Rec(fs.iter().map(|(n, x)| Ok((n.as_str().into(), self.default(x)?))).collect::<Res<_>>()?),
            Ty::Other(o) => return unsupported(format!("a value of type {o}")),
        };
        Ok(self.add(v))
    }

    /// Takes some element of a set, and says when it is one: `None` if the set has no possible elements.
    fn pick_from(&mut self, set: Id) -> Res<Option<(Id, Bool)>> {
        Ok(Some(match self.cell(set).clone() {
            V::IntSet => (self.add(V::I(Int::fresh_const("int"))), t(true)),
            V::NatSet => {
                let i = Int::fresh_const("nat");
                (self.add(V::I(i.clone())), i.ge(Int::from_i64(0)))
            }
            V::Pow(s) => {
                let es = self.elems(s)?;
                let sub = es.into_iter().map(|(e, g)| (e, and([g, Bool::fresh_const("sub")]))).collect::<Vec<_>>();
                (self.add_set(sub), t(true))
            }
            V::Set(es) => {
                if es.is_empty() {
                    return Ok(None);
                }
                let o = self.oracle(es.len());
                let cells: Vec<Id> = es.iter().map(|e| e.0).collect();
                let c = self.merge(&o, &cells)?;
                (c, or(o.iter().zip(&es).map(|(o, e)| and([o.clone(), e.1.clone()]))))
            }
            V::StrSet => return unsupported("a choice from STRING"),
            _ => return input(format!("{} is used as a set", self.kind(set))),
        }))
    }

    /// `pick_from` for an expression, so that the set can be infinite or large.
    pub fn pick(&mut self, set: &E, env: &Env) -> Res<Option<(Id, Bool)>> {
        match set.as_op() {
            Some(("INT_RANGE", [a, b])) => {
                let (lo, hi) = (self.integer(a, env)?, self.integer(b, env)?);
                let i = Int::fresh_const("int");
                let g = and([self.compare("LE", &lo, &i), self.compare("LE", &i, &hi)]);
                Ok(Some((self.add(V::I(i)), g)))
            }
            Some(("SET_TIMES", ss)) => {
                let (mut xs, mut gs) = (vec![], vec![]);
                for s in ss {
                    let Some((x, g)) = self.pick(s, env)? else { return Ok(None) };
                    xs.push(x);
                    gs.push(g);
                }
                Ok(Some((self.add(V::Tup(xs)), and(gs))))
            }
            Some(("RECORD_SET", a)) => {
                let (mut xs, mut gs) = (vec![], vec![]);
                for p in a.chunks(2) {
                    let Some((x, g)) = self.pick(&p[1], env)? else { return Ok(None) };
                    xs.push((literal_name(&p[0])?.into(), x));
                    gs.push(g);
                }
                Ok(Some((self.record(xs), and(gs))))
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let Some((x, g)) = self.pick(s, env)? else { return Ok(None) };
                let p = self.holds(p, &bind(env, v.as_name().unwrap(), x), false, false)?;
                Ok(Some((x, and([g, p]))))
            }
            _ => {
                let s = self.eval(set, env)?;
                self.pick_from(s)
            }
        }
    }

    // -------------------------------------------- expressions

    fn record(&mut self, mut fields: Vec<(Rc<str>, Id)>) -> Id {
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        self.add(V::Rec(fields))
    }

    fn compare(&self, o: &str, a: &Int, b: &Int) -> Bool {
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            return t(match o {
                "LT" => x < y,
                "LE" => x <= y,
                "GT" => x > y,
                _ => x >= y,
            });
        }
        match o {
            "LT" => a.lt(b),
            "LE" => a.le(b),
            "GT" => a.gt(b),
            _ => a.ge(b),
        }
    }

    fn arith(&mut self, o: &str, a: &Int, b: &Int) -> Res<Int> {
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            // `div_euclid` is the division of SMT-LIB, which Apalache uses as well.
            let r = match o {
                "PLUS" => x.checked_add(y),
                "MINUS" => x.checked_sub(y),
                "MULT" => x.checked_mul(y),
                "DIV" | "MOD" if y == 0 => return input("division by zero"),
                "DIV" => x.checked_div_euclid(y),
                "MOD" => x.checked_rem_euclid(y),
                _ => u32::try_from(y).ok().and_then(|y| x.checked_pow(y)),
            };
            if let Some(r) = r {
                return Ok(Int::from_i128(r));
            }
        }
        Ok(match o {
            "PLUS" => Int::add(&[a, b]),
            "MINUS" => Int::sub(&[a, b]),
            "MULT" => Int::mul(&[a, b]),
            "DIV" => a.div(b),
            "MOD" => a.modulo(b),
            _ => return unsupported("powers other than of small constants"),
        })
    }

    fn integer(&mut self, e: &E, env: &Env) -> Res<Int> {
        let c = self.eval(e, env)?;
        match self.cell(c) {
            V::I(i) => Ok(i.clone()),
            _ => input(format!("{} is used as an integer", self.kind(c))),
        }
    }

    /// Calls `f` for each combination of possible elements of the sets in `args`: x1, S1, x2, S2, ...
    fn product(
        &mut self,
        args: &[E],
        env: &Env,
        f: &mut dyn FnMut(&mut Self, &Env, Bool) -> Res<()>,
    ) -> Res<()> {
        let mut sets = vec![];
        let mut size = 1usize;
        for p in args.chunks(2) {
            let s = self.eval(&p[1], env)?;
            let es = self.elems(s)?;
            size = size.saturating_mul(es.len());
            sets.push((p[0].as_name().unwrap().clone(), es));
        }
        small(size)?;
        fn go(
            this: &mut Engine,
            sets: &[(Rc<str>, Vec<(Id, Bool)>)],
            env: &Env,
            g: Bool,
            f: &mut dyn FnMut(&mut Engine, &Env, Bool) -> Res<()>,
        ) -> Res<()> {
            let Some(((x, es), rest)) = sets.split_first() else { return f(this, env, g) };
            for (e, h) in es {
                go(this, rest, &bind(env, x, *e), and([g.clone(), h.clone()]), f)?;
            }
            Ok(())
        }
        go(self, &sets, env, t(true), f)
    }

    fn lookup(&mut self, n: &Rc<str>, env: &Env) -> Res<Id> {
        let mut e = env;
        while let Some(b) = e {
            if b.name == *n {
                return match &b.slot {
                    Slot::Cell(id) => Ok(*id),
                    Slot::Lazy(x, env, cache) => {
                        if let Some(id) = cache.get() {
                            return Ok(*id);
                        }
                        let id = self.eval(x, env)?;
                        Ok(*cache.get_or_init(|| id))
                    }
                };
            }
            e = &b.next;
        }
        if let Some(id) = self.cur.get(n).or_else(|| self.consts.get(n)) {
            return Ok(*id);
        }
        input(format!("{n} has no value here (a CONSTANT needs --cinit)"))
    }

    pub fn eval(&mut self, e: &E, env: &Env) -> Res<Id> {
        let (o, a) = match &e.k {
            K::Name(n) => return self.lookup(n, env),
            K::Int(s) => {
                let i = match s.parse::<i64>() {
                    Ok(i) => Int::from_i64(i),
                    Err(_) => s.parse::<Int>().map_err(|_| Error::Input(format!("the integer {s}")))?,
                };
                return Ok(self.add(V::I(i)));
            }
            K::Bool(b) => return Ok(self.boolean(t(*b))),
            K::Str(s) => return Ok(self.string(s)),
            K::IntSet => return Ok(self.add(V::IntSet)),
            K::NatSet => return Ok(self.add(V::NatSet)),
            K::StrSet => return Ok(self.add(V::StrSet)),
            K::BoolSet => {
                let (f, u) = (self.boolean(t(false)), self.boolean(t(true)));
                return Ok(self.add_set([(f, t(true)), (u, t(true))]));
            }
            K::Let(ds, b) => return self.eval(b, &bind_defs(env, ds)),
            K::Op(o, a) => (&**o, &a[..]),
        };
        Ok(match (o, a) {
            ("PRIME", [x]) => {
                let n = x.as_name().expect("the preprocessor moves primes to the variables");
                match self.next.get(n) {
                    Some(id) => *id,
                    None => return input(format!("{n}' has no value here")),
                }
            }
            ("PLUS" | "MINUS" | "MULT" | "DIV" | "MOD" | "POW", [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let r = self.arith(o, &x, &y)?;
                self.add(V::I(r))
            }
            ("UNARY_MINUS", [x]) => {
                let x = self.integer(x, env)?;
                let r = self.arith("MINUS", &Int::from_i64(0), &x)?;
                self.add(V::I(r))
            }
            ("IF_THEN_ELSE", [c, x, y]) if e.ty != Ty::Bool => {
                let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.eval(x, env),
                    Some(false) => return self.eval(y, env),
                    None => (),
                }
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                self.merge(&[c.clone(), not(&c)], &[x, y])?
            }
            ("CASE" | "CASE_OTHER", _) if e.ty != Ty::Bool => {
                // As in Apalache: the first arm whose guard holds, or else OTHER, or else the last arm.
                let (arms, other) = if o == "CASE" { (a, None) } else { (&a[1..], Some(&a[0])) };
                let n = arms.len() / 2;
                let (mut gs, mut cs) = (vec![], vec![]);
                let mut before = t(true);
                for (i, p) in arms.chunks(2).enumerate() {
                    if other.is_none() && i == n - 1 {
                        gs.push(before.clone());
                        cs.push(self.eval(&p[1], env)?);
                        break;
                    }
                    let g = self.holds(&p[0], env, false, false)?;
                    if g.as_bool() != Some(false) {
                        gs.push(and([before.clone(), g.clone()]));
                        cs.push(self.eval(&p[1], env)?);
                    }
                    before = and([before, not(&g)]);
                }
                if let Some(x) = other {
                    gs.push(before);
                    cs.push(self.eval(x, env)?);
                }
                self.merge(&gs, &cs)?
            }
            ("TUPLE", _) => {
                let xs = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                if matches!(e.ty, Ty::Other(_)) {
                    return unsupported(format!("<<...>> of type {:?}", e.ty));
                }
                self.add(V::Tup(xs))
            }
            ("RECORD", _) => {
                let mut fs = vec![];
                for p in a.chunks(2) {
                    fs.push((literal_name(&p[0])?.into(), self.eval(&p[1], env)?));
                }
                self.record(fs)
            }
            ("FUN_APP", [f, i]) => {
                let f = self.eval(f, env)?;
                self.part(f, i)?
            }
            ("DOMAIN", [f]) => {
                let f = self.eval(f, env)?;
                let ids: Vec<Id> = match self.cell(f).clone() {
                    V::Tup(xs) => (1..=xs.len()).map(|i| self.int(i as i64)).collect(),
                    V::Rec(fs) => fs.iter().map(|f| self.string(&f.0)).collect(),
                    _ => return unsupported("functions"),
                };
                self.add_set(ids.into_iter().map(|i| (i, t(true))))
            }
            ("EXCEPT", _) => {
                let mut f = self.eval(&a[0], env)?;
                for p in a[1..].chunks(2) {
                    let Some(("TUPLE", path)) = p[0].as_op() else { return unsupported("this form of EXCEPT") };
                    let v = self.eval(&p[1], env)?;
                    f = self.update(f, path, v)?;
                }
                f
            }
            ("SET_ENUM", _) => {
                let es = a.iter().map(|x| Ok((self.eval(x, env)?, t(true)))).collect::<Res<Vec<_>>>()?;
                self.add_set(es)
            }
            ("INT_RANGE", [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let (Some(x), Some(y)) = (literal(&x), literal(&y)) else {
                    return unsupported("the elements of a..b, if a or b is not a constant");
                };
                if x > y {
                    return Ok(self.add(V::Set(vec![])));
                }
                small(usize::try_from(y - x).unwrap_or(usize::MAX))?;
                let ids: Vec<Id> = (x..=y).map(|i| self.add(V::I(Int::from_i128(i)))).collect();
                self.add_set(ids.into_iter().map(|i| (i, t(true))))
            }
            ("SET_UNION2", [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                let es = self.elems(x)?.into_iter().chain(self.elems(y)?).collect::<Vec<_>>();
                self.add_set(es)
            }
            ("SET_INTERSECT" | "SET_MINUS", [x, y]) => {
                let (x, s) = (self.eval(x, env)?, self.eval(y, env)?);
                let mut es = vec![];
                for (c, g) in self.elems(x)? {
                    let m = self.member(c, s)?;
                    es.push((c, and([g, if o == "SET_MINUS" { not(&m) } else { m }])));
                }
                self.add_set(es)
            }
            ("SET_UNARY_UNION", [x]) => {
                let x = self.eval(x, env)?;
                let mut es = vec![];
                for (s, g) in self.elems(x)? {
                    for (c, h) in self.elems(s)? {
                        es.push((c, and([g.clone(), h])));
                    }
                }
                self.add_set(es)
            }
            ("SET_POWERSET", [x]) => {
                let s = self.eval(x, env)?;
                self.add(V::Pow(s))
            }
            ("SET_FILTER", [x, s, p]) => {
                let s = self.eval(s, env)?;
                let x = x.as_name().unwrap();
                let mut es = vec![];
                for (c, g) in self.elems(s)? {
                    let h = self.holds(p, &bind(env, x, c), false, false)?;
                    es.push((c, and([g, h])));
                }
                self.add_set(es)
            }
            ("SET_MAP", _) => {
                let mut es = vec![];
                self.product(&a[1..], env, &mut |this, env, g| {
                    if g.as_bool() != Some(false) {
                        es.push((this.eval(&a[0], env)?, g));
                    }
                    Ok(())
                })?;
                self.add_set(es)
            }
            ("SET_TIMES", _) | ("RECORD_SET", _) => {
                let rec = o == "RECORD_SET";
                let mut rows: Vec<(Vec<Id>, Bool)> = vec![(vec![], t(true))];
                let sets: Vec<&E> = if rec { a.chunks(2).map(|p| &p[1]).collect() } else { a.iter().collect() };
                for s in sets {
                    let s = self.eval(s, env)?;
                    let es = self.elems(s)?;
                    small(rows.len().saturating_mul(es.len()))?;
                    rows = rows
                        .iter()
                        .flat_map(|(r, g)| {
                            es.iter().map(move |(e, h)| {
                                (r.iter().copied().chain([*e]).collect(), and([g.clone(), h.clone()]))
                            })
                        })
                        .collect();
                }
                let mut es = vec![];
                for (r, g) in rows {
                    let c = if rec {
                        let names = a.chunks(2).map(|p| Ok(literal_name(&p[0])?.into())).collect::<Res<Vec<Rc<str>>>>()?;
                        self.record(names.into_iter().zip(r).collect())
                    } else {
                        self.add(V::Tup(r))
                    };
                    es.push((c, g));
                }
                self.add_set(es)
            }
            ("FiniteSets!Cardinality", [s]) => {
                let s = self.eval(s, env)?;
                let es = self.elems(s)?;
                let mut n = 0;
                let mut terms = vec![];
                for (i, (x, g)) in es.iter().enumerate() {
                    // Count a cell unless an equal one was counted before.
                    let mut c = vec![g.clone()];
                    for (y, h) in &es[..i] {
                        let q = self.equal(*x, *y)?;
                        c.push(not(&and([h.clone(), q])));
                    }
                    let c = and(c);
                    match c.as_bool() {
                        Some(true) => n += 1,
                        Some(false) => (),
                        None => terms.push(c.ite(&Int::from_i64(1), &Int::from_i64(0))),
                    }
                }
                let mut sum = Int::from_i64(n);
                if !terms.is_empty() {
                    terms.push(sum);
                    sum = Int::add(&terms);
                }
                self.add(V::I(sum))
            }
            ("CHOOSE3", _) | ("Apalache!Guess", _) => {
                let set = if o == "CHOOSE3" {
                    let s = op(a[1].ty.clone(), "SET_FILTER", a.to_vec());
                    self.eval(&s, env)?
                } else {
                    self.eval(&a[0], env)?
                };
                let es = self.elems(set)?;
                if es.is_empty() {
                    return self.default(&e.ty);
                }
                // The last choice is for the empty set. Then nothing is known about the result.
                let any = self.arbitrary(es[0].0);
                let o = self.oracle(es.len() + 1);
                let empty = and(es.iter().map(|x| not(&x.1)));
                let ok = o.iter().zip(es.iter().map(|x| x.1.clone()).chain([empty]));
                let ok = or(ok.map(|(o, g)| and([o.clone(), g])));
                self.side.push(ok);
                let cells: Vec<Id> = es.iter().map(|x| x.0).chain([any]).collect();
                self.merge(&o, &cells)?
            }
            _ if e.ty == Ty::Bool => {
                let b = self.holds(e, env, false, false)?;
                self.boolean(b)
            }
            _ => return unsupported(format!("the operator {o} with {} arguments, of type {:?}", a.len(), e.ty)),
        })
    }

    /// `f[i]` for a tuple or a record.
    fn part(&mut self, f: Id, i: &E) -> Res<Id> {
        match self.cell(f) {
            V::Tup(xs) => match &i.k {
                K::Int(n) => match n.parse::<usize>().ok().and_then(|n| xs.get(n.wrapping_sub(1))) {
                    Some(x) => Ok(*x),
                    None => input(format!("a tuple has no element {n}")),
                },
                _ => unsupported("an index into a tuple that is not a constant"),
            },
            V::Rec(fs) => {
                let k = literal_name(i)?;
                match fs.iter().find(|x| *x.0 == *k) {
                    Some(x) => Ok(x.1),
                    None => input(format!("a record has no field {k}")),
                }
            }
            _ => unsupported("functions and sequences"),
        }
    }

    /// `[f EXCEPT ![path] = v]` for tuples and records.
    fn update(&mut self, f: Id, path: &[E], v: Id) -> Res<Id> {
        let Some((i, rest)) = path.split_first() else { return Ok(v) };
        let old = self.part(f, i)?;
        let new = self.update(old, rest, v)?;
        let cell = match self.cell(f).clone() {
            V::Tup(mut xs) => {
                let K::Int(n) = &i.k else { unreachable!() };
                xs[n.parse::<usize>().unwrap() - 1] = new;
                V::Tup(xs)
            }
            V::Rec(mut fs) => {
                let k = literal_name(i)?;
                fs.iter_mut().find(|x| *x.0 == *k).unwrap().1 = new;
                V::Rec(fs)
            }
            _ => unreachable!("part() accepts only tuples and records"),
        };
        Ok(self.add(cell))
    }

    /// The truth of `e`, or of its negation if `neg`.
    ///
    /// With `witness`, the result is only used where it helps the solver if it is true. Then it is enough that an
    /// existential quantifier takes one element of the solver's choice, instead of trying each one (Skolemization).
    pub fn holds(&mut self, e: &E, env: &Env, neg: bool, witness: bool) -> Res<Bool> {
        let (o, a) = match &e.k {
            K::Bool(b) => return Ok(t(*b != neg)),
            K::Let(ds, b) => return self.holds(b, &bind_defs(env, ds), neg, witness),
            K::Op(o, a) => (&**o, &a[..]),
            _ => {
                let c = self.eval(e, env)?;
                return self.truth(c, neg);
            }
        };
        // A conjunction or a disjunction stops at the first part that decides it.
        let parts = |this: &mut Self, conj: bool, ps: &[(&E, bool)]| -> Res<Bool> {
            let conj = conj != neg;
            let mut r = vec![];
            for (p, n) in ps {
                let b = this.holds(p, env, *n != neg, witness)?;
                if b.as_bool() == Some(!conj) {
                    return Ok(b);
                }
                r.push(b);
            }
            Ok(if conj { and(r) } else { or(r) })
        };
        let atom = match (o, a) {
            ("AND", _) => return parts(self, true, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            ("OR", _) => return parts(self, false, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            ("IMPLIES", [x, y]) => return parts(self, false, &[(x, true), (y, false)]),
            ("NOT", [x]) => return self.holds(x, env, !neg, witness),
            ("IF_THEN_ELSE", [c, x, y]) => {
                let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.holds(x, env, neg, witness),
                    Some(false) => return self.holds(y, env, neg, witness),
                    None => (),
                }
                let (x, y) = (self.holds(x, env, neg, witness)?, self.holds(y, env, neg, witness)?);
                return Ok(ite_bool(&c, &x, &y));
            }
            ("CASE" | "CASE_OTHER", _) => {
                // As in Apalache, all arms count, even if their guards overlap.
                let (arms, other) = if o == "CASE" { (a, None) } else { (&a[1..], Some(&a[0])) };
                let mut d: Vec<E> = arms.chunks(2).map(|p| op(Ty::Bool, "AND", p.to_vec())).collect();
                if let Some(x) = other {
                    let none = arms.chunks(2).map(|p| op(Ty::Bool, "NOT", vec![p[0].clone()]));
                    d.push(op(Ty::Bool, "AND", none.chain([x.clone()]).collect()));
                }
                return self.holds(&op(Ty::Bool, "OR", d), env, neg, witness);
            }
            ("EXISTS3" | "FORALL3", [x, s, p]) => {
                let x = x.as_name().unwrap();
                let neg_body = neg;
                if (o == "EXISTS3") != neg && witness {
                    let Some((c, g)) = self.pick(s, env)? else { return Ok(t(false)) };
                    if g.as_bool() == Some(false) {
                        return Ok(g);
                    }
                    let b = self.holds(p, &bind(env, x, c), neg_body, true)?;
                    return Ok(and([g, b]));
                }
                let exists = (o == "EXISTS3") != neg;
                let s = self.eval(s, env)?;
                let mut r = vec![];
                for (c, g) in self.elems(s)? {
                    let b = self.holds(p, &bind(env, x, c), neg_body, witness)?;
                    let b = if exists { and([g, b]) } else { or([not(&g), b]) };
                    if b.as_bool() == Some(exists) {
                        return Ok(b);
                    }
                    r.push(b);
                }
                return Ok(if exists { or(r) } else { and(r) });
            }
            ("EQUIV", [x, y]) => {
                let (x, y) = (self.holds(x, env, false, false)?, self.holds(y, env, false, false)?);
                iff(&x, &y)
            }
            ("EQ" | "NE" | "Apalache!:=", [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                let r = self.equal(x, y)?;
                if o == "NE" { not(&r) } else { r }
            }
            ("LT" | "LE" | "GT" | "GE", [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                self.compare(o, &x, &y)
            }
            ("SET_IN" | "SET_NOT_IN", [x, s]) => {
                let x = self.eval(x, env)?;
                let r = self.member_of(x, s, env)?;
                if o == "SET_NOT_IN" { not(&r) } else { r }
            }
            ("SET_SUBSET_EQ", [x, y]) => {
                let x = self.eval(x, env)?;
                let mut c = vec![];
                for (e, g) in self.elems(x)? {
                    let m = self.member_of(e, y, env)?;
                    c.push(or([not(&g), m]));
                }
                and(c)
            }
            ("FiniteSets!IsFiniteSet", [x]) => {
                let x = self.eval(x, env)?;
                self.elems(x)?;
                t(true)
            }
            ("Apalache!Distinct", _) => {
                let ids = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                let mut c = vec![];
                for (i, x) in ids.iter().enumerate() {
                    for y in &ids[..i] {
                        c.push(not(&self.equal(*x, *y)?));
                    }
                }
                and(c)
            }
            ("FUN_APP" | "PRIME" | "CHOOSE3" | "Apalache!Guess", _) => {
                let c = self.eval(e, env)?;
                return self.truth(c, neg);
            }
            _ => return unsupported(format!("the operator {o} with {} arguments", a.len())),
        };
        Ok(if neg { not(&atom) } else { atom })
    }

    fn truth(&self, c: Id, neg: bool) -> Res<Bool> {
        match self.cell(c) {
            V::B(b) => Ok(if neg { not(b) } else { b.clone() }),
            _ => input(format!("{} is used as a Boolean", self.kind(c))),
        }
    }

    /// Gives names to the terms of a cell, so that terms do not get deeper with each step.
    pub fn freeze(&mut self, id: Id, memo: &mut HashMap<Id, Id>) -> Id {
        if let Some(r) = memo.get(&id) {
            return *r;
        }
        let v = match self.cell(id).clone() {
            V::B(b) => V::B(self.freeze_bool(b)),
            V::I(i) => V::I(self.freeze_int(i)),
            V::S(i) => V::S(self.freeze_int(i)),
            V::Tup(xs) => V::Tup(xs.into_iter().map(|x| self.freeze(x, memo)).collect()),
            V::Rec(xs) => V::Rec(xs.into_iter().map(|(n, x)| (n, self.freeze(x, memo))).collect()),
            V::Set(es) => {
                let es: Vec<_> = es.into_iter().map(|(e, g)| (self.freeze(e, memo), self.freeze_bool(g))).collect();
                let r = self.add_set(es);
                memo.insert(id, r);
                return r;
            }
            V::Pow(s) => V::Pow(self.freeze(s, memo)),
            v => v,
        };
        let r = self.add(v);
        memo.insert(id, r);
        r
    }
    fn freeze_bool(&mut self, b: Bool) -> Bool {
        if b.num_children() == 0 {
            return b;
        }
        let c = Bool::fresh_const("b");
        self.side.push(c.iff(&b));
        c
    }
    fn freeze_int(&mut self, i: Int) -> Int {
        if i.num_children() == 0 {
            return i;
        }
        let c = Int::fresh_const("i");
        self.side.push(c.eq(&i));
        c
    }
}

fn literal_name(e: &E) -> Res<&str> {
    match &e.k {
        K::Str(s) => Ok(s),
        _ => unsupported("a record field that is not a constant"),
    }
}

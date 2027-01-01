//! Translates expressions into SMT, after the encoding of Apalache (Konnov, Kukovec, Tran, OOPSLA 2019).
//!
//! A value is a cell of the arena. A Boolean, an integer or a string is an SMT term. A tuple or a record points to
//! the cells of its parts. A set points to the cells that *can* be its elements, each with a guard: an SMT formula
//! that says when the cell is in the set. So a set with n possible elements needs n guards, and no theory of sets.
//!
//! Unlike the Scala code, this translation has no constants and constraints for intermediate results: a guard is a
//! term, and Z3 shares equal terms. The only new constants are those for choices, so that a translation cannot
//! constrain the solver by accident.

use crate::checker::Value;
use crate::ir::*;
use crate::prep::{has_assert, mentions, ANY, ASSERT, FOLD_RIGHT, GEN, QUOTIENT, RANGE, REMAINDER, REPLACE, SLICE, TAIL};
use crate::trans::ONE_ARM;
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use z3::ast::{Ast, AstKind, Bool, Int};
use z3::DeclKind;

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
    /// A function: possible arguments with their results. The guard says when the argument is in the domain.
    /// In each model, the arguments in the domain are different from each other (see `Engine::function`).
    Fun(Vec<(Id, Id, Bool)>),
    /// The possible elements by position, and the length, which is never more than their number.
    Seq(Vec<Id>, Int),
    /// A value of a sum type: its tag (a string), and the value for each tag that is possible.
    Variant(Int, Vec<(Rc<str>, Id)>),
    /// `SUBSET S`, not expanded.
    Pow(Id),
    /// `[S -> T]`, not expanded.
    FunSet(Id, Id),
    IntSet,
    NatSet,
    StrSet,
}

/// The values of the variables or the constants, by name.
pub type State = HashMap<Rc<str>, Id>;

enum Slot {
    /// With the condition under which it is vague
    Cell(Id, Bool),
    /// A LET definition, which is translated when it is first used.
    /// With the result goes the condition under which it is vague (see `Engine::vague`). The others are for `Engine::fails` and
    /// `is_steady`.
    Lazy(E, Env, OnceCell<(Id, Bool)>, OnceCell<Bool>, OnceCell<bool>),
}
pub struct Bind {
    name: Rc<str>,
    slot: Slot,
    next: Env,
}
pub type Env = Option<Rc<Bind>>;

pub fn bind(env: &Env, name: &Rc<str>, id: Id) -> Env {
    bind_vague(env, name, id, t(false))
}
/// Like `bind`, for a value that is vague under a condition.
pub fn bind_vague(env: &Env, name: &Rc<str>, id: Id, vague: Bool) -> Env {
    Some(Rc::new(Bind { name: name.clone(), slot: Slot::Cell(id, vague), next: env.clone() }))
}
pub fn bind_defs(env: &Env, defs: &[Rc<Def>]) -> Env {
    let mut env = env.clone();
    for d in defs {
        let slot = Slot::Lazy(d.body.clone(), env.clone(), OnceCell::new(), OnceCell::new(), OnceCell::new());
        env = Some(Rc::new(Bind { name: d.name.clone(), slot, next: env }));
    }
    env
}

/// The place of a LET definition.
fn slot<'a>(env: &'a Env, name: &str) -> Option<&'a Slot> {
    let mut e = env;
    while let Some(b) = e {
        if &*b.name == name {
            return Some(&b.slot);
        }
        e = &b.next;
    }
    None
}

/// The expression of a LET definition, and what it can see.
fn definition(env: &Env, name: &str) -> Option<(E, Env)> {
    match slot(env, name)? {
        Slot::Lazy(x, env, ..) => Some((x.clone(), env.clone())),
        Slot::Cell(..) => None,
    }
}

/// The integer that an expression is by itself
fn number(e: &E, env: &Env) -> Option<i128> {
    match &e.k {
        K::Int(i) => i.parse().ok(),
        K::Name(n) => definition(env, n).and_then(|(e, env)| number(&e, &env)),
        K::Op(o, a) if &**o == "UNARY_MINUS" => number(&a[0], env)?.checked_neg(),
        _ => None,
    }
}

/// Are these two parts of variables that Apalache never takes for the same expression, such as `x` and `y`, or `m["a"]` and `m["b"]`?
fn are_apart(x: &E, y: &E, env: &Env, consts: &State) -> bool {
    match (variable(x, env, consts), variable(y, env, consts)) {
        (Some(v), Some(w)) if v != w => true,
        (Some(_), Some(_)) => match (x.as_op(), y.as_op()) {
            (Some(("FUN_APP", [f, i])), Some(("FUN_APP", [g, j]))) => {
                matches!((&i.k, &j.k), (K::Str(i), K::Str(j)) if i != j) || are_apart(f, g, env, consts)
            }
            _ => false,
        },
        _ => false,
    }
}

/// The variable of which the expression is a part, as `x` for `x`, `x.a`, and `x[i]`
fn variable(e: &E, env: &Env, consts: &State) -> Option<Rc<str>> {
    match &e.k {
        K::Name(n) => match slot(env, n) {
            Some(Slot::Lazy(e, env, ..)) => variable(e, env, consts),
            // Apalache can put an expression in the place of the element of a quantifier.
            Some(Slot::Cell(..)) => None,
            None => (!consts.contains_key(n)).then(|| n.clone()),
        },
        K::Op(o, a) if matches!(&**o, "FUN_APP" | "PRIME") => variable(&a[0], env, consts),
        _ => None,
    }
}

/// Does this stay an expression with a variable, however Apalache simplifies it before its search? It makes -7 of `x * 0 - 7`
/// and of `x - x - 7`, and more with quantifiers and sets. So this only knows simple cases, where nothing can go away.
fn is_steady(e: &E, env: &Env, consts: &State) -> bool {
    let steady = |x: &E| is_steady(x, env, consts);
    if let K::Name(n) = &e.k {
        if let Some(Slot::Lazy(e, env, .., known)) = slot(env, n) {
            return *known.get_or_init(|| is_steady(e, env, consts));
        }
    }
    if variable(e, env, consts).is_some() {
        return true;
    }
    match &e.k {
        K::Let(ds, b) => is_steady(b, &bind_defs(env, ds), consts),
        K::Op(o, a) => match (&**o, &a[..]) {
            ("UNARY_MINUS", [x]) => steady(x),
            ("PLUS", [x, y]) => steady(x) || steady(y),
            ("MINUS", [x, y]) => {
                are_apart(x, y, env, consts) || (number(y, env).is_some() && steady(x)) || (number(x, env).is_some() && steady(y))
            }
            ("MULT", [x, y]) => match (number(x, env), number(y, env)) {
                (Some(i), _) => i != 0 && steady(y),
                (_, Some(i)) => i != 0 && steady(x),
                _ => steady(x) && steady(y),
            },
            (QUOTIENT, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i != 0),
            // x % 1 is 0.
            (REMAINDER, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i.abs() > 1),
            ("IF_THEN_ELSE", [_, x, y]) => steady(x) && steady(y),
            ("FiniteSets!Cardinality" | "Sequences!Len", [x]) => variable(x, env, consts).is_some(),
            _ => false,
        },
        _ => false,
    }
}

/// How `/` and `%` of Quint round if a number is negative. Its checkers do not agree on it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Rounding {
    /// So that the rest is not negative.
    #[default]
    Apalache,
    /// As in `quint run`
    ToZero,
    /// As in TLC, where `%` with a negative divisor is an error
    Down,
}

/// How many elements of `Engine::pool` there are for each type. More of them find more violations, but take more time.
const POOL: usize = 2;
/// For `Gen`, in the whole search
const MAX_GENERATED: usize = 100_000;
const MAX_POWERSET: usize = 12;
const MAX_FUNCTIONS: usize = 5_000;
const MAX_PRODUCT: usize = 200_000;
/// What an element of a quantifier costs, if the work has a limit. The solver gets a formula for each.
pub const CHOICE: usize = 20;

/// Why an integer constant of the solver has its value.
#[derive(Clone)]
enum Known {
    /// It is a name for this term.
    Equal(Int),
    /// It comes from `a..b`.
    Between(Int, Int),
    Natural,
    /// TLA+ does not specify it.
    Any,
}

/// The least and the greatest value of an integer, where there is one.
type Bounds = (Option<i128>, Option<i128>);
/// `None` if the integer can only be a value that TLA+ does not specify.
type Limits = Option<Bounds>;

#[derive(Default)]
pub struct Engine {
    cells: Vec<V>,
    /// Is the cell a literal, or a tuple of literals? Then it differs from all other cells of this kind.
    plain: Vec<bool>,
    ids: HashMap<V, Id>,
    eqs: HashMap<(Id, Id), Bool>,
    /// Results of `f[x]` and `SetAsFun(S)`, which can have choices, but have to be the same each time.
    /// The type is in the key if the cells do not say all about it: `<<>>` and `Variant("A", 1)` can have several types.
    apps: HashMap<(Id, Id, Option<Ty>), (Id, Bool, Vec<Bool>)>,
    /// For each type, elements about which nothing is known. All sets and functions that TLA+ does not specify share them.
    /// With new ones for each, the sets would double with each step of `f' = [f EXCEPT ![i] = f[i] \union {x}]`.
    pool: HashMap<Ty, Vec<Id>>,
    /// With the condition under which TLA+ leaves the choice open
    as_fun: HashMap<Id, (Id, Bool)>,
    /// Definitions that are the same in all states, by their address. The expression is kept, so the address stays its own.
    constants: HashMap<*const Ex, (E, Id, Bool, Vec<Bool>)>,
    pub strings: Vec<String>,
    /// The variant types of the spec, for values whose own type is not known.
    pub variants: Vec<Ty>,
    string_ids: HashMap<String, usize>,
    /// What is known about the constants for integers, from the place where they were made.
    known: HashMap<Int, Known>,
    limits: HashMap<Int, Limits>,
    /// Does the value depend on one that TLA+ does not specify?
    unlimited: HashMap<Int, bool>,
    /// Constraints on the constants for choices. They always have a solution, whatever else holds.
    pub side: Vec<Bool>,
    /// Conditions under which the translation has only some of the values that are possible: if TLA+ does not specify a set,
    /// a function or a sequence, it can have any number of elements, but here only a few. A violation is still a
    /// violation then (except for `cut`), but its absence says nothing. If none of them holds, nothing is missing. See `watch`.
    vague: Vec<Bool>,
    /// Makes each value vague that TLA+ does not specify, also a number. What holds and is not vague then holds for all meanings
    /// of the spec, while otherwise a violation is one for some meaning.
    pub strict: bool,
    /// The definitions with an `assert`, see `Prep::asserted`
    pub asserted: HashSet<Rc<str>>,
    /// See `Prep::eager`
    pub eager: HashSet<Rc<str>>,
    pub rounding: Rounding,
    /// A division that Apalache may compute before its search made a value vague.
    pub folds: bool,
    /// The other ways to round that can change a value in this spec
    pub other_rounding: HashSet<Rounding>,
    /// Takes an `assert` for the condition in it.
    pub trust: bool,
    /// Whether there was such a value that can matter.
    pub guessed: bool,
    /// When a range or a sequence does not have elements that it must have, since nothing limits its length. This is not one of
    /// the values that are possible, so a violation does not count then. It does not say whether that matters, as `vague` does.
    /// The checker takes those out that cannot matter any more.
    pub cut: Vec<Bool>,
    /// How much work is left, if there is a limit. See `spend`.
    pub budget: Option<usize>,
    /// How many values `generate` has made
    generated: usize,
    pub consts: State,
    pub cur: State,
    pub next: State,
    /// When the values in `next` are vague. A condition that reads one of them is vague as well then: if it is false for the
    /// values that are there, it can be true for others.
    pub vague_next: HashMap<Rc<str>, Bool>,
}

// ------------------------------------------------ terms, simplified as they are built

fn t_any() -> Bool {
    Bool::fresh_const("any")
}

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

/// When is a conjunction (or a disjunction) vague? The parts come with their own conditions for that.
/// A part that is certainly false (or true) decides the result, whatever the vague ones are.
pub fn vague_junction(conj: bool, parts: &[(Bool, Bool)]) -> Bool {
    if parts.iter().all(|p| p.1.as_bool() == Some(false)) {
        return t(false);
    }
    let open = parts.iter().map(|(b, v)| or([if conj { b.clone() } else { not(b) }, v.clone()]));
    and([or(parts.iter().map(|p| p.1.clone()))].into_iter().chain(open))
}

/// Rules out the evaluation of a big product before it starts.
fn small(n: usize) -> Res<()> {
    if n > MAX_PRODUCT {
        return unsupported(format!("a set with more than {MAX_PRODUCT} possible elements"));
    }
    Ok(())
}

impl Engine {
    /// Says that the translation misses possible values if `c` holds.
    pub fn note(&mut self, c: Bool) {
        self.guessed |= c.as_bool() != Some(false);
        if c.as_bool() != Some(false) && self.vague.last() != Some(&c) {
            self.vague.push(c);
        }
    }

    /// The result of `f`, and when it is vague. The caller has to `note` this for the cases where it uses the result.
    pub fn watch<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<(T, Bool)> {
        let before = self.start_watch();
        let r = f(self);
        let vague = self.end_watch(before);
        Ok((r?, vague))
    }
    /// `watch` with `strict`, so that it also notes numbers that TLA+ does not specify. It computes everything again, because what
    /// is known from before does not say this.
    pub fn watch_strictly<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<(T, Bool)> {
        let known = (std::mem::take(&mut self.constants), std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));
        let (strict, guessed) = (std::mem::replace(&mut self.strict, true), self.guessed);
        let r = self.watch(f);
        (self.strict, self.guessed) = (strict, guessed);
        (self.constants, self.apps, self.as_fun) = known;
        r
    }

    /// For a change of `trust`, since what was vague about a constant depends on it.
    pub fn forget_constants(&mut self) {
        self.constants.clear();
    }
    pub fn start_watch(&mut self) -> Vec<Bool> {
        std::mem::take(&mut self.vague)
    }
    pub fn end_watch(&mut self, before: Vec<Bool>) -> Bool {
        or(std::mem::replace(&mut self.vague, before))
    }

    /// Runs `f`, whose result is only used if `c` holds.
    fn under<T>(&mut self, c: &Bool, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let (r, v) = self.watch(f)?;
        self.note(and([c.clone(), v]));
        Ok(r)
    }

    pub fn cell(&self, id: Id) -> &V {
        &self.cells[id as usize]
    }

    pub fn add(&mut self, v: V) -> Id {
        if let Some(id) = self.ids.get(&v) {
            return *id;
        }
        let id = self.cells.len() as Id;
        let plain = match &v {
            V::B(b) => b.as_bool().is_some(),
            V::I(i) | V::S(i) => i.kind() == AstKind::Numeral,
            V::Tup(xs) => xs.iter().all(|x| self.plain[*x as usize]),
            _ => false,
        };
        self.plain.push(plain);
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
            V::Fun(_) => "a function",
            V::Seq(..) => "a sequence",
            V::Variant(..) => "a variant",
            V::Pow(_) => "a powerset",
            V::FunSet(..) => "a set of functions",
            V::IntSet | V::NatSet | V::StrSet => "an infinite set",
        }
    }

    // -------------------------------------------- equality and membership

    /// Does the cell have this value?
    pub fn is(&self, id: Id, v: &Value) -> Res<Bool> {
        let all = |xs: &[Id], vs: &[Value]| xs.iter().zip(vs).map(|(x, v)| self.is(*x, v)).collect::<Res<Vec<_>>>();
        let number = |n: &str| n.parse::<Int>().or_else(|_| unsupported("a view with a number that Z3 does not give"));
        let text = |s: &str| match self.strings.iter().position(|x| x == s) {
            Some(i) => Ok(Int::from_i64(i as i64)),
            None => number(s.strip_prefix("unknown_").unwrap_or("-1")),
        };
        // For each element on one side, there is one on the other.
        let same = |es: Vec<(Bool, Vec<Bool>)>, n: usize| {
            let known = es.iter().map(|(g, is)| or([not(g), or(is.iter().cloned())])).collect::<Vec<_>>();
            let there = (0..n).map(|i| or(es.iter().map(|(g, is)| and([g.clone(), is[i].clone()])))).collect::<Vec<_>>();
            and(known.into_iter().chain(there))
        };
        Ok(match (self.cell(id), v) {
            (V::B(b), Value::Bool(v)) => if *v { b.clone() } else { not(b) },
            (V::I(i), Value::Int(v)) => i.eq(number(v)?),
            (V::S(i), Value::Str(v)) => i.eq(text(v)?),
            (V::Tup(xs), Value::Tup(vs)) => and(all(xs, vs)?),
            (V::Rec(xs), Value::Rec(vs)) => and(xs.iter().zip(vs).map(|(x, v)| self.is(x.1, &v.1)).collect::<Res<Vec<_>>>()?),
            (V::Set(es), Value::Set(vs)) => {
                let one = |(e, g): &(Id, Bool)| Ok((g.clone(), vs.iter().map(|v| self.is(*e, v)).collect::<Res<Vec<_>>>()?));
                same(es.iter().map(one).collect::<Res<_>>()?, vs.len())
            }
            (V::Fun(ps), Value::Fun(vs)) => {
                let pair = |k: Id, x: Id, v: &(Value, Value)| Ok(and([self.is(k, &v.0)?, self.is(x, &v.1)?]));
                let one = |(k, x, g): &(Id, Id, Bool)| Ok((g.clone(), vs.iter().map(|v| pair(*k, *x, v)).collect::<Res<Vec<_>>>()?));
                same(ps.iter().map(one).collect::<Res<_>>()?, vs.len())
            }
            (V::Seq(xs, n), Value::Seq(vs)) if vs.len() <= xs.len() => {
                and([n.eq(Int::from_u64(vs.len() as u64))].into_iter().chain(all(xs, vs)?))
            }
            (V::Seq(..), Value::Seq(_)) => Bool::from_bool(false),
            (V::Variant(i, xs), Value::Variant(tag, v)) => match xs.iter().find(|x| *x.0 == **tag) {
                Some(x) => and([i.eq(text(tag)?), self.is(x.1, v)?]),
                None => Bool::from_bool(false),
            },
            _ => return unsupported("a view with an infinite set, or with a set such as SUBSET S or [S -> T]"),
        })
    }

    pub fn equal(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        if self.plain[a as usize] && self.plain[b as usize] {
            return Ok(t(false));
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
            (V::Fun(x), V::Fun(y)) => {
                let mut c = vec![];
                let mut back = vec![vec![]; y.len()];
                for (k, v, g) in &x {
                    let mut d = vec![not(g)];
                    for (j, (l, w, h)) in y.iter().enumerate() {
                        let q = self.equal(*k, *l)?;
                        if q.as_bool() == Some(false) {
                            continue;
                        }
                        let r = self.equal(*v, *w)?;
                        d.push(and([h.clone(), q.clone(), r]));
                        back[j].push(and([g.clone(), q]));
                    }
                    c.push(or(d));
                }
                for ((_, _, h), b) in y.iter().zip(back) {
                    c.push(or([not(h)].into_iter().chain(b)));
                }
                and(c)
            }
            (V::Seq(x, m), V::Seq(y, n)) => {
                let mut c = vec![eq_int(&m, &n)];
                if c[0].as_bool() != Some(false) {
                    for (i, (x, y)) in x.iter().zip(&y).enumerate() {
                        let q = self.equal(*x, *y)?;
                        c.push(or([not(&self.below(i, &m)), q]));
                    }
                }
                and(c)
            }
            (V::Variant(m, x), V::Variant(n, y)) => {
                let mut c = vec![eq_int(&m, &n)];
                for (tag, x) in &x {
                    if let Some((_, y)) = y.iter().find(|y| y.0 == *tag) {
                        let is = self.has_tag(&m, tag);
                        if is.as_bool() != Some(false) {
                            let q = self.equal(*x, *y)?;
                            c.push(or([not(&is), q]));
                        }
                    }
                }
                and(c)
            }
            (V::Pow(x), V::Pow(y)) => self.equal(x, y)?,
            (V::Pow(_) | V::FunSet(..), V::Set(_) | V::Pow(_) | V::FunSet(..)) | (V::Set(_), V::Pow(_) | V::FunSet(..)) => {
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
            V::FunSet(d, r) => {
                let V::Fun(ps) = self.cell(x).clone() else { return input("a set of functions has only functions") };
                let own = self.add_set(ps.iter().map(|p| (p.0, p.2.clone())));
                let mut c = vec![self.equal(own, d)?];
                for (_, v, g) in ps {
                    let m = self.member(v, r)?;
                    c.push(or([not(&g), m]));
                }
                and(c)
            }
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
        if let K::Let(ds, b) = &set.k {
            return self.member_of(x, b, &bind_defs(env, ds));
        }
        match set.as_op() {
            Some(("constant", [s])) if is_lazy(s) => return self.member_of(x, s, env),
            Some(("FUN_SET", [d, r])) => {
                if let V::Fun(ps) = self.cell(x).clone() {
                    let d = self.eval(d, env)?;
                    let own = self.add_set(ps.iter().map(|p| (p.0, p.2.clone())));
                    let mut c = vec![self.equal(own, d)?];
                    for (_, v, g) in ps {
                        let m = self.member_of(v, r, env)?;
                        c.push(or([not(&g), m]));
                    }
                    return Ok(and(c));
                }
            }
            Some(("Sequences!Seq", [s])) => {
                if let V::Seq(xs, n) = self.cell(x).clone() {
                    let mut c = vec![];
                    for (i, x) in xs.into_iter().enumerate() {
                        let m = self.member_of(x, s, env)?;
                        c.push(or([not(&self.below(i, &n)), m]));
                    }
                    return Ok(and(c));
                }
            }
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
            Some((o @ ("SET_MINUS" | "SET_INTERSECT"), [a, b])) => {
                let m = self.member_of(x, a, env)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let n = self.under(&m, |e| e.member_of(x, b, env))?;
                return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let m = self.member_of(x, s, env)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let p = self.under(&m, |e| e.holds(p, &bind(env, v.as_name().unwrap(), x), false, false))?;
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
            V::FunSet(d, r) => {
                let (d, r) = (self.elems(d)?, self.elems(r)?);
                let mut rows: Vec<(Vec<(Id, Id, Bool)>, Bool)> = vec![(vec![], t(true))];
                for (k, g) in &d {
                    if rows.len().saturating_mul(r.len()) > MAX_FUNCTIONS {
                        return unsupported(format!("the enumeration of [S -> T] with more than {MAX_FUNCTIONS} functions"));
                    }
                    let mut out = vec![];
                    for (row, c) in &rows {
                        // The argument is not in the domain.
                        if g.as_bool() != Some(true) && r.is_empty() {
                            out.push((row.clone(), and([c.clone(), not(g)])));
                        }
                        for (v, h) in &r {
                            let row = row.iter().cloned().chain([(*k, *v, g.clone())]).collect();
                            out.push((row, and([c.clone(), or([not(g), h.clone()])])));
                        }
                    }
                    rows = out;
                }
                let mut es = vec![];
                for (row, c) in rows {
                    es.push((self.function(row)?, c));
                }
                Ok(self.add_set(es))
            }
            V::IntSet | V::NatSet | V::StrSet => unsupported("going through the elements of an infinite set"),
            _ => input(format!("{} is used as a set", self.kind(set))),
        }
    }

    pub fn elems(&mut self, set: Id) -> Res<Vec<(Id, Bool)>> {
        let s = self.expand(set)?;
        let V::Set(es) = self.cell(s).clone() else { unreachable!() };
        self.spend(es.len())?;
        Ok(es)
    }

    /// An element of a set costs 1, and one that a quantifier goes through costs `CHOICE` more.
    fn spend(&mut self, work: usize) -> Res<()> {
        if let Some(n) = &mut self.budget {
            *n = match n.checked_sub(work) {
                Some(n) => n,
                None => return unsupported("too many choices in one step"),
            };
        }
        Ok(())
    }

    // -------------------------------------------- functions, sequences and variants

    /// Is `i` a position in a sequence of `n` elements? Positions start at 0 here.
    fn below(&self, i: usize, n: &Int) -> Bool {
        self.compare("LT", &Int::from_u64(i as u64), n)
    }
    fn tag(&mut self, s: &str) -> Int {
        let id = self.string(s);
        let V::S(i) = self.cell(id) else { unreachable!() };
        i.clone()
    }
    fn has_tag(&mut self, tag: &Int, s: &str) -> Bool {
        eq_int(tag, &self.tag(s))
    }

    /// Changes the guards so that of equal cells, only the first one that is there counts.
    fn once(&mut self, cells: Vec<(Id, Bool)>) -> Res<Vec<(Id, Bool)>> {
        let ids: HashSet<Id> = cells.iter().map(|c| c.0).collect();
        if ids.len() == cells.len() && ids.iter().all(|i| self.plain[*i as usize]) {
            return Ok(cells);
        }
        let mut r: Vec<(Id, Bool)> = vec![];
        for (x, g) in cells {
            let mut c = vec![g];
            for (y, h) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&and([h.clone(), q])));
            }
            r.push((x, and(c)));
        }
        Ok(r)
    }

    /// A function from its possible pairs. If an argument comes twice, the first pair counts.
    fn function(&mut self, pairs: Vec<(Id, Id, Bool)>) -> Res<Id> {
        let vs: Vec<Id> = pairs.iter().map(|p| p.1).collect();
        let ks = self.once(pairs.into_iter().map(|(k, _, g)| (k, g)).collect())?;
        let r = ks.into_iter().zip(vs).map(|((k, g), v)| (k, v, g)).filter(|p| p.2.as_bool() != Some(false)).collect();
        Ok(self.add(V::Fun(r)))
    }

    /// `SetAsFun(S)` for a set of pairs. If several pairs have the same argument, the solver chooses one.
    fn set_as_fun(&mut self, set: Id) -> Res<Id> {
        if let Some((r, open)) = self.as_fun.get(&set).cloned() {
            self.guess(open);
            return Ok(r);
        }
        let mut pairs = vec![];
        for (p, g) in self.elems(set)? {
            match self.cell(p) {
                V::Tup(x) if x.len() == 2 => pairs.push((x[0], x[1], g)),
                _ => return input("SetAsFun needs a set of pairs"),
            }
        }
        let mut open = vec![];
        for (i, (k, v, g)) in pairs.iter().enumerate() {
            for (l, w, h) in &pairs[..i] {
                let same = self.equal(*k, *l)?;
                if same.as_bool() == Some(false) {
                    // The values may be such that they cannot be compared.
                    continue;
                }
                let other = not(&self.equal(*v, *w)?);
                if other.as_bool() != Some(false) {
                    open.push(and([g.clone(), h.clone(), same, other]));
                }
            }
        }
        let r = if !open.is_empty() {
            // The pair with the lowest rank wins. If ranks are equal, it is the first of them.
            let rank: Vec<Int> = pairs.iter().map(|_| Int::fresh_const("rank")).collect();
            let mut out = vec![];
            for (i, (k, v, g)) in pairs.iter().enumerate() {
                let mut c = vec![g.clone()];
                for (j, (l, _, h)) in pairs.iter().enumerate().filter(|x| x.0 != i) {
                    let q = self.equal(*k, *l)?;
                    let before = if j < i { rank[j].le(&rank[i]) } else { rank[j].lt(&rank[i]) };
                    c.push(not(&and([h.clone(), q, before])));
                }
                out.push((*k, *v, and(c)));
            }
            self.add(V::Fun(out))
        } else {
            self.function(pairs)?
        };
        let open = or(open);
        self.as_fun.insert(set, (r, open.clone()));
        self.guess(open);
        Ok(r)
    }

    /// `f[x]` for a function or a sequence. Outside of the domain, nothing is known about the result.
    fn apply(&mut self, f: Id, x: Id, ty: &Ty) -> Res<Id> {
        let result = match self.cell(f) {
            V::Fun(ps) => ps.first().map(|p| p.1),
            V::Seq(xs, _) => xs.first().copied(),
            _ => None,
        };
        let plain = result.is_some_and(|r| self.is_plain_type(r));
        let key = (f, x, (!plain).then(|| ty.clone()));
        if let Some((r, v, cut)) = self.apps.get(&key).cloned() {
            self.cut.extend(cut);
            self.note(v);
            return Ok(r);
        }
        let (mut gs, mut cs) = (vec![], vec![]);
        match (self.cell(f).clone(), self.cell(x).clone()) {
            (V::Fun(ps), _) => {
                for (k, v, g) in ps {
                    let q = self.equal(x, k)?;
                    if q.as_bool() != Some(false) {
                        gs.push(and([g, q]));
                        cs.push(v);
                    }
                }
            }
            (V::Seq(xs, n), V::I(i)) => {
                for (j, x) in xs.into_iter().enumerate() {
                    gs.push(and([eq_int(&i, &Int::from_u64(j as u64 + 1)), self.below(j, &n)]));
                    cs.push(x);
                }
            }
            _ => return input(format!("{} is applied to {}", self.kind(f), self.kind(x))),
        }
        let (none, mut cut) = (not(&or(gs.iter().cloned())), vec![]);
        let (r, mut v) = self.watch(|e| e.choose_known(gs, cs, ty))?;
        if !plain && !ty.is_known() {
            // The same f[x] can be there with its whole type, and then it has another value.
            cut.push(none.clone());
            v = or([v, none]);
        }
        self.cut.extend(cut.iter().cloned());
        self.apps.insert(key, (r, v.clone(), cut));
        self.note(v);
        Ok(r)
    }

    /// The cell whose guard holds, where at most one does. If none does, the result can be anything.
    fn choose_known(&mut self, gs: Vec<Bool>, cs: Vec<Id>, ty: &Ty) -> Res<Id> {
        let (mut gs, mut cs): (Vec<_>, Vec<_>) =
            gs.into_iter().zip(cs).filter(|(g, _)| g.as_bool() != Some(false)).unzip();
        if let Some(i) = gs.iter().position(|g| g.as_bool() == Some(true)) {
            return Ok(cs[i]);
        }
        if cs.is_empty() {
            return self.unspecified(None, ty, t(true));
        }
        let none = not(&or(gs.iter().cloned()));
        cs.push(self.unspecified(self.largest(&cs), ty, none.clone())?);
        gs.push(none);
        self.merge(&gs, &cs)
    }

    /// The sequence of these states, each as a record with these fields.
    pub fn history(&mut self, states: &[&State], fields: &[Rc<str>]) -> Id {
        let record = |s: &&State| V::Rec(fields.iter().map(|f| (f.clone(), s[f])).collect());
        let records: Vec<V> = states.iter().map(record).collect();
        let xs: Vec<Id> = records.into_iter().map(|r| self.add(r)).collect();
        let n = Int::from_u64(xs.len() as u64);
        self.add(V::Seq(xs, n))
    }

    fn sequence(&mut self, s: Id) -> Res<(Vec<Id>, Int)> {
        match self.cell(s) {
            V::Seq(xs, n) => Ok((xs.clone(), n.clone())),
            _ => input(format!("{} is used as a sequence", self.kind(s))),
        }
    }
    /// A sequence of the first `n` of the elements.
    fn add_seq(&mut self, mut xs: Vec<Id>, n: Int) -> Id {
        if let Some(n) = literal(&n) {
            xs.truncate(n as usize);
        }
        self.add(V::Seq(xs, n))
    }
    fn either(&mut self, c: &Bool, a: Id, b: Id) -> Res<Id> {
        match c.as_bool() {
            Some(x) => Ok(if x { a } else { b }),
            None => self.merge(&[c.clone(), not(c)], &[a, b]),
        }
    }

    fn append(&mut self, s: Id, x: Id) -> Res<Id> {
        let (mut xs, n) = self.sequence(s)?;
        for (i, y) in xs.iter_mut().enumerate() {
            let end = eq_int(&n, &Int::from_u64(i as u64));
            *y = self.either(&end, x, *y)?;
        }
        xs.push(x);
        let n = self.arith("PLUS", &n, &Int::from_i64(1))?;
        Ok(self.add_seq(xs, n))
    }

    fn concat(&mut self, a: Id, b: Id) -> Res<Id> {
        let ((xs, m), (ys, n)) = (self.sequence(a)?, self.sequence(b)?);
        let mut out = vec![];
        for p in 0..xs.len() + ys.len() {
            let (mut gs, mut cs) = (vec![], vec![]);
            if let Some(x) = xs.get(p) {
                gs.push(self.below(p, &m));
                cs.push(*x);
            }
            for (j, y) in ys.iter().enumerate().take(p + 1).filter(|(j, _)| p - j <= xs.len()) {
                gs.push(eq_int(&m, &Int::from_u64((p - j) as u64)));
                cs.push(*y);
            }
            out.push(self.pick_known(gs, cs)?);
        }
        let n = self.arith("PLUS", &m, &n)?;
        Ok(self.add_seq(out, n))
    }

    /// `merge` for a place that is not used if no guard holds.
    fn pick_known(&mut self, gs: Vec<Bool>, cs: Vec<Id>) -> Res<Id> {
        let last = cs[cs.len() - 1];
        let (gs, cs): (Vec<_>, Vec<_>) = gs.into_iter().zip(cs).filter(|(g, _)| g.as_bool() != Some(false)).unzip();
        if let Some(i) = gs.iter().position(|g| g.as_bool() == Some(true)) {
            return Ok(cs[i]);
        }
        if cs.is_empty() { Ok(last) } else { self.merge(&gs, &cs) }
    }

    /// The elements from position `from + 1` to position `to`, as far as the sequence has them.
    fn slice(&mut self, s: Id, from: &Int, to: &Int) -> Res<Id> {
        let (xs, n) = self.sequence(s)?;
        let zero = Int::from_i64(0);
        let from = ite_int(&self.compare("LT", from, &zero), &zero, from);
        let to = ite_int(&self.compare("LT", &n, to), &n, to);
        let len = self.arith("MINUS", &to, &from)?;
        let len = ite_int(&self.compare("LT", &len, &zero), &zero, &len);
        let mut out = vec![];
        for p in 0..xs.len() {
            let gs = (p..xs.len()).map(|q| eq_int(&from, &Int::from_u64((q - p) as u64))).collect();
            out.push(self.pick_known(gs, xs[p..].to_vec())?);
        }
        Ok(self.add_seq(out, len))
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
            V::Seq(..) => {
                let mut seqs = vec![];
                for c in &cs {
                    seqs.push(self.sequence(*c)?);
                }
                let mut out = vec![];
                for i in 0..seqs.iter().map(|s| s.0.len()).max().unwrap() {
                    let has: Vec<_> = gs.iter().zip(&seqs).filter(|(_, s)| i < s.0.len()).collect();
                    let g2: Vec<Bool> = has.iter().map(|x| x.0.clone()).collect();
                    let c2: Vec<Id> = has.iter().map(|x| x.1 .0[i]).collect();
                    out.push(self.merge(&g2, &c2)?);
                }
                let mut n = seqs.last().unwrap().1.clone();
                for (g, s) in gs.iter().zip(&seqs).rev().skip(1) {
                    n = ite_int(g, &s.1, &n);
                }
                Ok(self.add_seq(out, n))
            }
            V::Variant(..) => {
                let mut tag: Option<Int> = None;
                let mut opts: Vec<(Rc<str>, Vec<Bool>, Vec<Id>)> = vec![];
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let V::Variant(i, xs) = v else { return mixed(self) };
                    tag = Some(tag.map_or(i.clone(), |r| ite_int(g, i, &r)));
                    for (n, x) in xs {
                        let at = opts.iter().position(|o| o.0 == *n).unwrap_or_else(|| {
                            opts.push((n.clone(), vec![], vec![]));
                            opts.len() - 1
                        });
                        opts[at].1.push(g.clone());
                        opts[at].2.push(*x);
                    }
                }
                opts.sort_by(|a, b| a.0.cmp(&b.0));
                let mut out = vec![];
                for (n, g2, c2) in opts {
                    out.push((n, self.merge(&g2, &c2)?));
                }
                Ok(self.add(V::Variant(tag.unwrap(), out)))
            }
            V::Fun(_) => {
                let mut funs = vec![];
                for v in &vs {
                    let V::Fun(ps) = v else { return mixed(self) };
                    funs.push(ps.clone());
                }
                let mut count: HashMap<Id, usize> = HashMap::new();
                for p in funs.iter().flatten() {
                    *count.entry(p.0).or_default() += 1;
                }
                // As for sets below: arguments of several functions stay, the others share new cells.
                let mut slots: Vec<(Vec<Bool>, Vec<Id>, Vec<Id>, Vec<Bool>)> = vec![];
                let mut at: HashMap<Id, usize> = HashMap::new();
                let mut rest = vec![];
                for (g, ps) in gs.iter().zip(&funs) {
                    let mut own = vec![];
                    for (k, v, m) in ps {
                        if count[k] == 1 {
                            own.push((*k, *v, m.clone()));
                            continue;
                        }
                        let i = *at.entry(*k).or_insert_with(|| {
                            slots.push(Default::default());
                            slots.len() - 1
                        });
                        let s = &mut slots[i];
                        s.0.push(g.clone());
                        s.1.push(*k);
                        s.2.push(*v);
                        s.3.push(and([g.clone(), m.clone()]));
                    }
                    rest.push(own);
                }
                for i in 0..rest.iter().map(Vec::len).max().unwrap_or(0) {
                    let mut s: (Vec<Bool>, Vec<Id>, Vec<Id>, Vec<Bool>) = Default::default();
                    for (g, own) in gs.iter().zip(&rest) {
                        if let Some((k, v, m)) = own.get(i) {
                            s.0.push(g.clone());
                            s.1.push(*k);
                            s.2.push(*v);
                            s.3.push(and([g.clone(), m.clone()]));
                        }
                    }
                    slots.push(s);
                }
                let mut out = vec![];
                for (g2, ks, xs, ms) in slots {
                    let m = or(ms);
                    if m.as_bool() != Some(false) {
                        out.push((self.merge(&g2, &ks)?, self.merge(&g2, &xs)?, m));
                    }
                }
                Ok(self.add(V::Fun(out)))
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

    /// Of cells of one type, one with the most possible elements.
    fn largest(&self, cells: &[Id]) -> Option<Id> {
        cells.iter().copied().max_by_key(|c| match self.cell(*c) {
            V::Set(x) => x.len(),
            V::Fun(x) => x.len(),
            V::Seq(x, _) => x.len(),
            _ => 0,
        })
    }

    /// The result of an operator if `when` holds, and TLA+ does not specify it then.
    fn unspecified(&mut self, like: Option<Id>, ty: &Ty, when: Bool) -> Res<Id> {
        let r = match like {
            Some(like) => self.arbitrary(like, ty)?,
            None => self.anything(ty)?,
        };
        if self.has_elements(r) {
            self.note(when);
        } else {
            self.guess(when);
        }
        Ok(r)
    }

    /// A value is used that TLA+ does not specify if `when` holds, but that can be any of its type here.
    fn guess(&mut self, when: Bool) {
        if when.as_bool() != Some(false) {
            self.guessed = true;
            if self.strict {
                self.note(when);
            }
        }
    }

    /// TLA+ does not say which arm a CASE takes if several guards hold, nor its value if none does and there is no OTHER.
    fn arms(&mut self, guards: &[E], other: bool, env: &Env) -> Res<()> {
        self.guessed |= guards.len() > 1 || !other;
        if self.strict {
            let gs = guards.iter().map(|g| self.holds(g, env, false, false)).collect::<Res<Vec<_>>>()?;
            for (i, g) in gs.iter().enumerate() {
                self.guess(and([g.clone(), or(gs[..i].iter().cloned())]));
            }
            if !other {
                self.guess(not(&or(gs)));
            }
        }
        Ok(())
    }

    /// Do the cells say all about the type of the value?
    fn is_plain_type(&self, id: Id) -> bool {
        match self.cell(id) {
            V::B(_) | V::I(_) | V::S(_) => true,
            V::Tup(xs) => xs.iter().all(|x| self.is_plain_type(*x)),
            V::Rec(xs) => xs.iter().all(|x| self.is_plain_type(x.1)),
            _ => false,
        }
    }

    /// Is there a set, a function or a sequence in the value? Then a cell cannot stand for all values of the type.
    fn has_elements(&self, id: Id) -> bool {
        match self.cell(id) {
            V::B(_) | V::I(_) | V::S(_) => false,
            V::Tup(xs) => xs.iter().any(|x| self.has_elements(*x)),
            V::Rec(xs) => xs.iter().any(|x| self.has_elements(x.1)),
            V::Variant(_, xs) => xs.iter().any(|x| self.has_elements(x.1)),
            _ => true,
        }
    }

    /// A value of a type, about which nothing is known. But sets, functions and sequences have only a few elements.
    /// Use `unspecified` for the result of an operator.
    pub fn anything(&mut self, ty: &Ty) -> Res<Id> {
        let d = self.default(ty)?;
        self.arbitrary(d, ty)
    }

    /// A value about which nothing is known, but its shape: a set has some of the elements of `like` and of `pool`, and
    /// so on. So the caller has to `note` when it is used, as `unspecified` does.
    /// The type may be unknown. Then the tags of a variant come from the only type in the spec that has those of `like`.
    fn arbitrary(&mut self, like: Id, ty: &Ty) -> Res<Id> {
        let unknown = Ty::Other("unknown".into());
        let v = match (self.cell(like).clone(), ty) {
            (V::B(_), _) => V::B(Bool::fresh_const("any")),
            (V::I(_), _) => V::I(self.fresh_int("any", Known::Any)),
            (V::S(_), _) => V::S(Int::fresh_const("any")),
            (V::Tup(xs), _) => {
                let ts = if let Ty::Tup(ts) = ty { &ts[..] } else { &[] };
                let mut out = vec![];
                for (i, x) in xs.into_iter().enumerate() {
                    out.push(self.arbitrary(x, ts.get(i).unwrap_or(&unknown))?);
                }
                V::Tup(out)
            }
            (V::Rec(xs), _) => {
                let ts = if let Ty::Rec(ts) = ty { &ts[..] } else { &[] };
                let mut out = vec![];
                for (n, x) in xs {
                    let t = ts.iter().find(|t| *t.0 == *n).map_or(&unknown, |t| &t.1);
                    out.push((n, self.arbitrary(x, t)?));
                }
                V::Rec(out)
            }
            (V::Set(es), _) => {
                let t = if let Ty::Set(t) = ty { t } else { &unknown };
                let all: Vec<Id> = es.into_iter().map(|e| e.0).chain(self.pool(t)).collect();
                let all: Vec<_> = all.into_iter().map(|e| (e, t_any())).collect();
                return Ok(self.add_set(all));
            }
            (V::Fun(ps), _) => {
                let (s, t) = if let Ty::Fun(s, t) = ty { (&**s, &**t) } else { (&unknown, &unknown) };
                let mut out = vec![];
                for (k, v, g) in ps {
                    // Not in more places than before, so that the arguments stay different.
                    out.push((k, self.arbitrary(v, t)?, and([g, t_any()])));
                }
                for k in self.pool(s) {
                    let v = match out.first() {
                        _ if out.iter().any(|p| p.0 == k) => continue,
                        Some(p) => self.arbitrary(p.1, t)?,
                        None => match self.anything(t) {
                            Ok(v) => v,
                            Err(_) => break,
                        },
                    };
                    let mut c = vec![t_any()];
                    for (l, _, h) in &out {
                        c.push(not(&and([h.clone(), self.equal(k, *l)?])));
                    }
                    out.push((k, v, and(c)));
                }
                V::Fun(out)
            }
            (V::Seq(xs, _), _) => {
                let t = if let Ty::Seq(t) = ty { t } else { &unknown };
                let mut out = xs.into_iter().map(|x| self.arbitrary(x, t)).collect::<Res<Vec<_>>>()?;
                if out.is_empty() {
                    out.extend(self.anything(t).ok());
                }
                let all = Int::from_u64(out.len() as u64);
                let n = self.fresh_int("any", Known::Between(Int::from_i64(0), all.clone()));
                self.side.push(and([n.ge(Int::from_i64(0)), n.le(&all)]));
                V::Seq(out, n)
            }
            (V::Variant(_, xs), t) if !matches!(t, Ty::Variant(_)) => {
                let has = |t: &&Ty| match t {
                    Ty::Variant(ts) => xs.iter().all(|x| ts.iter().any(|t| *t.0 == *x.0)),
                    _ => false,
                };
                let mut found = self.variants.iter().filter(has);
                let (Some(t), None) = (found.next().cloned(), found.next()) else {
                    return unsupported("a variant about which nothing is known, not even its type");
                };
                return self.arbitrary(like, &t);
            }
            (V::Variant(_, xs), Ty::Variant(ts)) => {
                let n = Int::fresh_const("any");
                let mut out = vec![];
                let mut is = vec![];
                // `like` may have only some of the tags, but the value can have any.
                for (tag, t) in ts.iter() {
                    is.push(self.has_tag(&n, tag));
                    let x = match xs.iter().find(|x| *x.0 == **tag) {
                        Some(x) => self.arbitrary(x.1, t)?,
                        None => self.anything(t)?,
                    };
                    out.push((tag.as_str().into(), x));
                }
                self.side.push(or(is));
                V::Variant(n, out)
            }
            (V::IntSet | V::NatSet | V::StrSet | V::Pow(_) | V::FunSet(..), _) => return Ok(like),
            _ => return unsupported(format!("a value of type {ty:?} about which nothing is known")),
        };
        Ok(self.add(v))
    }

    /// Any value of a type, where each set, function and sequence has up to `n` elements. This is a choice of the spec, and
    /// not a value that TLA+ does not specify.
    fn generate(&mut self, ty: &Ty, n: usize) -> Res<Id> {
        self.generated += 1;
        if self.generated > MAX_GENERATED {
            return unsupported(format!("Gen for more than {MAX_GENERATED} values in all. A smaller bound helps"));
        }
        let v = match ty {
            Ty::Int => V::I(self.fresh_int("gen", Known::Any)),
            Ty::Bool => V::B(Bool::fresh_const("gen")),
            Ty::Str | Ty::Const(_) => V::S(Int::fresh_const("gen")),
            Ty::Tup(ts) => V::Tup(ts.iter().map(|t| self.generate(t, n)).collect::<Res<_>>()?),
            Ty::Rec(fs) => V::Rec(fs.iter().map(|(f, t)| Ok((f.as_str().into(), self.generate(t, n)?))).collect::<Res<_>>()?),
            Ty::Set(t) => {
                let es = (0..n).map(|_| Ok((self.generate(t, n)?, Bool::fresh_const("gen")))).collect::<Res<Vec<_>>>()?;
                return Ok(self.add_set(es));
            }
            Ty::Fun(s, t) => {
                let mut ps: Vec<(Id, Id, Bool)> = vec![];
                for _ in 0..n {
                    let (k, v) = (self.generate(s, n)?, self.generate(t, n)?);
                    let mut c = vec![Bool::fresh_const("gen")];
                    for (l, _, g) in &ps {
                        c.push(not(&and([g.clone(), self.equal(k, *l)?])));
                    }
                    ps.push((k, v, and(c)));
                }
                V::Fun(ps)
            }
            Ty::Seq(t) => {
                let xs = (0..n).map(|_| self.generate(t, n)).collect::<Res<Vec<_>>>()?;
                let all = Int::from_u64(n as u64);
                let len = self.fresh_int("gen", Known::Between(Int::from_i64(0), all.clone()));
                self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));
                V::Seq(xs, len)
            }
            Ty::Variant(ts) => {
                let tag = Int::fresh_const("gen");
                let is: Vec<Bool> = ts.iter().map(|t| self.has_tag(&tag, &t.0)).collect();
                self.side.push(or(is));
                V::Variant(tag, ts.iter().map(|(t, x)| Ok((t.as_str().into(), self.generate(x, n)?))).collect::<Res<_>>()?)
            }
            Ty::Var(_) | Ty::Oper(..) | Ty::Open(..) | Ty::Other(_) => return unsupported("Gen for a type that is not known"),
        };
        Ok(self.add(v))
    }

    /// Some elements of a type about which nothing is known. None if the type is not known.
    fn pool(&mut self, ty: &Ty) -> Vec<Id> {
        if let Some(r) = self.pool.get(ty) {
            return r.clone();
        }
        let r: Vec<Id> = (0..POOL).filter_map(|_| self.anything(ty).ok()).collect();
        self.pool.insert(ty.clone(), r.clone());
        r
    }

    fn default(&mut self, ty: &Ty) -> Res<Id> {
        let v = match ty {
            Ty::Int => V::I(Int::from_i64(0)),
            Ty::Bool => V::B(t(false)),
            Ty::Str | Ty::Const(_) => return Ok(self.string("None")),
            Ty::Set(_) => V::Set(vec![]),
            Ty::Tup(ts) => V::Tup(ts.iter().map(|x| self.default(x)).collect::<Res<_>>()?),
            Ty::Rec(fs) => V::Rec(fs.iter().map(|(n, x)| Ok((n.as_str().into(), self.default(x)?))).collect::<Res<_>>()?),
            Ty::Fun(..) => V::Fun(vec![]),
            Ty::Seq(_) => V::Seq(vec![], Int::from_i64(0)),
            Ty::Variant(os) => {
                let mut xs = vec![];
                for (n, x) in os {
                    xs.push((n.as_str().into(), self.default(x)?));
                }
                V::Variant(self.tag(&os[0].0), xs)
            }
            Ty::Var(o) | Ty::Open(_, o) | Ty::Other(o) => return unsupported(format!("a value of type {o}")),
            Ty::Oper(..) => return unsupported("an operator as a value"),
        };
        Ok(self.add(v))
    }

    /// Takes some element of a set, and says when it is one: `None` if the set has no possible elements.
    fn pick_from(&mut self, set: Id) -> Res<Option<(Id, Bool)>> {
        Ok(Some(match self.cell(set).clone() {
            V::IntSet => (self.add(V::I(Int::fresh_const("int"))), t(true)),
            V::NatSet => {
                let i = self.fresh_int("nat", Known::Natural);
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
            V::FunSet(d, r) => {
                let (mut ps, mut gs) = (vec![], vec![]);
                for (k, g) in self.elems(d)? {
                    match self.pick_from(r)? {
                        Some((v, h)) => {
                            gs.push(or([not(&g), h]));
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                (self.function(ps)?, and(gs))
            }
            V::StrSet => return unsupported("a choice from STRING"),
            _ => return input(format!("{} is used as a set", self.kind(set))),
        }))
    }

    /// `pick_from` for an expression, so that the set can be infinite or large.
    pub fn pick(&mut self, set: &E, env: &Env) -> Res<Option<(Id, Bool)>> {
        if let K::Let(ds, b) = &set.k {
            return self.pick(b, &bind_defs(env, ds));
        }
        if let Some((e, env)) = set.as_name().and_then(|n| definition(env, n)) {
            if is_lazy(&e) && is_specified(&e) {
                return self.pick(&e, &env);
            }
        }
        match set.as_op() {
            Some(("constant", [s])) if is_lazy(s) => self.pick(s, env),
            // An element of { e: x \in S } is e for some x.
            Some(("SET_MAP", a)) if is_lazy(set) => {
                let (mut inner, mut gs) = (env.clone(), vec![]);
                for p in a[1..].chunks(2) {
                    let Some((x, g)) = self.pick(&p[1], env)? else { return Ok(None) };
                    inner = bind(&inner, p[0].as_name().unwrap(), x);
                    gs.push(g);
                }
                let g = and(gs);
                Ok(Some((self.under(&g, |e| e.eval(&a[0], &inner))?, g)))
            }
            Some(("FUN_SET", [d, r])) => {
                let d = self.eval(d, env)?;
                let (mut ps, mut gs) = (vec![], vec![]);
                for (k, g) in self.elems(d)? {
                    match self.pick(r, env)? {
                        Some((v, h)) => {
                            gs.push(or([not(&g), h]));
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                Ok(Some((self.function(ps)?, and(gs))))
            }
            Some(("INT_RANGE", [a, b])) => {
                let (lo, hi) = (self.integer(a, env)?, self.integer(b, env)?);
                let i = self.fresh_int("int", Known::Between(lo.clone(), hi.clone()));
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
            Some((o @ ("SET_MINUS" | "SET_INTERSECT"), [a, b])) if is_lazy(set) => {
                // Both orders are right, but the elements of an infinite set have no limits.
                let (a, b) = if o == "SET_INTERSECT" && is_endless(a) { (b, a) } else { (a, b) };
                let Some((x, g)) = self.pick(a, env)? else { return Ok(None) };
                let m = self.under(&g, |e| e.member_of(x, b, env))?;
                Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let Some((x, g)) = self.pick(s, env)? else { return Ok(None) };
                let p = self.under(&g, |e| e.holds(p, &bind(env, v.as_name().unwrap(), x), false, false))?;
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
        let r = match o {
            "LT" => a.lt(b),
            "LE" => a.le(b),
            "GT" => a.gt(b),
            _ => a.ge(b),
        };
        if a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral { r.simplify() } else { r }
    }

    fn arith(&mut self, o: &str, a: &Int, b: &Int) -> Res<Int> {
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            // `div_euclid` is the division of SMT-LIB, which Apalache uses as well.
            let r = match o {
                "PLUS" => x.checked_add(y),
                "MINUS" => x.checked_sub(y),
                "MULT" => x.checked_mul(y),
                // Z3 takes any result, but always the same one.
                "DIV" | "MOD" if y == 0 => None,
                "DIV" => x.checked_div_euclid(y),
                "MOD" => x.checked_rem_euclid(y),
                _ => u32::try_from(y).ok().and_then(|y| x.checked_pow(y)),
            };
            if let Some(r) = r {
                return Ok(Int::from_i128(r));
            }
        }
        if o == "POW" {
            let Some(n) = literal(b).filter(|n| (0..=4096).contains(n)) else {
                return unsupported("powers with an exponent that is not a constant from 0 to 4096");
            };
            let mut r = Int::from_i64(1);
            for _ in 0..n {
                r = self.arith("MULT", &r, a)?;
            }
            return Ok(r);
        }
        if matches!(o, "DIV" | "MOD") {
            self.guess(eq_int(b, &Int::from_i64(0)));
        }
        let big = a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral;
        let r = match o {
            "PLUS" => Int::add(&[a, b]),
            "MINUS" => Int::sub(&[a, b]),
            "MULT" => Int::mul(&[a, b]),
            "DIV" => a.div(b),
            "MOD" => a.modulo(b),
            _ => unreachable!("not an operator of arithmetic: {o}"),
        };
        // Z3 computes with literals of any size.
        Ok(if big { r.simplify() } else { r })
    }

    /// `/` or `%` of Quint. `steady` says that Apalache has a variable in a or b when it comes to its search.
    fn divide(&mut self, quotient: bool, a: &Int, b: &Int, steady: impl Fn(&Self) -> bool) -> Res<Int> {
        let rest = self.arith("MOD", a, b)?;
        let r = if quotient { self.arith("DIV", a, b)? } else { rest.clone() };
        let mut negative = |x: &Int| match self.limits(x) {
            Some((Some(low), _)) if low >= 0 && !self.is_unlimited(x) => t(false),
            _ => self.compare("LT", x, &Int::from_i64(0)),
        };
        let (a_neg, b_neg) = (negative(a), negative(b));
        if !quotient && self.rounding == Rounding::Down {
            // TLC stops.
            self.note(b_neg.clone());
        }
        let inexact = not(&eq_int(&rest, &Int::from_i64(0)));
        let possible = |x: &Bool| x.as_bool() != Some(false);
        let differ = and([inexact.clone(), a_neg.clone()]);
        if possible(&differ) {
            self.other_rounding.insert(Rounding::ToZero);
            // Apalache computes some of these before its search, and then it rounds to 0. A guess which ones would miss mistakes.
            // It can also compute one copy of a definition and not the other. So the value is vague instead of one of the two.
            if self.rounding == Rounding::Apalache && !steady(self) {
                self.folds = true;
                self.note(differ.clone());
                // -7 / -2 is 4 only for Apalache, and only if it does not compute it before. So this is no reason for a violation.
                let both = and([differ.clone(), b_neg.clone()]);
                if possible(&both) {
                    self.cut.push(both);
                }
            }
        }
        if possible(&b_neg) && (!quotient || possible(&inexact)) {
            self.other_rounding.insert(Rounding::Down);
        }
        let other = match self.rounding {
            Rounding::ToZero => differ,
            Rounding::Down => and([inexact, b_neg.clone()]),
            Rounding::Apalache => return Ok(r),
        };
        let one = Int::from_i64(1);
        let (plus, minus) = if quotient {
            (self.arith("PLUS", &r, &one)?, self.arith("MINUS", &r, &one)?)
        } else {
            (self.arith("MINUS", &r, b)?, self.arith("PLUS", &r, b)?)
        };
        Ok(ite_int(&other, &ite_int(&b_neg, &minus, &plus), &r))
    }

    fn fresh_int(&mut self, prefix: &str, known: Known) -> Int {
        let c = Int::fresh_const(prefix);
        self.known.insert(c.clone(), known);
        c
    }

    /// Limits for the value of a term, which need not be tight. They hold in all states where the value matters:
    /// a value from `a..b` comes with the condition that it is in there, and without it, nothing depends on the value.
    /// Values that TLA+ does not specify are left out, since they have no limits.
    fn limits(&mut self, i: &Int) -> Limits {
        if let Some(n) = literal(i) {
            return Some((Some(n), Some(n)));
        }
        if let Some(r) = self.limits.get(i) {
            return *r;
        }
        let r = match self.known.get(i).cloned() {
            Some(Known::Equal(x)) => self.limits(&x),
            Some(Known::Between(a, b)) => match (self.limits(&a), self.limits(&b)) {
                (Some(a), Some(b)) => Some((a.0, b.1)),
                _ => None,
            },
            Some(Known::Natural) => Some((Some(0), None)),
            Some(Known::Any) => None,
            None => self.limits_of_term(i),
        };
        self.limits.insert(i.clone(), r);
        r
    }

    fn limits_of_term(&mut self, i: &Int) -> Limits {
        const FREE: Limits = Some((None, None));
        let xs: Vec<Int> = i.children().iter().filter_map(|x| x.as_int()).collect();
        if xs.is_empty() {
            return FREE;
        }
        let kind = i.decl().kind();
        let ls: Vec<Limits> = xs.iter().map(|x| self.limits(x)).collect();
        if kind == DeclKind::Ite {
            // The condition is not an integer, so these are the two cases.
            return ls.into_iter().flatten().reduce(|a, b| {
                (a.0.zip(b.0).map(|(x, y)| x.min(y)), a.1.zip(b.1).map(|(x, y)| x.max(y)))
            });
        }
        let ls = ls.into_iter().collect::<Option<Vec<Bounds>>>()?;
        let minus = |a: Bounds| (a.1.and_then(i128::checked_neg), a.0.and_then(i128::checked_neg));
        let plus = |a: Bounds, b: Bounds| {
            let sum = |x: Option<i128>, y: Option<i128>| x.zip(y).and_then(|(x, y)| x.checked_add(y));
            (sum(a.0, b.0), sum(a.1, b.1))
        };
        // The least and the greatest result for the ends of the intervals
        let ends = |a: Bounds, b: Bounds, f: fn(i128, i128) -> Option<i128>| -> Bounds {
            let ((Some(a), Some(c)), (Some(b), Some(d))) = (a, b) else { return (None, None) };
            match [f(a, b), f(a, d), f(c, b), f(c, d)].into_iter().collect::<Option<Vec<_>>>() {
                Some(r) => (r.iter().min().copied(), r.iter().max().copied()),
                None => (None, None),
            }
        };
        match kind {
            DeclKind::Add => ls.into_iter().reduce(plus),
            DeclKind::Sub => ls.into_iter().reduce(|a, b| plus(a, minus(b))),
            DeclKind::Uminus => Some(minus(ls[0])),
            DeclKind::Mul => ls.into_iter().reduce(|a, b| ends(a, b, i128::checked_mul)),
            DeclKind::Idiv => match literal(&xs[1]) {
                Some(n) if n != 0 => Some(ends(ls[0], ls[1], i128::checked_div_euclid)),
                _ => FREE,
            },
            DeclKind::Mod => match literal(&xs[1]) {
                Some(n) if n != 0 => Some((Some(0), n.checked_abs().map(|n| n - 1))),
                _ => FREE,
            },
            _ => FREE,
        }
    }

    /// Does the value depend on one that TLA+ does not specify, so that `limits` may leave it out?
    fn is_unlimited(&mut self, i: &Int) -> bool {
        if let Some(r) = self.unlimited.get(i) {
            return *r;
        }
        let r = match self.known.get(i).cloned() {
            Some(Known::Equal(x)) => self.is_unlimited(&x),
            Some(Known::Between(a, b)) => self.is_unlimited(&a) || self.is_unlimited(&b),
            Some(Known::Natural) => false,
            Some(Known::Any) => true,
            None => i.children().iter().filter_map(|x| x.as_int()).any(|x| self.is_unlimited(&x)),
        };
        self.unlimited.insert(i.clone(), r);
        r
    }

    /// The numbers from `a` to `b`, each with the condition that it is one of them.
    fn interval(&mut self, a: &Int, b: &Int) -> Res<Vec<(Id, Bool)>> {
        let some = self.compare("LE", a, b);
        let unlimited = self.is_unlimited(a) || self.is_unlimited(b);
        let (Some(from), Some(to)) = (self.limits(a), self.limits(b)) else {
            self.cut.push(some.clone());
            self.note(some);
            return Ok(vec![]);
        };
        let (Some(from), Some(to)) = (from.0, to.1) else {
            return unsupported("the elements of a..b, if nothing limits the values of a and b");
        };
        if unlimited {
            let less = self.compare("LT", a, &Int::from_i128(from));
            let more = self.compare("GT", b, &Int::from_i128(to));
            let cut = and([some, or([less, more])]);
            self.cut.push(cut.clone());
            self.note(cut);
        }
        if from > to {
            return Ok(vec![]);
        }
        small(to.checked_sub(from).and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX))?;
        let mut r = vec![];
        for i in from..=to {
            let i = Int::from_i128(i);
            let g = and([self.compare("LE", a, &i), self.compare("LE", &i, b)]);
            if g.as_bool() != Some(false) {
                r.push((self.add(V::I(i)), g));
            }
        }
        Ok(r)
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
                    Slot::Cell(id, v) => {
                        self.note(v.clone());
                        Ok(*id)
                    }
                    Slot::Lazy(x, env, cache, ..) => {
                        if cache.get().is_none() {
                            let r = self.watch(|e| e.eval(x, env))?;
                            let _ = cache.set(r);
                        }
                        let (id, v) = cache.get().unwrap().clone();
                        self.note(v);
                        Ok(id)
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
            ("constant", [x]) => {
                let key = Rc::as_ptr(e);
                if let Some((_, id, v, cut)) = self.constants.get(&key).cloned() {
                    self.note(v);
                    self.cut.extend(cut);
                    return Ok(id);
                }
                let before = self.cut.len();
                let (id, v) = self.watch(|e| e.eval(x, &None))?;
                let cut = self.cut[before..].to_vec();
                self.constants.insert(key, (e.clone(), id, v.clone(), cut));
                self.note(v);
                id
            }
            ("PRIME", [x]) => {
                let n = x.as_name().expect("the preprocessor moves primes to the variables");
                if let Some(v) = self.vague_next.get(n).cloned() {
                    self.note(v);
                }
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
            (QUOTIENT | REMAINDER, [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let r = self.divide(o == QUOTIENT, &x, &y, |e| [&a[0], &a[1]].iter().any(|x| is_steady(x, env, &e.consts)))?;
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
                let x = self.under(&c, |e| e.eval(x, env))?;
                let y = self.under(&not(&c), |e| e.eval(y, env))?;
                self.merge(&[c.clone(), not(&c)], &[x, y])?
            }
            ("CASE" | "CASE_OTHER", _) if e.ty != Ty::Bool => {
                // As in Apalache: the first arm whose guard holds, or else OTHER, or else the last arm.
                let (arms, other) = if o == "CASE" { (a, None) } else { (&a[1..], Some(&a[0])) };
                let n = arms.len() / 2;
                self.arms(&arms.chunks(2).map(|p| p[0].clone()).collect::<Vec<_>>(), other.is_some(), env)?;
                let (mut gs, mut cs) = (vec![], vec![]);
                let mut before = t(true);
                for (i, p) in arms.chunks(2).enumerate() {
                    if other.is_none() && i == n - 1 {
                        gs.push(before.clone());
                        cs.push(self.under(&before, |e| e.eval(&p[1], env))?);
                        break;
                    }
                    let g = self.under(&before, |e| e.holds(&p[0], env, false, false))?;
                    if g.as_bool() != Some(false) {
                        let here = and([before.clone(), g.clone()]);
                        cs.push(self.under(&here, |e| e.eval(&p[1], env))?);
                        gs.push(here);
                    }
                    before = and([before, not(&g)]);
                }
                if let Some(x) = other {
                    cs.push(self.under(&before, |e| e.eval(x, env))?);
                    gs.push(before);
                }
                self.merge(&gs, &cs)?
            }
            ("TUPLE", _) => {
                let xs = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                if matches!(e.ty, Ty::Seq(_)) {
                    let n = Int::from_u64(xs.len() as u64);
                    return Ok(self.add_seq(xs, n));
                }
                if !matches!(e.ty, Ty::Tup(_)) {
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
                if matches!(self.cell(f), V::Tup(_) | V::Rec(_)) {
                    return self.part(f, i);
                }
                let i = self.eval(i, env)?;
                self.apply(f, i, &e.ty)?
            }
            ("DOMAIN", [f]) => {
                let f = self.eval(f, env)?;
                let ids: Vec<Id> = match self.cell(f).clone() {
                    V::Fun(ps) => return Ok(self.add_set(ps.into_iter().map(|p| (p.0, p.2)))),
                    V::Seq(xs, n) => {
                        let es: Vec<_> = (0..xs.len()).map(|i| (self.int(i as i64 + 1), self.below(i, &n))).collect();
                        return Ok(self.add_set(es));
                    }
                    V::Tup(xs) => (1..=xs.len()).map(|i| self.int(i as i64)).collect(),
                    V::Rec(fs) => fs.iter().map(|f| self.string(&f.0)).collect(),
                    _ => return input(format!("{} has no DOMAIN", self.kind(f))),
                };
                self.add_set(ids.into_iter().map(|i| (i, t(true))))
            }
            ("EXCEPT" | REPLACE, _) => {
                let mut f = self.eval(&a[0], env)?;
                for p in a[1..].chunks(2) {
                    let Some(("TUPLE", path)) = p[0].as_op() else { return unsupported("this form of EXCEPT") };
                    let (v, vague) = self.watch(|e| e.eval(&p[1], env))?;
                    // Outside of the domain, EXCEPT changes nothing. So in [f EXCEPT ![k] = f[k] + 1], f[k] matters only inside.
                    if o == REPLACE {
                        // For Quint, it is a mistake to change what is not there.
                        let k = self.eval(&path[0], env)?;
                        let inside = self.has_place(f, k)?;
                        self.note(or([not(&inside), vague]));
                    } else if let (V::Fun(_), false) = (self.cell(f), vague.as_bool() == Some(false)) {
                        let k = self.eval(&path[0], env)?;
                        let inside = self.has_place(f, k)?;
                        self.note(and([inside, vague]));
                    } else {
                        self.note(vague);
                    }
                    f = self.update(f, path, v, env)?;
                }
                f
            }
            ("FUN_CTOR", _) => {
                let mut ps = vec![];
                let names: Vec<Rc<str>> = a[1..].chunks(2).map(|p| p[0].as_name().unwrap().clone()).collect();
                self.product(&a[1..], env, &mut |this, env, g| {
                    let ks = names.iter().map(|n| this.lookup(n, env)).collect::<Res<Vec<_>>>()?;
                    let k = if ks.len() == 1 { ks[0] } else { this.add(V::Tup(ks)) };
                    ps.push((k, this.under(&g, |e| e.eval(&a[0], env))?, g));
                    Ok(())
                })?;
                self.function(ps)?
            }
            ("FUN_SET", [d, r]) => {
                let (d, r) = (self.eval(d, env)?, self.eval(r, env)?);
                self.add(V::FunSet(d, r))
            }
            ("Apalache!SetAsFun", [s]) => {
                let s = self.eval(s, env)?;
                self.set_as_fun(s)?
            }
            ("rapalache!Put", [m, k, v]) => {
                let (m, k, v) = (self.eval(m, env)?, self.eval(k, env)?, self.eval(v, env)?);
                let V::Fun(ps) = self.cell(m).clone() else { return input("put needs a map") };
                let mut out = vec![(k, v, t(true))];
                for (l, w, g) in ps {
                    let q = self.equal(k, l)?;
                    let g = and([g, not(&q)]);
                    if g.as_bool() != Some(false) {
                        out.push((l, w, g));
                    }
                }
                self.add(V::Fun(out))
            }
            // Apalache takes the number of cells for the capacity. The length itself is as good: nothing else is in the sequence.
            ("Sequences!Len" | "ApalacheInternal!__ApalacheSeqCapacity", [s]) => {
                let s = self.eval(s, env)?;
                let n = self.sequence(s)?.1;
                self.add(V::I(n))
            }
            ("Sequences!Append", [s, x]) => {
                let (s, x) = (self.eval(s, env)?, self.eval(x, env)?);
                self.append(s, x)?
            }
            ("Sequences!Concat", [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                self.concat(x, y)?
            }
            ("Sequences!Head", [s]) => {
                let (s, one) = (self.eval(s, env)?, self.int(1));
                self.apply(s, one, &e.ty)?
            }
            ("Sequences!Tail" | TAIL, [s]) => {
                let s = self.eval(s, env)?;
                let n = self.sequence(s)?.1;
                let empty = eq_int(&n, &Int::from_i64(0));
                if o == TAIL { self.note(empty) } else { self.guess(empty) }
                self.slice(s, &Int::from_i64(1), &n)?
            }
            (RANGE, [fine, s]) => {
                let fine = self.holds(fine, env, false, false)?;
                self.note(not(&fine));
                self.eval(s, env)?
            }
            ("Sequences!SubSeq" | SLICE, [s, x, y]) => {
                let (s, x, y) = (self.eval(s, env)?, self.integer(x, env)?, self.integer(y, env)?);
                let x = self.arith("MINUS", &x, &Int::from_i64(1))?;
                let n = self.sequence(s)?.1;
                let outside = or([self.compare("LT", &x, &Int::from_i64(0)), self.compare("GT", &y, &n)]);
                if o == SLICE {
                    let reversed = self.compare("GT", &x, &y);
                    self.note(or([reversed, outside]));
                } else {
                    let some = self.compare("LT", &x, &y);
                    self.guess(and([some, outside]));
                }
                self.slice(s, &x, &y)?
            }
            ("Sequences!SelectSeq", [x, p, s]) => {
                let s = self.eval(s, env)?;
                let (xs, n) = self.sequence(s)?;
                let mut r = self.add(V::Seq(vec![], Int::from_i64(0)));
                for (i, y) in xs.into_iter().enumerate() {
                    let here = self.below(i, &n);
                    let g = self.under(&here, |e| e.holds(p, &bind(env, x.as_name().unwrap(), y), false, false))?;
                    let g = and([here, g]);
                    let more = self.append(r, y)?;
                    r = self.either(&g, more, r)?;
                }
                r
            }
            ("Apalache!MkSeq", [x, body, n]) => {
                let n = self.integer(n, env)?;
                // The places after the end have elements as well, which do not matter.
                let places = self.interval(&Int::from_i64(1), &n)?;
                let mut xs = vec![];
                for (i, g) in places {
                    xs.push(self.under(&g, |e| e.eval(body, &bind(env, x.as_name().unwrap(), i)))?);
                }
                let (zero, all) = (Int::from_i64(0), Int::from_u64(xs.len() as u64));
                let n = ite_int(&self.compare("LT", &n, &zero), &zero, &n);
                // Only a number that TLA+ does not specify can be greater than its limits.
                let n = ite_int(&self.compare("LT", &all, &n), &all, &n);
                self.add_seq(xs, n)
            }
            ("Apalache!ApaFoldSet" | "Apalache!ApaFoldSeqLeft" | FOLD_RIGHT | "Apalache!Repeat", [acc, x, body, z, s]) => {
                let (mut r, s) = (self.eval(z, env)?, self.eval(s, env)?);
                let mut steps: Vec<(Id, Bool)> = vec![];
                if o == "Apalache!ApaFoldSet" {
                    let es = self.elems(s)?;
                    steps = self.once(es)?;
                } else if o == "Apalache!Repeat" {
                    let V::I(n) = self.cell(s).clone() else { return input("Repeat needs a number") };
                    steps = self.interval(&Int::from_i64(1), &n)?;
                } else {
                    let (xs, n) = self.sequence(s)?;
                    steps = xs.into_iter().enumerate().map(|(i, x)| (x, self.below(i, &n))).collect();
                    if o == FOLD_RIGHT {
                        steps.reverse();
                    }
                }
                for (y, g) in steps {
                    if g.as_bool() != Some(false) {
                        let env = bind(&bind(env, acc.as_name().unwrap(), r), x.as_name().unwrap(), y);
                        let more = self.under(&g, |e| e.eval(body, &env))?;
                        r = self.either(&g, more, r)?;
                    }
                }
                r
            }
            ("Variants!Variant", [tag, x]) => {
                let n = literal_name(tag)?;
                let (i, x) = (self.tag(n), self.eval(x, env)?);
                self.add(V::Variant(i, vec![(n.into(), x)]))
            }
            ("Variants!VariantTag", [v]) => {
                let v = self.eval(v, env)?;
                let i = self.variant(v)?.0;
                self.add(V::S(i))
            }
            ("Variants!VariantGetUnsafe", [tag, v]) => {
                let v = self.eval(v, env)?;
                let n = literal_name(tag)?;
                // For another tag, the result is not specified.
                let (i, xs) = self.variant(v)?;
                match xs.iter().find(|x| *x.0 == *n) {
                    Some(x) => {
                        let is = self.has_tag(&i, n);
                        self.choose_known(vec![is], vec![x.1], &e.ty)?
                    }
                    None => self.unspecified(None, &e.ty, t(true))?,
                }
            }
            // The same, where a condition around it says that the variant has the tag.
            ("rapalache!Payload", [tag, v]) => {
                let v = self.eval(v, env)?;
                let n = literal_name(tag)?;
                match self.variant(v)?.1.iter().find(|x| *x.0 == *n) {
                    Some(x) => x.1,
                    None => self.default(&e.ty)?,
                }
            }
            ("Variants!VariantGetOrElse", [tag, v, d]) => {
                let v = self.eval(v, env)?;
                let n = literal_name(tag)?;
                let (i, xs) = self.variant(v)?;
                let is = self.has_tag(&i, n);
                let d = self.under(&not(&is), |e| e.eval(d, env))?;
                match xs.iter().find(|x| *x.0 == *n) {
                    Some(x) => {
                        self.either(&is, x.1, d)?
                    }
                    None => d,
                }
            }
            ("Variants!VariantFilter", [tag, s]) => {
                let s = self.eval(s, env)?;
                let n = literal_name(tag)?;
                let mut es = vec![];
                for (v, g) in self.elems(s)? {
                    let (i, xs) = self.variant(v)?;
                    if let Some(x) = xs.iter().find(|x| *x.0 == *n) {
                        es.push((x.1, and([g, self.has_tag(&i, n)])));
                    }
                }
                self.add_set(es)
            }
            ("SET_ENUM", _) => {
                let es = a.iter().map(|x| Ok((self.eval(x, env)?, t(true)))).collect::<Res<Vec<_>>>()?;
                self.add_set(es)
            }
            ("INT_RANGE", [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let es = self.interval(&x, &y)?;
                self.add_set(es)
            }
            ("SET_UNION2", [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                let es = self.elems(x)?.into_iter().chain(self.elems(y)?).collect::<Vec<_>>();
                self.add_set(es)
            }
            ("SET_INTERSECT" | "SET_MINUS", [x, y]) => {
                let (x, y) = if o == "SET_INTERSECT" && is_endless(x) { (y, x) } else { (x, y) };
                // Each element looks at y again, and then something like a CHOOSE in it could have another value.
                let whole = is_endless(y) && is_specified(y);
                let (mut x, mut s) = (self.eval(x, env)?, if whole { None } else { Some(self.eval(y, env)?) });
                if let (Some(s), "SET_INTERSECT", V::IntSet | V::NatSet | V::StrSet) = (&mut s, o, self.cell(x)) {
                    std::mem::swap(&mut x, s);
                }
                let mut es = vec![];
                for (c, g) in self.elems(x)? {
                    let m = match s {
                        Some(s) => self.member(c, s)?,
                        None => self.under(&g, |e| e.member_of(c, y, env))?,
                    };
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
                    let h = self.under(&g, |e| e.holds(p, &bind(env, x, c), false, false))?;
                    es.push((c, and([g, h])));
                }
                self.add_set(es)
            }
            ("SET_MAP", _) => {
                let mut es = vec![];
                self.product(&a[1..], env, &mut |this, env, g| {
                    if g.as_bool() != Some(false) {
                        es.push((this.under(&g, |e| e.eval(&a[0], env))?, g));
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
                for (_, c) in self.once(es)? {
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
            (GEN, [n]) => {
                if self.budget.is_some() {
                    return unsupported("all choices of a step with Gen");
                }
                let n = self.eval(n, env)?;
                match self.cell(n) {
                    V::I(n) => match literal(n) {
                        Some(n @ 1..) => self.generate(&e.ty, n as usize)?,
                        _ => return input("Gen(n) needs a constant n above 0"),
                    },
                    _ => return input("Gen(n) needs a number"),
                }
            }
            ("CHOOSE3", _) | ("Apalache!Guess", _) => {
                let o_is_choose = o == "CHOOSE3";
                let set = if o_is_choose {
                    let s = op(a[1].ty.clone(), "SET_FILTER", a.to_vec());
                    self.eval(&s, env)?
                } else {
                    self.eval(&a[0], env)?
                };
                let es = self.elems(set)?;
                if es.is_empty() {
                    return self.unspecified(None, &e.ty, t(true));
                }
                // The last choice is for the empty set. Then nothing is known about the result.
                let empty = and(es.iter().map(|x| not(&x.1)));
                let cells: Vec<Id> = es.iter().map(|x| x.0).collect();
                let any = self.unspecified(self.largest(&cells), &e.ty, empty.clone())?;
                let o = self.oracle(es.len() + 1);
                let ok = o.iter().zip(es.iter().map(|x| x.1.clone()).chain([empty]));
                let ok = or(ok.map(|(o, g)| and([o.clone(), g])));
                self.side.push(ok);
                let cells: Vec<Id> = cells.into_iter().chain([any]).collect();
                let r = self.merge(&o, &cells)?;
                if o_is_choose && es.len() > 1 {
                    self.guessed = true;
                    if self.strict {
                        // With several candidates, TLA+ does not say which one it is.
                        let mut others = vec![];
                        for (c, g) in &es {
                            others.push(and([g.clone(), not(&self.equal(*c, r)?)]));
                        }
                        self.guess(or(others));
                    }
                }
                r
            }
            _ if e.ty == Ty::Bool => {
                let b = self.holds(e, env, false, false)?;
                self.boolean(b)
            }
            _ => return unsupported(format!("the operator {o} with {} arguments, of type {:?}", a.len(), e.ty)),
        })
    }

    fn variant(&self, v: Id) -> Res<(Int, Vec<(Rc<str>, Id)>)> {
        match self.cell(v) {
            V::Variant(i, xs) => Ok((i.clone(), xs.clone())),
            _ => input(format!("{} is used as a variant", self.kind(v))),
        }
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
            _ => unreachable!("the callers check that it is a tuple or a record"),
        }
    }

    /// Is `k` in the domain of a function or a sequence?
    fn has_place(&mut self, f: Id, k: Id) -> Res<Bool> {
        match (self.cell(f).clone(), self.cell(k).clone()) {
            (V::Fun(ps), _) => {
                let own = self.add_set(ps.into_iter().map(|p| (p.0, p.2)));
                self.member(k, own)
            }
            (V::Seq(_, n), V::I(i)) => {
                Ok(and([self.compare("GE", &i, &Int::from_i64(1)), self.compare("LE", &i, &n)]))
            }
            _ => input(format!("{} has no such place", self.kind(f))),
        }
    }

    /// `holds` for a property. An `assert` in it that fails makes the spec a mistake, also where the result does not depend on it.
    pub fn judge(&mut self, e: &E, env: &Env, neg: bool) -> Res<Bool> {
        let b = self.holds(e, env, neg, true)?;
        // `holds` has noted already what else is not specified.
        let (f, _) = self.watch(|this| this.fails(e, env))?;
        self.note(f);
        Ok(b)
    }

    /// When does an `assert` in `e` fail, if the parts of `e` are evaluated in their order, as `quint run` does it?
    pub fn fails(&mut self, e: &E, env: &Env) -> Res<Bool> {
        if !self.may_assert(e) {
            return Ok(t(false));
        }
        let (o, a) = match &e.k {
            K::Let(ds, b) => {
                let env = bind_defs(env, ds);
                let (first, b) = (self.fails_first(ds, &env)?, self.fails(b, &env)?);
                return Ok(or([first, b]));
            }
            K::Op(o, a) => (&**o, &a[..]),
            // A definition is evaluated where it is used.
            K::Name(n) => match slot(env, n) {
                Some(Slot::Lazy(d, env, _, known, _)) => {
                    if known.get().is_none() {
                        let _ = known.set(self.fails(d, env)?);
                    }
                    return Ok(known.get().unwrap().clone());
                }
                _ => return Ok(t(false)),
            },
            _ => return Ok(t(false)),
        };
        match (o, a) {
            (ASSERT, [x]) => {
                let inner = self.fails(x, env)?;
                let bad = self.holds(x, env, true, false)?;
                Ok(or([inner, bad]))
            }
            ("AND" | "OR" | "IMPLIES", _) => {
                let (mut all, mut before) = (vec![], t(true));
                for (i, x) in a.iter().enumerate() {
                    let f = self.fails(x, env)?;
                    all.push(and([before.clone(), f]));
                    // The next part counts if this one does not decide the result.
                    let go_on = self.holds(x, env, o == "OR" || (o == "IMPLIES" && i > 0), false)?;
                    before = and([before, go_on]);
                }
                Ok(or(all))
            }
            ("IF_THEN_ELSE", [c, x, y]) => {
                let (f, g) = (self.fails(c, env)?, self.holds(c, env, false, false)?);
                let (x, y) = (self.fails(x, env)?, self.fails(y, env)?);
                Ok(or([f, and([g.clone(), x]), and([not(&g), y])]))
            }
            // From `match`. The guards only compare tags.
            ("CASE" | "CASE_OTHER", _) => {
                let (arms, other) = if o == "CASE" { (a, None) } else { (&a[1..], Some(&a[0])) };
                let (mut all, mut before) = (vec![], t(true));
                for p in arms.chunks(2) {
                    let (g, f) = (self.holds(&p[0], env, false, false)?, self.fails(&p[1], env)?);
                    all.push(and([before.clone(), g.clone(), f]));
                    before = and([before, not(&g)]);
                }
                if let Some(x) = other {
                    all.push(and([before, self.fails(x, env)?]));
                }
                Ok(or(all))
            }
            ("constant", [x]) => self.fails(x, &None),
            ("EXISTS3" | "FORALL3" | "SET_FILTER" | "CHOOSE3", [x, s, p]) => self.fails_for(&[x, s], p, env),
            ("SET_MAP" | "FUN_CTOR", [p, sets @ ..]) => self.fails_for(&sets.iter().collect::<Vec<_>>(), p, env),
            ("Apalache!ApaFoldSet" | "Apalache!ApaFoldSeqLeft" | FOLD_RIGHT | "Apalache!Repeat", [_, _, body, rest @ ..])
            | ("Apalache!MkSeq" | "Sequences!SelectSeq", [_, body, rest @ ..]) => {
                if self.may_assert(body) {
                    return unsupported("an assert inside of a fold, or of select for a list");
                }
                Ok(or(rest.iter().map(|x| self.fails(x, env)).collect::<Res<Vec<_>>>()?))
            }
            // All arguments are evaluated. For `any`, each of them can be the first one.
            _ => Ok(or(a.iter().map(|x| self.fails(x, env)).collect::<Res<Vec<_>>>()?)),
        }
    }

    /// `fails` for the definitions that `quint run` evaluates before the body of the LET. They are in `env` already.
    pub fn fails_first(&mut self, defs: &[Rc<Def>], env: &Env) -> Res<Bool> {
        let first: Vec<_> = defs.iter().filter(|d| self.eager.contains(&d.name)).collect();
        let all = first.iter().map(|d| match slot(env, &d.name) {
            Some(Slot::Lazy(x, env, ..)) => self.fails(x, env),
            _ => unreachable!("a definition of this LET"),
        });
        Ok(or(all.collect::<Res<Vec<_>>>()?))
    }

    /// `fails` for a body that is evaluated for each element. `sets` has the name and the set for each of them.
    fn fails_for(&mut self, sets: &[&E], body: &E, env: &Env) -> Res<Bool> {
        let [x, s, rest @ ..] = sets else { return self.fails(body, env) };
        let mut all = vec![self.fails(s, env)?];
        if self.may_assert(body) || rest.iter().any(|x| self.may_assert(x)) {
            let s = self.eval(s, env)?;
            for (c, g) in self.elems(s)? {
                let f = self.fails_for(rest, body, &bind(env, x.as_name().unwrap(), c))?;
                all.push(and([g, f]));
            }
        }
        Ok(or(all))
    }

    fn may_assert(&self, e: &E) -> bool {
        has_assert(e) || mentions(e, &self.asserted)
    }

    /// `[f EXCEPT ![path] = v]`
    fn update(&mut self, f: Id, path: &[E], v: Id, env: &Env) -> Res<Id> {
        let Some((i, rest)) = path.split_first() else { return Ok(v) };
        match self.cell(f).clone() {
            V::Fun(mut ps) => {
                let k = self.eval(i, env)?;
                for (l, w, _) in &mut ps {
                    let q = self.equal(k, *l)?;
                    if q.as_bool() != Some(false) {
                        let new = self.update(*w, rest, v, env)?;
                        *w = self.either(&q, new, *w)?;
                    }
                }
                return Ok(self.add(V::Fun(ps)));
            }
            V::Seq(mut xs, n) => {
                let k = self.integer(i, env)?;
                for (j, x) in xs.iter_mut().enumerate() {
                    let q = eq_int(&k, &Int::from_u64(j as u64 + 1));
                    if q.as_bool() != Some(false) {
                        let new = self.update(*x, rest, v, env)?;
                        *x = self.either(&q, new, *x)?;
                    }
                }
                return Ok(self.add(V::Seq(xs, n)));
            }
            V::Tup(_) | V::Rec(_) => (),
            _ => return input(format!("EXCEPT for {}", self.kind(f))),
        }
        let old = self.part(f, i)?;
        let new = self.update(old, rest, v, env)?;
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
            _ => unreachable!("only tuples and records come here"),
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
            let (mut r, mut vague) = (vec![], vec![]);
            for (p, n) in ps {
                let (b, v) = this.watch(|e| e.holds(p, env, *n != neg, witness))?;
                vague.push((b.clone(), v));
                if b.as_bool() == Some(!conj) {
                    this.note(vague_junction(conj, &vague));
                    return Ok(b);
                }
                r.push(b);
            }
            this.note(vague_junction(conj, &vague));
            Ok(if conj { and(r) } else { or(r) })
        };
        let atom = match (o, a) {
            ("AND", _) => return parts(self, true, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            ("OR" | ANY, _) => return parts(self, false, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            ("IMPLIES", [x, y]) => return parts(self, false, &[(x, true), (y, false)]),
            ("NOT", [x]) => return self.holds(x, env, !neg, witness),
            (ASSERT, [x]) => {
                let b = self.holds(x, env, false, false)?;
                if !self.trust {
                    self.note(not(&b));
                }
                b
            }
            (ONE_ARM, guards) => {
                self.arms(guards, true, env)?;
                t(true)
            }
            ("IF_THEN_ELSE", [c, x, y]) => {
                let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.holds(x, env, neg, witness),
                    Some(false) => return self.holds(y, env, neg, witness),
                    None => (),
                }
                let x = self.under(&c, |e| e.holds(x, env, neg, witness))?;
                let y = self.under(&not(&c), |e| e.holds(y, env, neg, witness))?;
                return Ok(ite_bool(&c, &x, &y));
            }
            ("CASE" | "CASE_OTHER", _) => {
                let guards: Vec<E> = if o == "CASE" { a } else { &a[1..] }.chunks(2).map(|p| p[0].clone()).collect();
                self.arms(&guards, o != "CASE", env)?;
                return self.holds(&case_as_or(o, a), env, neg, witness);
            }
            ("EXISTS3" | "FORALL3", [x, s, p]) => {
                let x = x.as_name().unwrap();
                let neg_body = neg;
                if (o == "EXISTS3") != neg && witness {
                    let Some((c, g)) = self.pick(s, env)? else { return Ok(t(false)) };
                    if g.as_bool() == Some(false) {
                        return Ok(g);
                    }
                    let b = self.under(&g, |e| e.holds(p, &bind(env, x, c), neg_body, true))?;
                    return Ok(and([g, b]));
                }
                let exists = (o == "EXISTS3") != neg;
                let s = self.eval(s, env)?;
                let (mut r, mut vague) = (vec![], vec![]);
                for (c, g) in self.elems(s)? {
                    self.spend(CHOICE)?;
                    let (b, v) = self.watch(|e| e.holds(p, &bind(env, x, c), neg_body, witness))?;
                    let v = and([g.clone(), v]);
                    let b = if exists { and([g, b]) } else { or([not(&g), b]) };
                    vague.push((b.clone(), v));
                    if b.as_bool() == Some(exists) {
                        self.note(vague_junction(!exists, &vague));
                        return Ok(b);
                    }
                    r.push(b);
                }
                self.note(vague_junction(!exists, &vague));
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
            (
                "FUN_APP" | "PRIME" | "CHOOSE3" | "Apalache!Guess" | GEN | "constant" | "Sequences!Head" | "Apalache!ApaFoldSet"
                | "Apalache!ApaFoldSeqLeft" | FOLD_RIGHT | "Apalache!Repeat" | "Variants!VariantGetUnsafe" | "rapalache!Payload"
                | "Variants!VariantGetOrElse",
                _,
            ) => {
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
            V::Fun(ps) => {
                let ps = ps.into_iter().map(|(k, v, g)| (self.freeze(k, memo), self.freeze(v, memo), self.freeze_bool(g)));
                V::Fun(ps.collect())
            }
            V::Seq(xs, n) => V::Seq(xs.into_iter().map(|x| self.freeze(x, memo)).collect(), self.freeze_int(n)),
            V::Variant(i, xs) => {
                V::Variant(self.freeze_int(i), xs.into_iter().map(|(n, x)| (n, self.freeze(x, memo))).collect())
            }
            V::Pow(s) => V::Pow(self.freeze(s, memo)),
            V::FunSet(d, r) => V::FunSet(self.freeze(d, memo), self.freeze(r, memo)),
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
        let c = self.fresh_int("i", Known::Equal(i.clone()));
        self.side.push(c.eq(&i));
        c
    }
}

/// Sets for which a choice or a membership test need not compute the set.
fn is_lazy(e: &E) -> bool {
    let ops = ["INT_RANGE", "SET_POWERSET", "SET_TIMES", "RECORD_SET", "SET_UNION2", "SET_FILTER", "FUN_SET", "Sequences!Seq", "constant"];
    match &e.k {
        K::IntSet | K::NatSet => true,
        K::Let(_, b) => is_lazy(b),
        K::Op(o, a) if &**o == "SET_MAP" => a[1..].chunks(2).any(|p| is_lazy(&p[1])),
        K::Op(o, a) if &**o == "SET_MINUS" => is_lazy(&a[0]),
        K::Op(o, a) if &**o == "SET_INTERSECT" => a.iter().any(is_lazy),
        K::Op(o, _) => ops.contains(&&**o),
        _ => false,
    }
}

/// Can the set be infinite, even if all that it reads is finite?
fn is_endless(e: &E) -> bool {
    match &e.k {
        K::IntSet | K::NatSet => true,
        K::Op(o, a) => match &**o {
            "SET_MINUS" => is_endless(&a[0]),
            "SET_FILTER" => is_endless(&a[1]),
            "SET_INTERSECT" => a.iter().all(is_endless),
            "SET_UNION2" => a.iter().any(is_endless),
            _ => false,
        },
        _ => false,
    }
}

/// Does TLA+ specify the value of `e`, so that two translations of it have the same one? This can say no too often.
fn is_specified(e: &E) -> bool {
    match &e.k {
        K::Op(o, a) => {
            let ok = match &**o {
                "FUN_APP" => matches!(a[0].ty, Ty::Tup(_) | Ty::Rec(_)),
                "EQ" | "NE" | "AND" | "OR" | ANY | "NOT" | "LT" | "LE" | "GT" | "GE" | "PLUS" | "MINUS" | "UNARY_MINUS" | "SET_IN" | "SET_NOT_IN"
                | "TUPLE" | "RECORD" | "SET_ENUM" | "SET_MAP" | "SET_FILTER" | "SET_TIMES" | "SET_UNION2" | "SET_MINUS" | "SET_INTERSECT"
                | "RECORD_SET" | "FUN_SET" | "INT_RANGE" | "SET_POWERSET" | "Variants!Variant" | "constant" => true,
                _ => false,
            };
            ok && a.iter().all(is_specified)
        }
        K::Let(ds, b) => is_specified(b) && ds.iter().all(|d| is_specified(&d.body)),
        _ => true,
    }
}

fn literal_name(e: &E) -> Res<&str> {
    match &e.k {
        K::Str(s) => Ok(s),
        _ => unsupported("a record field that is not a constant"),
    }
}

/// A `CASE` with Boolean arms. As in Apalache, all arms count, even if their guards overlap.
pub fn case_as_or(o: &str, a: &[E]) -> E {
    let (arms, other) = if o == "CASE" { (a, None) } else { (&a[1..], Some(&a[0])) };
    let mut d: Vec<E> = arms.chunks(2).map(|p| op(Ty::Bool, "AND", p.to_vec())).collect();
    if let Some(x) = other {
        let none = arms.chunks(2).map(|p| op(Ty::Bool, "NOT", vec![p[0].clone()]));
        d.push(op(Ty::Bool, "AND", none.chain([x.clone()]).collect()));
    }
    op(Ty::Bool, "OR", d)
}

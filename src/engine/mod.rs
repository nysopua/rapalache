//! Translates expressions into SMT, after the encoding of Apalache (Konnov, Kukovec, Tran, OOPSLA 2019).
//!
//! A value is a cell of the arena. A Boolean, an integer or a string is an SMT term. A tuple or a record points to
//! the cells of its parts. A set points to the cells that *can* be its elements, each with a guard: an SMT formula
//! that says when the cell is in the set. So a set with n possible elements needs n guards, and no theory of sets.
//!
//! Unlike the Scala code, this translation has no constants and constraints for intermediate results: a guard is a
//! term, and Z3 shares equal terms. The only new constants are those for choices, so that a translation cannot
//! constrain the solver by accident.
mod choices;
mod division;
mod equality;
mod eval;
mod functions;
mod holds;
mod numbers;
mod sets;
mod terms;
mod unspecified;

use crate::checker::Value;
use crate::ir::*;
use crate::prep::{has_assert, mentions, ANY, ASSERT, FOLD_RIGHT, GEN, QUOTIENT, RANGE, REMAINDER, REPLACE, SLICE, TAIL};
use crate::trans::ONE_ARM;
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use z3::ast::{Ast, AstKind, Bool, Int};
use z3::{DeclKind, FuncDecl, Sort};

pub use division::*;
use eval::*;
pub use holds::*;
use numbers::*;
pub use sets::Code;
pub use terms::*;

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
    /// `a..b`. This one and those below are sets as they were written, see `sets`.
    Range(Int, Int),
    /// `Seq(S)`
    Seqs(Id),
    /// `S \X T`
    Tuples(Vec<Id>),
    /// `[a: S, b: T]`, sorted by name
    Records(Vec<(Rc<str>, Id)>),
    /// The union of the sets whose guards hold
    Any(Vec<(Id, Bool)>),
    /// A set that is vague, or adds to `cut`. This only matters where the set is used.
    Vague(Kept),
    /// This set, where each use evaluates something again that TLA+ may not specify. If it does not, the uses could differ, so they refuse it.
    Again(Id),
    /// `S \ T`
    Minus(Id, Id),
    /// `S \intersect T`
    Both(Id, Id),
    /// `{ x \in S: P }`
    Where(Id, Code),
    /// `{ e: x \in S, y \in T }`
    Image(Vec<Id>, Code),
}

/// The values of the variables or the constants, by name.
pub type State = HashMap<Rc<str>, Id>;

/// A result for several uses: the value, when it is vague, and what it adds to `cut`. `Engine::reuse` says both again.
type Kept = (Id, Bool, Vec<Bool>);

enum Slot {
    /// With the condition under which it is vague
    Cell(Id, Bool),
    /// A LET definition, which is translated when it is first used.
    /// The others are for `Engine::fails` and
    /// `is_steady`.
    Lazy(E, Env, OnceCell<Kept>, OnceCell<Bool>, OnceCell<bool>),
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

const MAX_PRODUCT: usize = 200_000;

/// What an element of a quantifier costs, if the work has a limit. The solver gets a formula for each.
pub const CHOICE: usize = 20;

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
    constants: HashMap<*const Ex, (E, Kept)>,
    /// The elements of sets that were written in another way
    listed: HashMap<Id, Kept>,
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

    /// The result of `f` for several uses. Each of them needs `reuse`.
    fn keep(&mut self, f: impl FnOnce(&mut Self) -> Res<Id>) -> Res<Kept> {
        let before = self.cut.len();
        let (id, vague) = self.watch(f)?;
        Ok((id, vague, self.cut.split_off(before)))
    }

    fn reuse(&mut self, (id, vague, cut): Kept) -> Id {
        self.note(vague);
        self.cut.extend(cut);
        id
    }

    /// `watch` with `strict`, so that it also notes numbers that TLA+ does not specify. It computes everything again, because what
    /// is known from before does not say this.
    pub fn watch_strictly<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<(T, Bool)> {
        let (constants, listed) = (std::mem::take(&mut self.constants), std::mem::take(&mut self.listed));
        let (apps, as_fun) = (std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));
        let (strict, guessed) = (std::mem::replace(&mut self.strict, true), self.guessed);
        let r = self.watch(f);
        (self.strict, self.guessed) = (strict, guessed);
        (self.constants, self.listed, self.apps, self.as_fun) = (constants, listed, apps, as_fun);
        r
    }

    /// For a change of `trust`, since what was vague about a constant depends on it.
    pub fn forget_constants(&mut self) {
        self.constants.clear();
        self.listed.clear();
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
            V::IntSet | V::NatSet | V::StrSet | V::Seqs(_) => "an infinite set",
            V::Range(..) | V::Tuples(_) | V::Records(_) | V::Any(_) | V::Vague(..) | V::Again(_) | V::Minus(..) | V::Both(..) | V::Where(..) | V::Image(..) => "a set",
        }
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

    /// `holds` for a property. An `assert` in it that fails makes the spec a mistake, also where the result does not depend on it.
    pub fn judge(&mut self, e: &E, env: &Env, neg: bool) -> Res<Bool> {
        let b = self.holds(e, env, neg, true)?;
        // `holds` has noted already what else is not specified.
        let (f, _) = self.watch(|this| this.fails(e, env))?;
        self.note(f);
        Ok(b)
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
            V::Range(a, b) => V::Range(self.freeze_int(a), self.freeze_int(b)),
            V::Seqs(s) => V::Seqs(self.freeze(s, memo)),
            V::Tuples(ss) => V::Tuples(ss.into_iter().map(|s| self.freeze(s, memo)).collect()),
            V::Records(fs) => V::Records(fs.into_iter().map(|(n, s)| (n, self.freeze(s, memo))).collect()),
            V::Any(ss) => V::Any(ss.into_iter().map(|(s, g)| (self.freeze(s, memo), self.freeze_bool(g))).collect()),
            V::Again(s) => V::Again(self.freeze(s, memo)),
            V::Vague((s, v, cut)) => V::Vague((self.freeze(s, memo), self.freeze_bool(v), cut.into_iter().map(|c| self.freeze_bool(c)).collect())),
            V::Minus(a, b) => V::Minus(self.freeze(a, memo), self.freeze(b, memo)),
            V::Both(a, b) => V::Both(self.freeze(a, memo), self.freeze(b, memo)),
            // `Later` has its own state.
            v @ (V::IntSet | V::NatSet | V::StrSet | V::Where(..) | V::Image(..)) => v,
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

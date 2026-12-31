//! Temporal properties: `[]` (always), `<>` (eventually) and `~>` (leads to).
//!
//! An execution of k steps says something about infinite ones in two cases:
//! - Its last state is the same as an earlier one. Then the steps between them can repeat forever.
//! - It violates the property whatever comes after it, as a state that breaks `[]P` does.
//!
//! Apalache looks only for the first case, and with other formulas: it adds variables for the parts of the property to
//! the spec (`TableauEncoder`). Here, the value of each part in each state is a term over the states of the execution, so
//! nothing has to be guessed. This follows Biere et al., "Linear Encodings of Bounded LTL Model Checking" (2006).
//!
//! What we search for is the *negation* of the property, with all negations moved down to its atoms. So all parts count in
//! one direction only: if more of them are true, there are more violations.

use crate::engine::*;
use crate::ir::*;
use crate::prep::{has_prime, mentions};
use std::collections::HashSet;
use std::rc::Rc;
use z3::ast::Bool;

const ALWAYS: &str = "GLOBALLY";
const EVENTUALLY: &str = "EVENTUALLY";
const LEADS_TO: &str = "LEADS_TO";

/// Does the operator talk about more than one step?
pub fn is_temporal_operator(o: &str) -> bool {
    matches!(
        o,
        ALWAYS | EVENTUALLY | LEADS_TO | "GUARANTEES" | "WEAK_FAIRNESS" | "STRONG_FAIRNESS" | "TEMPORAL_EXISTS" | "TEMPORAL_FORALL"
    )
}

pub fn is_temporal(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => is_temporal_operator(o) || a.iter().any(|x| is_temporal(x)),
        K::Let(ds, b) => is_temporal(b) || ds.iter().any(|d| is_temporal(&d.body)),
        _ => false,
    }
}

/// The negation of a property, or a part of it.
enum F {
    /// About one state or one step. With `true`, its negation.
    Atom(E, bool),
    And(Vec<F>),
    Or(Vec<F>),
    Always(Box<F>),
    Eventually(Box<F>),
    /// `\A x \in S` or `\E x \in S`
    Each { all: bool, x: Rc<str>, set: E, body: Box<F> },
}

/// What an atom says about one state or one step.
struct Part {
    /// It holds, and this does not need any values that the translation does not have (see `Engine::cut`).
    sure: Bool,
    /// It holds, or can hold for some values that the translation does not have (see `Engine::vague`).
    maybe: Bool,
}

/// The same as `F`, for known sets.
enum N {
    Atom {
        body: E,
        env: Env,
        neg: bool,
        /// For each state. If the atom is about a step, the last state has none.
        at: Vec<Part>,
        /// If the atom is about a step: what is enough for it, whatever the next state is (see `already`).
        now: Option<E>,
        /// `now` in the last state.
        last: Option<Part>,
    },
    /// The same in all states.
    Fixed(Bool),
    And(Vec<N>),
    Or(Vec<N>),
    Always(Box<N>),
    Eventually(Box<N>),
}

pub struct Property {
    pub name: String,
    negation: F,
}

/// A property during the search.
pub struct Search {
    pub name: String,
    negation: N,
}

#[derive(Clone, Copy)]
pub enum Which {
    Sure,
    Maybe,
}

impl Property {
    /// `e` is the property after `Prep`, and `vars` are the variables of the spec.
    pub fn new(name: &str, e: &E, vars: &HashSet<Rc<str>>) -> Res<Self> {
        Ok(Property { name: name.into(), negation: build(e, true, &[], vars)? })
    }

    /// Goes through the elements of the sets, for which the constants need their values.
    pub fn open(&self, e: &mut Engine) -> Res<Search> {
        Ok(Search { name: self.name.clone(), negation: open(&self.negation, &None, e)? })
    }
}

/// The definitions that `e` uses, around it. A definition is only a short way to write its body, so in `LET y == x IN []P(y)`,
/// it has another value in each state.
fn close(e: &E, lets: &[Rc<Def>]) -> E {
    let mut used: Vec<Rc<Def>> = vec![];
    for d in lets.iter().rev() {
        let n = HashSet::from([d.name.clone()]);
        if mentions(e, &n) || used.iter().any(|u| mentions(&u.body, &n)) {
            used.push(d.clone());
        }
    }
    used.reverse();
    if used.is_empty() { e.clone() } else { mk(e.ty.clone(), K::Let(used, e.clone())) }
}

/// `e`, or its negation.
fn build(e: &E, neg: bool, lets: &[Rc<Def>], vars: &HashSet<Rc<str>>) -> Res<F> {
    if !is_temporal(e) {
        return Ok(F::Atom(close(e, lets), neg));
    }
    let go = |x: &E, n: bool| build(x, n != neg, lets, vars);
    let one = |x: F, y: F| if neg { F::And(vec![x, y]) } else { F::Or(vec![x, y]) };
    let always = |x: F| if neg { F::Eventually(Box::new(x)) } else { F::Always(Box::new(x)) };
    let eventually = |x: F| if neg { F::Always(Box::new(x)) } else { F::Eventually(Box::new(x)) };
    let (o, a) = match &e.k {
        K::Let(ds, b) if !ds.iter().any(|d| is_temporal(&d.body)) => return build(b, neg, &[lets, ds].concat(), vars),
        K::Op(o, a) => (&**o, &a[..]),
        _ => return unsupported("a temporal operator inside of a value"),
    };
    Ok(match (o, a) {
        (ALWAYS, [x]) => always(go(x, false)?),
        (EVENTUALLY, [x]) => eventually(go(x, false)?),
        (LEADS_TO, [x, y]) => always(one(go(x, true)?, eventually(go(y, false)?))),
        ("NOT", [x]) => go(x, true)?,
        ("AND" | "OR", _) => {
            let parts = a.iter().map(|x| go(x, false)).collect::<Res<_>>()?;
            if (o == "AND") != neg { F::And(parts) } else { F::Or(parts) }
        }
        ("IMPLIES", [x, y]) => one(go(x, true)?, go(y, false)?),
        // Both true or both false, or one of each. Never `x \/ ~x` with two copies of x: a CHOOSE can differ between them.
        ("EQUIV" | "EQ" | "NE", [x, y]) if x.ty == Ty::Bool => {
            let differ = (o == "NE") != neg;
            let pair = |n: bool| Ok(F::And(vec![build(x, n, lets, vars)?, build(y, n != differ, lets, vars)?]));
            F::Or(vec![pair(false)?, pair(true)?])
        }
        // The last case is for a c that is not known yet.
        ("IF_THEN_ELSE", [c, x, y]) => {
            let c = |n: bool| build(c, n, lets, vars);
            F::Or(vec![
                F::And(vec![c(false)?, go(x, false)?]),
                F::And(vec![c(true)?, go(y, false)?]),
                F::And(vec![go(x, false)?, go(y, false)?]),
            ])
        }
        ("EXISTS3" | "FORALL3", [x, s, p]) => {
            let set = close(s, lets);
            if is_temporal(&set) || has_prime(&set) || mentions(&set, vars) {
                return unsupported("a quantifier over a set that depends on the state, with a temporal operator inside");
            }
            let x = x.as_name().expect("the preprocessor makes each bound variable a name").clone();
            F::Each { all: (o == "FORALL3") != neg, x, set, body: Box::new(go(p, false)?) }
        }
        ("WEAK_FAIRNESS" | "STRONG_FAIRNESS", _) => {
            return unsupported(
                "fairness, which is weakFair and strongFair in Quint, and WF_x and SF_x in TLA+. Apalache does not support it either. \
                 For Quint, `quint verify --backend tlc` does",
            )
        }
        _ if is_temporal_operator(o) => return unsupported(format!("the temporal operator {o}")),
        _ => return unsupported(format!("a temporal operator inside of {o}")),
    })
}

/// A condition about one state that is enough for `e`, or for its negation, whatever the next state is. For example,
/// `x < 3 /\ x' > x` is certainly false in a state with x = 3. So this can hold in the last state, which has no step after it.
///
/// The rule: a comparison (or another operator that is not a Boolean one) that reads the next state is not known, even if one
/// could work it out, as for `(IF x < 3 THEN x' ELSE 0) > x`. All Boolean operators and quantifiers around it are looked through.
fn already(e: &E, neg: bool) -> E {
    if !has_prime(e) {
        return if neg { op(Ty::Bool, "NOT", vec![e.clone()]) } else { e.clone() };
    }
    let both = |x: E, y: E| op(Ty::Bool, "AND", vec![x, y]);
    let one = |x: E, y: E| op(Ty::Bool, "OR", vec![x, y]);
    let (o, a) = match &e.k {
        K::Let(ds, b) if !ds.iter().any(|d| has_prime(&d.body)) => {
            return mk(Ty::Bool, K::Let(ds.clone(), already(b, neg)));
        }
        K::Op(o, a) => (&**o, &a[..]),
        _ => return boolean(false),
    };
    match (o, a) {
        ("NOT", [x]) => already(x, !neg),
        ("AND" | "OR", _) => {
            let o = if (o == "AND") != neg { "AND" } else { "OR" };
            op(Ty::Bool, o, a.iter().map(|x| already(x, neg)).collect())
        }
        ("IMPLIES", [x, y]) if neg => both(already(x, false), already(y, true)),
        ("IMPLIES", [x, y]) => one(already(x, true), already(y, false)),
        ("EQUIV" | "EQ" | "NE", [x, y]) if x.ty == Ty::Bool => {
            let differ = (o == "NE") != neg;
            one(both(already(x, false), already(y, differ)), both(already(x, true), already(y, !differ)))
        }
        ("IF_THEN_ELSE", [c, x, y]) => {
            let (x, y) = (already(x, neg), already(y, neg));
            if !has_prime(c) {
                return op(Ty::Bool, o, vec![c.clone(), x, y]);
            }
            let known = one(both(already(c, false), x.clone()), both(already(c, true), y.clone()));
            one(known, both(x, y))
        }
        ("CASE" | "CASE_OTHER", _) => already(&case_as_or(o, a), neg),
        ("EXISTS3" | "FORALL3", [x, s, p]) if !has_prime(s) => {
            let o = if (o == "FORALL3") != neg { "FORALL3" } else { "EXISTS3" };
            op(Ty::Bool, o, vec![x.clone(), s.clone(), already(p, neg)])
        }
        _ => boolean(false),
    }
}

fn open(f: &F, env: &Env, e: &mut Engine) -> Res<N> {
    let mut all = |fs: &[F]| fs.iter().map(|f| open(f, env, e)).collect::<Res<Vec<_>>>();
    Ok(match f {
        F::Atom(body, neg) => {
            let now = has_prime(body).then(|| already(body, *neg));
            N::Atom { body: body.clone(), env: env.clone(), neg: *neg, at: vec![], now, last: None }
        }
        F::And(fs) => N::And(all(fs)?),
        F::Or(fs) => N::Or(all(fs)?),
        F::Always(f) => N::Always(Box::new(open(f, env, e)?)),
        F::Eventually(f) => N::Eventually(Box::new(open(f, env, e)?)),
        F::Each { all, x, set, body } => {
            let cuts = e.cut.len();
            let (elems, vague) = e.watch(|e| {
                let s = e.eval(set, env)?;
                e.elems(s)
            })?;
            if vague.as_bool() != Some(false) || e.cut.len() > cuts {
                return unsupported("a quantifier over a set that TLA+ does not specify, with a temporal operator inside");
            }
            let mut parts = vec![];
            for (c, g) in elems {
                let body = open(body, &bind(env, x, c), e)?;
                parts.push(if *all { N::Or(vec![N::Fixed(not(&g)), body]) } else { N::And(vec![N::Fixed(g), body]) });
            }
            if *all { N::And(parts) } else { N::Or(parts) }
        }
    })
}

impl N {
    /// Translates the atoms for the last state of `path`, and for the step to it.
    fn extend(&mut self, e: &mut Engine, path: &[State]) -> Res<()> {
        match self {
            N::Fixed(_) => (),
            N::And(ns) | N::Or(ns) => ns.iter_mut().try_for_each(|n| n.extend(e, path))?,
            N::Always(n) | N::Eventually(n) => n.extend(e, path)?,
            N::Atom { body, env, neg, at, now, last } => {
                while at.len() + (now.is_some() as usize) < path.len() {
                    let i = at.len();
                    let next = if now.is_some() { path[i + 1].clone() } else { State::new() };
                    at.push(Part::new(e, body, env, *neg, &path[i], next)?);
                }
                if let (Some(now), Some(s)) = (now, path.last()) {
                    *last = Some(Part::new(e, now, env, false, s, State::new())?);
                }
            }
        }
        Ok(())
    }

    /// Is there a part that `found` accepts? It also gets whether the part is inside of `Always` or `Eventually`.
    fn has(&self, inside: bool, found: &impl Fn(&N, bool) -> bool) -> bool {
        found(self, inside)
            || match self {
                N::And(ns) | N::Or(ns) => ns.iter().any(|n| n.has(inside, found)),
                N::Always(n) | N::Eventually(n) => n.has(true, found),
                N::Fixed(_) | N::Atom { .. } => false,
            }
    }

    /// When this holds in each of the states from 0 to `last`, whatever comes after `last`.
    fn before(&self, last: usize, w: Which) -> Vec<Bool> {
        let row = |f: &dyn Fn(usize) -> Bool| (0..=last).map(f).collect();
        match self {
            N::Fixed(b) => vec![b.clone(); last + 1],
            // The step after the last state is not known, only what holds for all of them.
            N::Atom { at, last, .. } => at.iter().chain(last).map(|p| p.get(w)).collect(),
            N::And(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, and),
            N::Or(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, or),
            N::Always(_) => row(&|_| Bool::from_bool(false)),
            N::Eventually(n) => until_end(n.before(last, w), Bool::from_bool(false), |a, b| or([a, b])),
        }
    }

    /// When this holds in each of the states from 0 to n - 1, if state n is the same as state i for the only i for which
    /// `loops[i]` holds. Here, n is the length of `loops`.
    fn with_loop(&self, loops: &[Bool], w: Which) -> Vec<Bool> {
        let n = loops.len();
        // A state is in the loop if the loop starts there or before.
        let mut inside = Bool::from_bool(false);
        let mut inside = loops.iter().map(|l| {
            inside = or([inside.clone(), l.clone()]);
            inside.clone()
        });
        match self {
            N::Fixed(b) => vec![b.clone(); n],
            N::Atom { at, .. } => at[..n].iter().map(|p| p.get(w)).collect(),
            N::And(ns) => columns(ns.iter().map(|x| x.with_loop(loops, w)).collect(), n, and),
            N::Or(ns) => columns(ns.iter().map(|x| x.with_loop(loops, w)).collect(), n, or),
            // From each state, all states of the loop come again after the last one.
            N::Always(x) => {
                let x = x.with_loop(loops, w);
                let again = and(x.iter().map(|x| or([not(&inside.next().unwrap()), x.clone()])).collect::<Vec<_>>());
                until_end(x, again, |a, b| and([a, b]))
            }
            N::Eventually(x) => {
                let x = x.with_loop(loops, w);
                let again = or(x.iter().map(|x| and([inside.next().unwrap(), x.clone()])).collect::<Vec<_>>());
                until_end(x, again, |a, b| or([a, b]))
            }
        }
    }
}

impl Part {
    /// What `body`, or its negation, says about the state `cur` and the step to `next`.
    fn new(e: &mut Engine, body: &E, env: &Env, neg: bool, cur: &State, next: State) -> Res<Part> {
        let old = (std::mem::replace(&mut e.cur, cur.clone()), std::mem::replace(&mut e.next, next));
        let cuts = e.cut.len();
        let r = e.watch(|e| e.holds(body, env, neg, true));
        (e.cur, e.next) = old;
        let whole = and(e.cut.split_off(cuts).iter().map(not));
        let (holds, vague) = r?;
        // The ranges of the atom do not matter where its result is not vague.
        let sure = and([holds.clone(), or([whole, not(&vague)])]);
        Ok(Part { sure, maybe: or([holds, vague]) })
    }

    fn get(&self, w: Which) -> Bool {
        match w {
            Which::Sure => self.sure.clone(),
            Which::Maybe => self.maybe.clone(),
        }
    }
}

/// Joins the rows, place by place.
fn columns(rows: Vec<Vec<Bool>>, len: usize, join: fn(Vec<Bool>) -> Bool) -> Vec<Bool> {
    (0..len).map(|i| join(rows.iter().map(|r| r[i].clone()).collect())).collect()
}

/// Joins each value with all those after it, and with `end`.
fn until_end(mut xs: Vec<Bool>, end: Bool, join: impl Fn(Bool, Bool) -> Bool) -> Vec<Bool> {
    let mut after = end;
    for x in xs.iter_mut().rev() {
        after = join(x.clone(), after);
        *x = after.clone();
    }
    xs
}

impl Search {
    /// Has to be called after each step.
    pub fn extend(&mut self, e: &mut Engine, path: &[State]) -> Res<()> {
        self.negation.extend(e, path)
    }

    /// Does the property say that something happens at some time? Only an infinite execution can violate this.
    pub fn needs_loop(&self) -> bool {
        self.negation.has(false, &|n, _| matches!(n, N::Always(_)))
    }

    /// Can a loop show a violation before `now` shows it? If not, all that a violation needs is in the steps so far.
    pub fn uses_loop(&self) -> bool {
        self.needs_loop() || self.negation.has(false, &|n, inside| inside && matches!(n, N::Eventually(_)))
    }

    /// The property is violated in `last` steps, whatever comes after them.
    pub fn now(&self, last: usize, w: Which) -> Bool {
        self.negation.before(last, w).swap_remove(0)
    }

    /// The property is violated if the execution goes back to the state i for which `loops[i]` holds.
    pub fn forever(&self, loops: &[Bool], w: Which) -> Bool {
        self.negation.with_loop(loops, w).swap_remove(0)
    }
}

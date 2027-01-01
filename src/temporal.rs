//! Temporal properties: `[]` (always), `<>` (eventually) and `~>` (leads to).
//!
//! An execution of k steps says something about infinite ones in two cases:
//! - Its last state is the same as an earlier one. Then the steps between them can repeat forever.
//! - It violates the property whatever comes after it, as a state that breaks `[]P` does.
//!
//! If no execution goes back to an earlier state, and what comes later could still violate the property, nothing is known about
//! an `<>P`. Then the result is not "no error" (see `Search::open`).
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
use crate::trans::T;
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
    /// About one state or one step
    Atom {
        body: E,
        neg: bool,
        /// It reads no variable, so it says the same about all states.
        constant: bool,
    },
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
        constant: bool,
        /// For each state. If the atom is about a step, the last state has none.
        at: Vec<Part>,
        /// If the atom is about a step: what is enough for it, whatever the next state is (see `already`).
        now: Option<E>,
        /// `now` in the last state.
        last: Option<Part>,
        /// The atom in the last state, with each of the next states that were tried so far (see `N::try_next`).
        tried: Vec<Part>,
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
    /// Holds or can hold, if the next state after the last one is the one of this number (see `Search::undecided`).
    Next(usize),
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

/// Does `e` read one of these variables, or the next state? A definition that is not used does not count.
fn reads_state(e: &E, vars: &HashSet<Rc<str>>) -> bool {
    match &e.k {
        K::Name(n) => vars.contains(n),
        K::Let(ds, b) => {
            let mut vars = vars.clone();
            for d in ds {
                if reads_state(&d.body, &vars) {
                    vars.insert(d.name.clone());
                }
            }
            reads_state(b, &vars)
        }
        K::Op(o, a) => matches!(&**o, "PRIME" | "UNCHANGED" | "STUTTER" | "NO_STUTTER") || a.iter().any(|x| reads_state(x, vars)),
        _ => false,
    }
}

/// `e`, or its negation.
fn build(e: &E, neg: bool, lets: &[Rc<Def>], vars: &HashSet<Rc<str>>) -> Res<F> {
    if !is_temporal(e) {
        let body = close(e, lets);
        let constant = !reads_state(&body, vars);
        return Ok(F::Atom { body, neg, constant });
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
/// It need not find all such conditions, but may never claim one that some next state contradicts. An operator that reads the next
/// state and is not listed here is not known, as in `(IF x < 3 THEN x' ELSE 0) > x`. `Search::undecided` finds what is left.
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
        ("CASE", _) => already(&case_as_or(o, a), neg),
        // Whatever the guards are, one of the arms counts.
        ("CASE_OTHER", _) => {
            let arms = std::iter::once(&a[0]).chain(a[1..].chunks(2).map(|p| &p[1]));
            one(already(&case_as_or(o, a), neg), op(Ty::Bool, "AND", arms.map(|x| already(x, neg)).collect()))
        }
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
        F::Atom { body, neg, constant } => {
            let now = has_prime(body).then(|| already(body, *neg));
            N::Atom { body: body.clone(), env: env.clone(), neg: *neg, constant: *constant, at: vec![], now, last: None, tried: vec![] }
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
            N::Atom { body, env, neg, at, now, last, tried, .. } => {
                tried.clear();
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

    /// Translates the atoms about a step for the last state of `path`, as if `next` came after it.
    fn try_next(&mut self, e: &mut Engine, last: &State, next: &State) -> Res<()> {
        match self {
            N::Fixed(_) => (),
            N::And(ns) | N::Or(ns) => ns.iter_mut().try_for_each(|n| n.try_next(e, last, next))?,
            N::Always(n) | N::Eventually(n) => n.try_next(e, last, next)?,
            N::Atom { body, env, neg, now, tried, .. } => {
                if now.is_some() {
                    tried.push(Part::new(e, body, env, *neg, last, next.clone())?);
                }
            }
        }
        Ok(())
    }

    /// Next states for which this may be false, so that the property holds.
    fn ways_out(&self, e: &mut Engine) -> Vec<State> {
        match self {
            N::Fixed(_) => vec![State::new()],
            N::Or(ns) => ns.iter().fold(vec![State::new()], |r, n| cross(r, n.ways_out(e))),
            N::And(ns) => ns.iter().flat_map(|n| n.ways_out(e)).take(MOST).collect(),
            N::Always(n) | N::Eventually(n) => n.ways_out(e),
            // The atom holds where `body` is not `neg`.
            N::Atom { body, env, neg, .. } => ways(body, *neg, env, e),
        }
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

    /// Does this say the same about all states, so that it does not matter what comes after the last one?
    fn constant(&self) -> bool {
        match self {
            N::Fixed(_) => true,
            N::Atom { constant, .. } => *constant,
            // One part can be enough, as for an element that is not in the set of a quantifier.
            N::And(ns) | N::Or(ns) => {
                let enough = Some(matches!(self, N::Or(_)));
                ns.iter().all(|n| n.constant()) || ns.iter().any(|n| matches!(n, N::Fixed(b) if b.as_bool() == enough))
            }
            N::Always(n) | N::Eventually(n) => n.constant(),
        }
    }

    /// When each of the states from 0 to `last` leaves this open. `later` says whether that counts which only what comes after `last`
    /// can bring about:
    /// - Outside of an `Always`, it does not. This is a part of an `[]P` that has not been violated so far, and up to some number of steps,
    ///   we can never say more about `[]P`.
    /// - Inside of one, it does. There, something has to happen for `<>P`, and nothing so far says that it will.
    fn pending(&self, last: usize, later: bool) -> Vec<Bool> {
        let b = Bool::from_bool;
        match self {
            N::Fixed(b) => vec![b.clone(); last + 1],
            N::Atom { at, last: end, .. } => {
                // The last state may already be enough for an atom about the step after it.
                let end = end.iter().map(|p| if later { b(true) } else { p.get(Which::Maybe) });
                at.iter().map(|p| p.get(Which::Maybe)).chain(end).collect()
            }
            N::And(ns) => columns(ns.iter().map(|n| n.pending(last, later)).collect(), last + 1, and),
            N::Or(ns) => columns(ns.iter().map(|n| n.pending(last, later)).collect(), last + 1, or),
            N::Always(n) => until_end(n.pending(last, true), b(true), |a, b| and([a, b])),
            N::Eventually(n) if later && !n.constant() => vec![b(true); last + 1],
            N::Eventually(n) => until_end(n.pending(last, later), b(false), |a, b| or([a, b])),
        }
    }

    /// When this holds in each of the states from 0 to `last`, whatever comes after `last`.
    fn before(&self, last: usize, w: Which) -> Vec<Bool> {
        match self {
            N::Fixed(b) => vec![b.clone(); last + 1],
            // The step after the last state is not known, only what holds for all of them.
            N::Atom { at, last, tried, .. } => {
                let end = if let Which::Next(i) = w { tried.get(i) } else { last.as_ref() };
                at.iter().chain(end).map(|p| p.get(w)).collect()
            }
            N::And(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, and),
            N::Or(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, or),
            N::Always(n) if n.constant() => n.before(last, w),
            N::Always(_) => vec![Bool::from_bool(false); last + 1],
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
            Which::Maybe | Which::Next(_) => self.maybe.clone(),
        }
    }
}

/// Not more next states than this are tried.
const MOST: usize = 24;

/// Each of `a` together with each of `b`. If both have a value for a variable, that of `a` stays.
fn cross(a: Vec<State>, b: Vec<State>) -> Vec<State> {
    let join = |x: &State, y: &State| y.iter().chain(x).map(|(n, v)| (n.clone(), *v)).collect();
    a.iter().flat_map(|x| b.iter().map(move |y| join(x, y))).take(MOST).collect()
}

/// Values of some variables in the next state that may make `e` equal to `want`. This is only a guess, so that no harm is done
/// if it is wrong or misses some: each of them is tried. While this runs, the next state is the same as the current one.
fn ways(e: &E, want: bool, env: &Env, g: &mut Engine) -> Vec<State> {
    let none = || vec![State::new()];
    if !has_prime(e) {
        return none();
    }
    let (o, a) = match &e.k {
        K::Let(ds, b) => return ways(b, want, &bind_defs(env, ds), g),
        K::Op(o, a) => (&**o, &a[..]),
        _ => return none(),
    };
    let either = |x: Vec<State>, y: Vec<State>| x.into_iter().chain(y).take(MOST).collect::<Vec<_>>();
    match (o, a) {
        ("NOT", [x]) => ways(x, !want, env, g),
        ("AND" | "OR", _) if (o == "AND") == want => a.iter().fold(none(), |r, x| cross(r, ways(x, want, env, g))),
        ("AND" | "OR", _) => a.iter().flat_map(|x| ways(x, want, env, g)).take(MOST).collect(),
        ("IMPLIES", [x, y]) => {
            let (x, y) = (ways(x, !want, env, g), ways(y, want, env, g));
            if want { either(x, y) } else { cross(x, y) }
        }
        ("EQUIV" | "EQ" | "NE", [x, y]) if x.ty == Ty::Bool && !is_next(x) && !is_next(y) => {
            let same = (o != "NE") == want;
            let mut pair = |b: bool| cross(ways(x, b, env, g), ways(y, b == same, env, g));
            either(pair(true), pair(false))
        }
        ("IF_THEN_ELSE", [c, x, y]) => {
            let x = cross(ways(c, true, env, g), ways(x, want, env, g));
            either(x, cross(ways(c, false, env, g), ways(y, want, env, g)))
        }
        ("CASE" | "CASE_OTHER", _) => ways(&case_as_or(o, a), want, env, g),
        ("EXISTS3" | "FORALL3", [x, s, p]) => {
            let mut elems = some_elems(s, env, g);
            if has_prime(s) {
                // The next state can have others in this set, as in `\E y \in s': s' = s \union {y}`.
                elems.extend(guess(g, |g| g.anything(&x.ty)));
            }
            let x = x.as_name().expect("the preprocessor makes each bound variable a name");
            let r: Vec<State> = elems.into_iter().flat_map(|c| ways(p, want, &bind(env, x, c), g)).take(MOST).collect();
            if has_prime(s) { either(steps(s, env, g), r) } else { r }
        }
        _ => {
            let mut r = none();
            for (x, y) in a.first().zip(a.get(1)).into_iter().flat_map(|(x, y)| [(x, y), (y, x)]) {
                let Some(n) = next_name(x) else { continue };
                let mut try_all = |vs: Vec<Id>| r.extend(vs.into_iter().map(|v| State::from([(n.clone(), v)])));
                if o == "SET_IN" {
                    try_all(some_elems(y, env, g));
                } else if x.ty == y.ty {
                    try_all(guess(g, |g| Ok(vec![g.eval(y, env)?])).unwrap_or_default());
                    if x.ty == Ty::Int {
                        try_all(near(y, env, g));
                    } else if x.ty == Ty::Bool {
                        try_all(booleans(env, g));
                    }
                }
            }
            r.extend(steps(e, env, g));
            r.truncate(MOST);
            r
        }
    }
}

/// Next states that a step can lead to, whether or not its conditions hold. `next` has the variables that have a value so far.
fn results(t: &T, env: &Env, next: State, last: &State, g: &mut Engine) -> Vec<State> {
    let with = |name: &Rc<str>, vs: Vec<Id>| vs.into_iter().map(|v| next.iter().map(|(n, v)| (n.clone(), *v)).chain([(name.clone(), v)]).collect()).collect();
    // A later part of the step can read what an earlier one gives.
    g.next = last.iter().chain(&next).map(|(n, v)| (n.clone(), *v)).collect();
    match t {
        T::Cond(_) => vec![next],
        T::Assign(n, e) => with(n, guess(g, |g| Ok(vec![g.eval(e, env)?])).unwrap_or_default()),
        T::AssignIn(n, s) => with(n, some_elems(s, env, g)),
        T::And(ts) => ts.iter().fold(vec![next], |r, t| r.into_iter().flat_map(|n| results(t, env, n, last, g)).take(MOST).collect()),
        T::Exists(x, s, t) => {
            some_elems(s, env, g).into_iter().flat_map(|c| results(t, &bind(env, x, c), next.clone(), last, g)).take(MOST).collect()
        }
        T::Let(ds, t) => results(t, &bind_defs(env, ds), next, last, g),
    }
}

/// Some values that can be in a set, whether or not they are in this one
fn some_elems(s: &E, env: &Env, g: &mut Engine) -> Vec<Id> {
    let elems = guess(g, |g| g.eval(s, env).and_then(|s| g.elems(s))).unwrap_or_default();
    elems.into_iter().take(MOST).map(|x| x.0).collect()
}

fn next_name(e: &E) -> Option<&Rc<str>> {
    e.as_op().filter(|(o, _)| *o == "PRIME").and_then(|(_, a)| a[0].as_name())
}
fn is_next(e: &E) -> bool {
    next_name(e).is_some()
}

/// The variables that have a prime in `e`
fn read_next(e: &E, out: &mut Vec<E>) {
    match &e.k {
        K::Op(o, a) if &**o == "PRIME" => out.push(a[0].clone()),
        K::Op(_, a) => a.iter().for_each(|x| read_next(x, out)),
        K::Let(ds, b) => {
            ds.iter().for_each(|d| read_next(&d.body, out));
            read_next(b, out);
        }
        _ => (),
    }
}

/// One more or less than now, for each number that has a prime in `e`, and both values of each Boolean
fn steps(e: &E, env: &Env, g: &mut Engine) -> Vec<State> {
    let mut names = vec![];
    read_next(e, &mut names);
    let mut r = vec![];
    for v in &names {
        let values = match v.ty {
            Ty::Int => near(v, env, g),
            Ty::Bool => booleans(env, g),
            _ => continue,
        };
        r.extend(values.into_iter().map(|c| State::from([(v.as_name().unwrap().clone(), c)])));
    }
    r
}

fn booleans(env: &Env, g: &mut Engine) -> Vec<Id> {
    [true, false].iter().filter_map(|b| guess(g, |g| g.eval(&boolean(*b), env))).collect()
}

/// e + 1 and e - 1
fn near(e: &E, env: &Env, g: &mut Engine) -> Vec<Id> {
    let one = mk(Ty::Int, K::Int("1".into()));
    let by = |o: &str| op(Ty::Int, o, vec![e.clone(), one.clone()]);
    [by("PLUS"), by("MINUS")].iter().filter_map(|e| guess(g, |g| g.eval(e, env))).collect()
}

/// A value to try. So it does not matter if it is not specified, or if there is none.
fn guess<T>(g: &mut Engine, f: impl FnOnce(&mut Engine) -> Res<T>) -> Option<T> {
    let cuts = g.cut.len();
    let r = g.watch(f);
    g.cut.truncate(cuts);
    r.ok().map(|x| x.0)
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
        self.negation.has(false, &|n, _| matches!(n, N::Always(x) if !x.constant()))
    }

    /// Can a loop show a violation before `now` shows it? If not, all that a violation needs is in the steps so far.
    pub fn uses_loop(&self) -> bool {
        self.needs_loop() || self.negation.has(false, &|n, inside| inside && matches!(n, N::Eventually(_)))
    }

    /// Does something still have to happen after `last` steps, as for an `<>P` without P so far? Only a loop could show that it never does.
    pub fn open(&self, last: usize) -> Bool {
        self.negation.pending(last, false).swap_remove(0)
    }

    /// The property is violated in `last` steps, whatever comes after them.
    pub fn now(&self, last: usize, w: Which) -> Bool {
        self.negation.before(last, w).swap_remove(0)
    }

    /// The first `last` steps may violate the property whatever the next state is, although `now` does not show it.
    ///
    /// If they do, then with each single next state as well. So this tries some next states, and only where the property is
    /// violated with all of them, it is not decided. More of them mean fewer refusals, and never a missed violation.
    /// Most properties are about what the steps of the spec do. So its own steps are tried, too, even where they are not possible.
    pub fn undecided(&mut self, e: &mut Engine, path: &[State], steps: &[T]) -> Res<Bool> {
        let no = Bool::from_bool(false);
        if !self.negation.has(false, &|n, _| matches!(n, N::Atom { now: Some(_), .. })) {
            return Ok(no);
        }
        let last = path.last().expect("there is a state");
        // The other states of the execution are likely to be possible values, too.
        let mut tries = vec![last.clone()];
        let old = (std::mem::replace(&mut e.cur, last.clone()), std::mem::replace(&mut e.next, last.clone()));
        let mut ways = self.negation.ways_out(e);
        ways.extend(steps.iter().take(MOST).flat_map(|t| results(t, &None, State::new(), last, e)).take(2 * MOST));
        (e.cur, e.next) = old;
        for w in ways {
            let next: State = last.iter().chain(&w).map(|(n, v)| (n.clone(), *v)).collect();
            if !tries.contains(&next) {
                tries.push(next);
            }
        }
        tries.extend(path[..path.len() - 1].iter().rev().take(2).cloned());
        let mut all = vec![];
        for (i, next) in tries.iter().enumerate() {
            self.negation.try_next(e, last, next)?;
            let b = self.negation.before(path.len() - 1, Which::Next(i)).swap_remove(0);
            if b.as_bool() == Some(false) {
                return Ok(no);
            }
            all.push(b);
        }
        Ok(and(all))
    }

    /// The property is violated if the execution goes back to the state i for which `loops[i]` holds.
    pub fn forever(&self, loops: &[Bool], w: Which) -> Bool {
        self.negation.with_loop(loops, w).swap_remove(0)
    }
}

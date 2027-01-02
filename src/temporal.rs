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
//! A condition about a step is only allowed in `[][A]_v` and `<><<A>>_v`, as in TLA+. A step that changes nothing always fits the first
//! one, and never the second. So the answer is the same whether or not such steps come in between, and the last state, which has no
//! step after it here, never decides one of them.
//!
//! What we search for is the *negation* of the property, with all negations moved down to its atoms. So all parts count in
//! one direction only: if more of them are true, there are more violations.

use crate::engine::*;
use crate::ir::*;
use crate::prep::{ANY, has_prime, mentions, KEEP_OR, MUST_CHANGE};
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
        /// It is about a step.
        step: bool,
    },
    And(Vec<F>),
    Or(Vec<F>),
    Always(Box<F>),
    Eventually(Box<F>),
    /// `\A x \in S` or `\E x \in S`
    Each { all: bool, x: Rc<str>, set: E, body: Box<F> },
    /// Says something that follows from other parts. So it does not count where an `assert` is evaluated.
    Copy(Box<F>),
}

/// What an atom says about one state or one step.
struct Part {
    /// It holds, and this does not need any values that the translation does not have (see `Doubt::unreal`).
    sure: Bool,
    /// It holds, or can hold for some values that the translation does not have (see `Engine::vague`).
    maybe: Bool,
    /// The same for its negation. Only if the property has an `assert`.
    maybe_not: Bool,
    /// An `assert` in it fails, or can fail for such a value.
    fails: Bool,
}

/// The same as `F`, for known sets.
enum N {
    Atom {
        body: E,
        env: Env,
        neg: bool,
        constant: bool,
        step: bool,
        /// For each state. If the atom is about a step, the last state has none.
        at: Vec<Part>,
    },
    /// The same in all states.
    Fixed(Bool),
    And(Vec<N>),
    Or(Vec<N>),
    Always(Box<N>),
    Eventually(Box<N>),
    Copy(Box<N>),
}

pub struct Property {
    pub name: String,
    negation: F,
}

/// A property during the search.
pub struct Search {
    pub name: String,
    negation: N,
    asserts: bool,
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
        let negation = open(&self.negation, &None, e)?;
        let asserts = negation.has(false, &|n, _| matches!(n, N::Atom { body, .. } if e.may_assert(body)));
        Ok(Search { name: self.name.clone(), negation, asserts })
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

/// Does `e` read one of these variables? A definition that is not used does not count.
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
        K::Op(_, a) => a.iter().any(|x| reads_state(x, vars)),
        _ => false,
    }
}

/// The action in `[A]_v` or `<A>_v`, together with what the brackets say. `form` is which of them.
fn bracket(e: &E, form: &str) -> Option<E> {
    match &e.k {
        K::Op(o, a) if &**o == form => Some(a[0].clone()),
        K::Let(ds, b) => Some(mk(e.ty.clone(), K::Let(ds.clone(), bracket(b, form)?))),
        _ => None,
    }
}

/// `e`, or its negation.
fn build(e: &E, neg: bool, lets: &[Rc<Def>], vars: &HashSet<Rc<str>>) -> Res<F> {
    if !is_temporal(e) {
        let body = close(e, lets);
        if has_prime(&body) {
            return unsupported(
                "a condition about a step, such as next(x), in another place than always(A.orKeep(e)) or eventually(A.mustChange(e)) \
                 (in TLA+: [][A]_e or <><<A>>_e). Its result could depend on steps that change nothing, so TLA+ does not allow it. \
                 Write always((next(x) > x).orKeep(x)), or always((c implies A).orKeep(e)) with a guard c",
            );
        }
        let constant = !reads_state(&body, vars);
        return Ok(F::Atom { body, neg, constant, step: false });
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
    let part = |x: &E, form: &str| match bracket(x, form) {
        Some(a) if !is_temporal(&a) => Ok(F::Atom { body: close(&a, lets), neg, constant: false, step: true }),
        _ => go(x, false),
    };
    Ok(match (o, a) {
        (ALWAYS, [x]) => always(part(x, KEEP_OR)?),
        (EVENTUALLY, [x]) => eventually(part(x, MUST_CHANGE)?),
        (LEADS_TO, [x, y]) => always(one(go(x, true)?, eventually(go(y, false)?))),
        ("NOT", [x]) => go(x, true)?,
        ("AND" | "OR" | ANY, _) => {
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
                F::Copy(Box::new(F::And(vec![go(x, false)?, go(y, false)?]))),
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

fn open(f: &F, env: &Env, e: &mut Engine) -> Res<N> {
    let mut all = |fs: &[F]| fs.iter().map(|f| open(f, env, e)).collect::<Res<Vec<_>>>();
    Ok(match f {
        F::Atom { body, neg, constant, step } => {
            N::Atom { body: body.clone(), env: env.clone(), neg: *neg, constant: *constant, step: *step, at: vec![] }
        }
        F::And(fs) => N::And(all(fs)?),
        F::Or(fs) => N::Or(all(fs)?),
        F::Always(f) => N::Always(Box::new(open(f, env, e)?)),
        F::Eventually(f) => N::Eventually(Box::new(open(f, env, e)?)),
        F::Copy(f) => N::Copy(Box::new(open(f, env, e)?)),
        F::Each { all, x, set, body } => {
            let (elems, doubt) = e.watch(|e| {
                let s = e.eval(set, env)?;
                e.elems(s)
            })?.apart();
            if !doubt.is_none() {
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
    fn extend(&mut self, e: &mut Engine, path: &[State], asserts: bool) -> Res<()> {
        match self {
            N::Fixed(_) => (),
            N::And(ns) | N::Or(ns) => ns.iter_mut().try_for_each(|n| n.extend(e, path, asserts))?,
            N::Always(n) | N::Eventually(n) | N::Copy(n) => n.extend(e, path, asserts)?,
            N::Atom { body, env, neg, step, at, .. } => {
                while at.len() + (*step as usize) < path.len() {
                    let i = at.len();
                    let next = if *step { path[i + 1].clone() } else { State::new() };
                    at.push(Part::new(e, body, env, *neg, &path[i], next, asserts)?);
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
                N::Copy(n) => n.has(inside, found),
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
            N::Always(n) | N::Eventually(n) | N::Copy(n) => n.constant(),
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
            // Inside of an `Always`, the step after the last state is still missing. Outside, it may change nothing.
            N::Atom { at, step, .. } => at.iter().map(|p| p.get(Which::Maybe)).chain(step.then(|| b(later))).collect(),
            N::And(ns) => columns(ns.iter().map(|n| n.pending(last, later)).collect(), last + 1, and),
            N::Or(ns) => columns(ns.iter().map(|n| n.pending(last, later)).collect(), last + 1, or),
            N::Always(n) => until_end(n.pending(last, true), b(true), |a, b| and([a, b])),
            N::Eventually(n) if later && !n.constant() => vec![b(true); last + 1],
            N::Eventually(n) => until_end(n.pending(last, later), b(false), |a, b| or([a, b])),
            N::Copy(n) => n.pending(last, later),
        }
    }

    /// When an `assert` fails if this is evaluated in each of the states from 0 to `last`, in the order of its parts. What a part says
    /// about other states is not known then, so the next one counts.
    fn fails(&self, last: usize) -> Vec<Bool> {
        let b = Bool::from_bool;
        match self {
            N::Fixed(_) | N::Copy(_) => vec![b(false); last + 1],
            N::Atom { at, step, .. } => at.iter().map(|p| p.fails.clone()).chain(step.then(|| b(false))).collect(),
            N::And(ns) | N::Or(ns) => {
                let conj = matches!(self, N::And(_));
                let (mut all, mut before) = (vec![b(false); last + 1], vec![b(true); last + 1]);
                for n in ns {
                    for (i, f) in n.fails(last).into_iter().enumerate() {
                        all[i] = or([all[i].clone(), and([before[i].clone(), f])]);
                        let go_on = match n {
                            N::Fixed(x) => if conj { x.clone() } else { not(x) },
                            N::Atom { at, .. } => at.get(i).map_or(b(true), |p| if conj { p.maybe.clone() } else { p.maybe_not.clone() }),
                            _ => continue,
                        };
                        before[i] = and([before[i].clone(), go_on]);
                    }
                }
                all
            }
            N::Always(n) | N::Eventually(n) => until_end(n.fails(last), b(false), |x, y| or([x, y])),
        }
    }

    /// When this holds in each of the states from 0 to `last`, whatever comes after `last`.
    fn before(&self, last: usize, w: Which) -> Vec<Bool> {
        match self {
            N::Fixed(b) => vec![b.clone(); last + 1],
            // The step after the last state is not known. It may change nothing, and that violates no property.
            N::Atom { at, step, .. } => at.iter().map(|p| p.get(w)).chain(step.then(|| Bool::from_bool(false))).collect(),
            N::And(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, and),
            N::Or(ns) => columns(ns.iter().map(|n| n.before(last, w)).collect(), last + 1, or),
            N::Always(n) if n.constant() => n.before(last, w),
            N::Always(_) => vec![Bool::from_bool(false); last + 1],
            N::Eventually(n) => until_end(n.before(last, w), Bool::from_bool(false), |a, b| or([a, b])),
            N::Copy(n) => n.before(last, w),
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
            N::Copy(x) => x.with_loop(loops, w),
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

/// With this many, the question takes some seconds for each step.
const MOST_CHOICES: usize = 50_000;

/// Can `body` be false in the state `cur`? It is about this state only.
///
/// A quantifier goes through all elements here, and not only through one that the solver chooses. So there is a limit for all of them.
pub fn can_fail(e: &mut Engine, body: &E, cur: &State) -> Res<Bool> {
    e.budget = Some(MOST_CHOICES * CHOICE);
    let r = Part::new(e, body, &None, true, cur, State::new(), false);
    e.budget = None;
    Ok(r?.maybe)
}

impl Part {
    /// What `body`, or its negation, says about the state `cur` and the step to `next`.
    fn new(e: &mut Engine, body: &E, env: &Env, neg: bool, cur: &State, next: State, asserts: bool) -> Res<Part> {
        let old = (std::mem::replace(&mut e.cur, cur.clone()), std::mem::replace(&mut e.next, next));
        let mut part = || {
            let (holds, fails) = (e.watch(|e| e.holds(body, env, neg, true))?, e.fails(body, env)?.maybe());
            let maybe_not = if asserts { e.watch(|e| e.holds(body, env, !neg, true))?.maybe() } else { Bool::from_bool(true) };
            Ok(Part { sure: holds.really(), maybe: or([holds.maybe(), fails.clone()]), maybe_not, fails })
        };
        let r = part();
        (e.cur, e.next) = old;
        r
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
        self.negation.extend(e, path, self.asserts)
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

    /// An `assert` fails in one of the states so far, or can fail for a value that TLA+ does not specify.
    pub fn fails(&self, last: usize) -> Bool {
        self.negation.fails(last).swap_remove(0)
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

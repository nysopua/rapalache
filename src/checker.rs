//! Bounded model checking: unrolls the transitions step by step, and asks Z3 after each step for a state that
//! violates an invariant. This follows SeqModelChecker and TransitionExecutorImpl of Apalache.

use crate::engine::*;
use crate::ir::*;
use crate::prep::{has_gen, has_prime, Prep};
use crate::temporal::{can_fail, is_temporal, Property, Search, Which};
use crate::trans::{possible, transitions, T};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use z3::ast::{Bool, Int};
use z3::{Model, Params, SatResult, Solver};

#[derive(Clone)]
pub struct Options {
    pub init: String,
    pub next: String,
    pub inv: Vec<String>,
    /// Temporal properties
    pub temporal: Vec<String>,
    /// Definitions to search for a state where one of them holds. Then nothing else is checked, so `inv` and `temporal` have to be empty.
    pub observe: Vec<String>,
    /// Shows `inv` for executions of any length, with the help of this invariant. Then `length` does not matter.
    pub inductive: Option<String>,
    pub cinit: Option<String>,
    pub length: usize,
    pub deadlock: bool,
    /// For each query to Z3, in seconds. 0 means no limit.
    pub timeout: u32,
    /// Goes on after a violation of an invariant, until there are this many. Needs `view`.
    pub max_error: usize,
    /// Two counterexamples are different if this expression has another value in one of their states.
    pub view: Option<String>,
    /// Instead of all executions, only looks at those of some random sequences of transitions.
    pub simulate: Option<Simulate>,
    pub quiet: bool,
}

#[derive(Clone, Copy)]
pub struct Simulate {
    /// How many sequences of transitions
    pub runs: usize,
    pub seed: u64,
}

pub enum Outcome {
    /// No error in any execution of up to `length` steps.
    NoError,
    /// Like NoError, but no execution has `length` steps. The number is that of the longest one.
    TooShort(usize),
    /// `Options::inductive` is an inductive invariant, and implies all of `inv`. So they hold in any number of steps.
    Inductive,
    /// The text says what is violated.
    Violation(Trace, String),
    /// Only with `Options::max_error`: what is violated, and why there can be more, if the search was not complete.
    Violations(Vec<(Trace, String)>, Option<String>),
    Deadlock(Trace),
    /// The last state satisfies the definition with this place in `Options::observe`. If no execution of up to `length` steps
    /// has such a state, the outcome is `NoError` or `TooShort`.
    Observed(Trace, usize),
    /// Z3 gave up, so there may be an error.
    Unknown(String),
}

pub struct Trace {
    pub vars: Vec<Rc<str>>,
    pub consts: Vec<Rc<str>>,
    pub states: Vec<HashMap<Rc<str>, Value>>,
    /// The last state is the same as this earlier one, and the steps between them repeat forever.
    pub back_to: Option<usize>,
}

/// A value in a counterexample.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Int(String),
    Str(String),
    Tup(Vec<Value>),
    Rec(Vec<(String, Value)>),
    Set(Vec<Value>),
    Seq(Vec<Value>),
    Fun(Vec<(Value, Value)>),
    Variant(String, Box<Value>),
    /// Infinite sets.
    Name(&'static str),
}

/// The mistake in a spec whose ASSUMEs are false
pub const NO_CONSTANTS: &str = "no values of the constants satisfy the ASSUMEs";
/// How a violation starts that is not one of a property.
const ASSERT_FAILS: &str = "an assert fails";

#[derive(Default)]
struct Mistakes {
    failed: Vec<Bool>,
    vague: Vec<Bool>,
}

impl Mistakes {
    /// How many there are so far
    fn count(&self) -> (usize, usize) {
        (self.failed.len(), self.vague.len())
    }
    /// Those after the first ones only matter if the parts before them hold. What fails has to be real, so `real` says when they really do.
    fn only_if(&mut self, (f, v): (usize, usize), before: &[Bool], real: &[Bool]) {
        for (xs, before) in [(&mut self.failed[f..], real), (&mut self.vague[v..], before)] {
            xs.iter_mut().for_each(|x| *x = and(before.iter().cloned().chain([x.clone()])));
        }
    }
}

#[derive(Default)]
struct Ways {
    now: Rounding,
    others: HashSet<Rounding>,
}

/// A module, how its `/` and `%` round, and which other ways could give another result
struct Spec<'a> {
    module: &'a Module,
    ways: &'a RefCell<Ways>,
}

struct Run<'a> {
    opt: &'a Options,
    /// The invariants are known to hold in the first state, because `init` is one of them.
    assumed: bool,
    e: Engine,
    solver: Solver,
    path: Vec<State>,
    vars: Vec<Rc<str>>,
    consts: Vec<Rc<str>>,
    /// Where the states depend on a value of which only a part is translated (see `Engine::note`), and where an invariant does.
    vague_states: Option<String>,
    /// When the states so far are not possible, see `Doubt::unreal`
    unreal: Vec<Bool>,
    vague_inv: Option<String>,
    /// This temporal property says that something happens at some time, no execution of up to `length` steps comes back to one
    /// of its states, and in one of them it is still open whether it happens. So nothing could show a violation.
    no_loop: Option<String>,
    /// There is a loop, but maybe only with a value that TLA+ does not specify. `no_loop` and `way_back` say what follows if so.
    vague_loop: bool,
    /// Is there an execution that comes back to an earlier state? Only known to be false after `find_open`.
    way_back: bool,
    /// See `check_once`.
    ends: bool,
    /// For a transition with an `assert`, which comes from Quint: when it fails, and when a part that is evaluated needs something
    /// that is not specified. Then `quint run` stops, even if a later part makes the transition impossible.
    mistakes: Option<Mistakes>,
    /// During a question about loops: when the last state is the same as each of the earlier ones.
    loops: Vec<Bool>,
    /// Only to find more than one violation. Each state has the value of this expression as `VIEW`.
    view: Option<E>,
    found: Vec<(Trace, String)>,
    /// The value of `view` in each state of a violation
    seen: Vec<Vec<Value>>,
    /// Only for a simulation: for the choice of one transition in each step
    random: Option<Random>,
    /// Was a transition of this step left out, because Z3 gave up?
    skipped: bool,
    /// The same for any step
    left_out: bool,
}

/// Random numbers that are the same for the same seed (splitmix64)
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }

    fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, (self.next() % (i as u64 + 1)) as usize);
        }
    }
}

const VIEW: &str = "rapalache!View";

/// An invariant, split into its conjuncts, with the variables that it reads.
struct Inv {
    name: String,
    body: E,
    vars: HashSet<Rc<str>>,
    action: bool,
    /// It is the negation of this observation.
    observes: Option<usize>,
    /// For a trace invariant: its parameter, and the fields of the records, which are the variables
    trace: Option<(Rc<str>, Vec<Rc<str>>)>,
}

struct Enabled {
    cond: Bool,
    next: State,
}

enum Query {
    Yes(Box<Trace>),
    No,
    Unknown(String),
}

/// Checks the spec for each way to round that can change a value in it. Then "no error" holds for all of them.
pub fn check(m: &Module, opt: &Options) -> Res<Outcome> {
    let ways = RefCell::default();
    let spec = Spec { module: m, ways: &ways };
    let first = match check_one(&spec, opt) {
        Err(Error::Input(e)) if !ways.borrow().others.is_empty() => {
            return input(format!("{e}\nMaybe this is about / or % with a negative number, which not all checkers round as Apalache does"));
        }
        r => r?,
    };
    if matches!(first, Outcome::Violation(..) | Outcome::Violations(..) | Outcome::Deadlock(_) | Outcome::Unknown(_)) {
        if !ways.borrow().others.is_empty() && !matches!(first, Outcome::Unknown(_)) {
            eprintln!("Maybe not every checker finds this. The spec has / or % with a negative number, which they round differently");
        }
        return Ok(first);
    }
    let mut left = vec![
        (Rounding::ToZero, "quint run, -7 / 2 is -3"),
        (Rounding::Down, "TLC, -7 / 2 and 7 / -2 are -4"),
    ];
    // Each of them can also reach divisions that the earlier ones did not.
    while let Some(i) = left.iter().position(|x| ways.borrow().others.contains(&x.0)) {
        let (way, name) = left.remove(i);
        if !opt.quiet {
            println!("Once more, because of / or % with a negative number. In {name}");
        }
        ways.borrow_mut().now = way;
        let r = check_one(&spec, opt);
        match (r, &first) {
            (Ok(Outcome::Violation(t, what)), _) => return Ok(Outcome::Violation(t, format!("{what}. In {name}"))),
            (Ok(Outcome::Violations(all, why)), _) => {
                let all = all.into_iter().map(|(t, what)| (t, format!("{what}. In {name}"))).collect();
                return Ok(Outcome::Violations(all, why));
            }
            (Ok(Outcome::Observed(_, i)), Outcome::Observed(_, j)) if i == *j => (),
            (Ok(Outcome::NoError | Outcome::TooShort(_) | Outcome::Inductive), x) if !matches!(x, Outcome::Observed(..)) => (),
            (Ok(r @ (Outcome::Deadlock(_) | Outcome::Unknown(_))), _) => {
                eprintln!("This is about / or % with a negative number. In {name}");
                return Ok(r);
            }
            (Ok(_), _) => {
                return unsupported(format!(
                    "an observation that is only reached for some ways to round, or another one for each of them. In {name}, and others round differently. \
                     A condition that both numbers of / or % are positive helps"
                ));
            }
            (Err(Error::Unsupported(e)), _) => return unsupported(format!("{e}\nThis is about / or % with a negative number. In {name}")),
            (Err(Error::Input(e)), _) => return input(format!("{e}\nThis is about / or % with a negative number. In {name}")),
        }
    }
    Ok(first)
}

fn check_one(m: &Spec, opt: &Options) -> Res<Outcome> {
    if !opt.observe.is_empty() && !(opt.inv.is_empty() && opt.temporal.is_empty() && opt.inductive.is_none()) {
        return input("a search for an observation checks no invariants and no temporal properties");
    }
    if opt.max_error > 1 && (!opt.observe.is_empty() || opt.inductive.is_some() || opt.view.is_none()) {
        return input("more than one error needs --view, and no --observation or --inductive-invariant");
    }
    if opt.simulate.is_some() {
        if opt.max_error > 1 || !opt.observe.is_empty() || opt.inductive.is_some() {
            return input("a simulation looks for one violation, and not for an observation or an inductive invariant");
        }
        if !opt.temporal.is_empty() {
            return unsupported("a simulation with a temporal property");
        }
    }
    match &opt.inductive {
        Some(i) => check_inductive(m, opt, i),
        None if opt.observe.is_empty() => check_bounded(m, opt, false),
        None => check_observe(m, opt),
    }
}

/// The three questions of `quint verify --inductive-invariant`. Together, they are a proof by induction.
fn check_inductive(m: &Spec, opt: &Options, name: &str) -> Res<Outcome> {
    let spec = m;
    let m = m.module;
    if !opt.temporal.is_empty() {
        // One answer for both would say that a temporal property holds in any number of steps.
        return input("an inductive invariant says nothing about a temporal property. Check them one after the other");
    }
    let mut prep = Prep::new(m);
    // At the first state, invariants with primes are not checked, so this would look like a proof.
    let body = prep.operator(name)?;
    if has_prime(&body) {
        return input(format!("the inductive invariant {name} mentions the next state"));
    }
    if has_gen(&body) {
        return unsupported(format!("Gen in the inductive invariant {name}"));
    }
    let mut action = false;
    for i in &opt.inv {
        if prep.trace_invariant(i)?.is_some() {
            return unsupported(format!("the trace invariant {i} together with an inductive invariant, which knows no history"));
        }
        let body = prep.operator(i)?;
        action |= has_prime(&body);
    }
    let log = |s: &str| {
        if !opt.quiet {
            println!("{s}");
        }
    };
    let base = Options { inv: vec![name.to_string()], ..opt.clone() };

    log("Does the inductive invariant hold at the start?");
    // With `deadlock`, it is a mistake if there is no first state. Otherwise everything would hold.
    let r = check_bounded(spec, &Options { length: 0, deadlock: true, ..base.clone() }, false)?;
    match r {
        Outcome::NoError | Outcome::TooShort(_) => (),
        Outcome::Violation(t, i) if i.starts_with(ASSERT_FAILS) => return Ok(Outcome::Violation(t, i)),
        Outcome::Violation(t, _) => return Ok(Outcome::Violation(t, "the inductive invariant does not hold at the start".into())),
        r => return Ok(r),
    }

    let from = |e| match e {
        Error::Input(e) if e.contains("no value is assigned") => Error::Input(format!(
            "{e}\nAn inductive invariant has to say first which values each variable can have, \
             such as x \\in S (in Quint: x.in(S))"
        )),
        e => e,
    };
    let start = Options { init: name.to_string(), ..base };
    log("Does each step keep the inductive invariant?");
    match check_bounded(spec, &Options { length: 1, ..start.clone() }, true).map_err(from)? {
        Outcome::NoError | Outcome::TooShort(_) => (),
        Outcome::Violation(t, i) if i.starts_with(ASSERT_FAILS) => {
            return Ok(Outcome::Violation(t, format!("{i}. Maybe no execution reaches this state")));
        }
        Outcome::Violation(t, _) => {
            let why = "a step breaks the inductive invariant. Maybe no execution reaches the state before it";
            return Ok(Outcome::Violation(t, why.into()));
        }
        r => return Ok(r),
    }

    if !opt.inv.is_empty() {
        log("Does the inductive invariant imply the others?");
        let start = Options { inv: opt.inv.clone(), length: action as usize, ..start };
        match check_bounded(spec, &start, false).map_err(from)? {
            Outcome::NoError | Outcome::TooShort(_) => (),
            Outcome::Violation(t, i) => {
                let why = format!("{i}, and does not follow from the inductive invariant. Maybe no execution reaches this state");
                return Ok(Outcome::Violation(t, why));
            }
            r => return Ok(r),
        }
    }
    Ok(Outcome::Inductive)
}

/// Checks all executions of up to `length` steps.
fn check_bounded(m: &Spec, opt: &Options, assumed: bool) -> Res<Outcome> {
    Ok(check_once(m, opt, assumed, false, false)?.0)
}

/// Searches for an observation.
fn check_observe(m: &Spec, opt: &Options) -> Res<Outcome> {
    let (r, guessed) = check_once(m, opt, false, false, false)?;
    let Outcome::Observed(..) = r else { return Ok(r) };
    if !guessed {
        return Ok(r);
    }
    // Any value where TLA+ specifies none is right for a violation, since it can only find too many. But here it would claim
    // that a state is reached. So there has to be an execution that needs none of these values.
    match check_once(m, opt, false, true, false) {
        Ok((r @ (Outcome::Observed(..) | Outcome::Unknown(_)), _)) => Ok(r),
        _ => unsupported(
            "an observation that is only reached with a value that TLA+ does not specify. It is f[x] for an x outside of the domain, \
             Head(<<>>), a division by 0, or a CHOOSE without a witness or with several of them. \
             A condition before it helps, such as x \\in DOMAIN f (in Quint: f.keys().contains(x))",
        ),
    }
}

/// With `strict`, an observation only counts if it does not depend on values that TLA+ does not specify, and any other outcome
/// says nothing. With `ends`, this only looks for an execution that ends and leaves a temporal property open, and that the search before
/// has not seen since others went on. Also returns whether there are such values.
fn check_once(m: &Spec, opt: &Options, assumed: bool, strict: bool, ends: bool) -> Res<(Outcome, bool)> {
    let (spec, m) = (m, m.module);
    let mut prep = Prep::new(m);
    let cinit = match &opt.cinit {
        Some(c) => {
            let names: HashSet<_> = m.consts.iter().cloned().collect();
            let e = prep.operator(c)?;
            Some(transitions(&prep.prime_names(&e, &names), &m.consts, c)?)
        }
        None => None,
    };
    let names: HashSet<_> = m.vars.iter().cloned().collect();
    let init = prep.operator(&opt.init)?;
    let mut types = HashMap::new();
    types_in(&init, &names, &mut types);
    let init = transitions(&prep.prime_names(&init, &names), &m.vars, &opt.init)?;
    let next = prep.operator(&opt.next)?;
    let next = transitions(&next, &m.vars, &opt.next)?;
    let assumes = m.assumes.iter().map(|a| prep.expr(a)).collect::<Res<Vec<_>>>()?;
    // An ASSUME that holds for some value only says nothing.
    if assumes.iter().any(|a| has_gen(a)) {
        return unsupported("Gen in an ASSUME");
    }
    let mut invs = vec![];
    let observe = opt.observe.iter().enumerate().map(|(i, n)| (n, Some(i)));
    for (n, observes) in opt.inv.iter().map(|n| (n, None)).chain(observe) {
        let trace = if observes.is_none() { prep.trace_invariant(n)? } else { None };
        let (mut e, trace) = match trace {
            Some((p, ty, e)) => (e, Some((p, history_fields(n, &ty, m, &types)?))),
            None => (prep.operator(n)?, None),
        };
        if e.ty != Ty::Bool {
            return input(format!("the {} {n} is not Boolean", if observes.is_some() { "observation" } else { "invariant" }));
        }
        if observes.is_some() {
            if has_prime(&e) {
                return unsupported(format!("the next state in the observation {n}. It has to be about one state"));
            }
            // A state satisfies the observation if it violates this. So all that holds for invariants also holds here.
            e = op(Ty::Bool, "NOT", vec![e]);
        }
        if is_temporal(&e) {
            return input(format!("{n} is a temporal property and not an invariant. Use --temporal={n}"));
        }
        let mut parts = vec![];
        split_and(&e, &mut parts);
        for body in parts {
            let mut vars = HashSet::new();
            names_in(&body, &names, &mut vars);
            invs.push(Inv { name: n.clone(), action: has_prime(&body), body, vars, observes, trace: trace.clone() });
        }
    }

    let mut props = vec![];
    for n in &opt.temporal {
        let e = prep.property(n)?;
        if e.ty != Ty::Bool {
            return input(format!("the temporal property {n} is not Boolean"));
        }
        if has_gen(&e) {
            return unsupported(format!("Gen in the temporal property {n}"));
        }
        props.push(Property::new(n, &e, &names)?);
    }

    let view = match &opt.view {
        Some(v) => {
            let e = prep.operator(v)?;
            if has_prime(&e) || has_gen(&e) {
                return input(format!("the view {v} has to be about one state, without Gen"));
            }
            Some(e).filter(|_| opt.max_error > 1)
        }
        None => None,
    };

    let start = |view: Option<E>, random: Option<Random>| -> Res<Run> {
        let solver = Solver::new();
        let mut p = Params::new();
        if opt.timeout > 0 {
            p.set_u32("timeout", opt.timeout.saturating_mul(1000));
        }
        p.set_u32("random_seed", 0);
        solver.set_params(&p).map_err(|e| Error::Input(format!("Z3 refuses its parameters: {e:?}")))?;
        let mut r = Run {
            opt, assumed, e: Engine::default(), solver, path: vec![], vars: m.vars.clone(), consts: m.consts.clone(),
            vague_states: None, unreal: vec![], vague_inv: None, no_loop: None, vague_loop: false, mistakes: None, way_back: true, ends, loops: vec![],
            view, found: vec![], seen: vec![], random, skipped: false, left_out: false,
        };
        r.e.variants = m.variants();
        r.e.strict = strict;
        // A temporal property is checked with these arms, so it is enough that they lead to a loop.
        r.e.first_arm = !props.is_empty();
        (r.e.asserted, r.e.eager) = (prep.asserted.clone(), prep.eager.clone());
        r.e.rounding = spec.ways.borrow().now;
        Ok(r)
    };
    if let Some(s) = opt.simulate {
        // A run that cannot be checked does not hide a violation in another one.
        let (mut worst, mut skipped, mut nothing, mut longest) = (Ok(Outcome::NoError), 0, 0, 0);
        let mut seeds = Random(s.seed);
        for _ in 0..s.runs {
            let mut r = start(None, Some(Random(seeds.next())))?;
            let result = r.search(cinit.clone(), &assumes, &init, &next, &invs, &[]);
            spec.ways.borrow_mut().others.extend(&r.e.other_rounding);
            skipped += r.left_out as usize;
            nothing += r.path.is_empty() as usize;
            longest = longest.max(r.path.len());
            match (r.judge(result), &worst) {
                (Ok(Outcome::NoError | Outcome::TooShort(_)), _) => (),
                (Ok(Outcome::Unknown(w)), Ok(_)) => worst = Ok(Outcome::Unknown(w)),
                (Err(Error::Unsupported(e)), _) => worst = unsupported(e),
                (Ok(Outcome::Unknown(_)), _) => (),
                (r, _) => return Ok((r?, false)),
            }
        }
        if skipped > 0 {
            println!("In {skipped} of them, Z3 gave up for some transitions, which were left out");
        }
        let worst = match worst? {
            Outcome::NoError if nothing == s.runs && skipped > 0 => Outcome::Unknown("it gave up for the first state, so nothing was checked".into()),
            Outcome::NoError if longest <= opt.length => Outcome::TooShort(longest.saturating_sub(1)),
            x => x,
        };
        return Ok((worst, false));
    }
    let mut r = start(view, None)?;
    let result = r.search(cinit, &assumes, &init, &next, &invs, &props);
    spec.ways.borrow_mut().others.extend(&r.e.other_rounding);
    let mut found = std::mem::take(&mut r.found);
    let rest = conclude(r, result, spec, opt, assumed, strict, ends);
    if found.is_empty() {
        return rest;
    }
    let why = match rest {
        Ok((Outcome::Violation(t, what), _)) => {
            found.push((t, what));
            (found.len() < opt.max_error).then(|| "It ends at an error that is not about an invariant".into())
        }
        Ok((Outcome::Unknown(w), _)) => Some(format!("Z3 gave up: {w}")),
        Err(e) => Some(e.to_string()),
        // A deadlock comes after the violations. As in Apalache, it is not reported then.
        Ok(_) => None,
    };
    Ok((Outcome::Violations(found, why), false))
}

/// What follows from the result of a search, after the violations that it has found already. The arguments are those of `check_once`.
fn conclude(mut r: Run, result: Res<Outcome>, spec: &Spec, opt: &Options, assumed: bool, strict: bool, ends: bool) -> Res<(Outcome, bool)> {
    let result = r.judge(result)?;
    if r.vague_loop {
        // A loop is claimed to be there, as an observation is. So it has to be there without such a value.
        let opt = Options { inv: vec![], quiet: true, ..opt.clone() };
        match check_once(spec, &opt, assumed, true, false) {
            Ok((Outcome::NoError, _)) => (r.vague_loop, r.no_loop, r.way_back) = (false, None, true),
            Ok((Outcome::Unknown(w), guessed)) => return Ok((Outcome::Unknown(w), guessed)),
            _ => (),
        }
    }
    let no_loop = |name: &str| {
        if r.vague_loop {
            return unsupported(format!(
                "a property that something happens at some time, if executions only come back to one of their states with a value that TLA+ \
                 does not specify. So {name} was not checked for the other values. Such a value is f[x] for an x outside of the domain, \
                 Head(<<>>), a division by 0, or a CHOOSE without a witness or with several of them. A condition before it helps, such as \
                 x \\in DOMAIN f (in Quint: f.keys().contains(x))"
            ));
        }
        unsupported(format!(
            "a property that something happens at some time, if no execution of up to {} steps comes back to one of its states. \
             So {name} was not checked. A larger --length can help, or fewer values for the variables",
            opt.length
        ))
    };
    if let Some(name) = &r.no_loop {
        return no_loop(name);
    }
    if !ends && !r.way_back {
        // Only the longest executions were asked so far whether they leave a property open.
        let opt = Options { inv: vec![], quiet: true, ..opt.clone() };
        match check_once(spec, &opt, assumed, strict, true) {
            Ok((Outcome::Unknown(w), guessed)) => return Ok((Outcome::Unknown(w), guessed)),
            Ok(_) => (),
            Err(Error::Unsupported(e)) if r.vague_loop => {
                return unsupported(format!("{e}. Executions only come back to one of their states with a value that TLA+ does not specify"))
            }
            Err(e) => return Err(e),
        }
    }
    Ok((result, r.e.guessed))
}

fn split_and(e: &E, out: &mut Vec<E>) {
    match e.as_op() {
        Some(("AND", a)) if !a.is_empty() => a.iter().for_each(|x| split_and(x, out)),
        _ => out.push(e.clone()),
    }
}

/// The types of the variables that `e` reads.
fn types_in(e: &E, vars: &HashSet<Rc<str>>, out: &mut HashMap<Rc<str>, Ty>) {
    match &e.k {
        K::Name(n) if vars.contains(n) => {
            out.insert(n.clone(), e.ty.clone());
        }
        K::Op(_, a) => a.iter().for_each(|x| types_in(x, vars, out)),
        K::Let(ds, b) => {
            ds.iter().for_each(|d| types_in(&d.body, vars, out));
            types_in(b, vars, out);
        }
        _ => (),
    }
}

/// The parameter of a trace invariant is a sequence of records that have a field for each variable.
fn history_fields(inv: &str, ty: &Ty, m: &Module, types: &HashMap<Rc<str>, Ty>) -> Res<Vec<Rc<str>>> {
    let fields: Option<Vec<Rc<str>>> = match ty {
        Ty::Seq(r) => match &**r {
            Ty::Rec(fs) if fs.len() == m.vars.len() => {
                let same = |(f, t): &(String, Ty)| m.vars.iter().find(|v| ***v == **f && types.get(*v).is_none_or(|u| u == t)).cloned();
                fs.iter().map(same).collect()
            }
            _ => None,
        },
        _ => None,
    };
    let why = || Error::Input(format!("the parameter of the trace invariant {inv} has to be a sequence of records with all variables, and no other fields"));
    fields.ok_or_else(why)
}

fn names_in(e: &E, vars: &HashSet<Rc<str>>, out: &mut HashSet<Rc<str>>) {
    match &e.k {
        K::Name(n) if vars.contains(n) => {
            out.insert(n.clone());
        }
        K::Op(_, a) => a.iter().for_each(|x| names_in(x, vars, out)),
        K::Let(ds, b) => {
            ds.iter().for_each(|d| names_in(&d.body, vars, out));
            names_in(b, vars, out);
        }
        _ => (),
    }
}

impl Run<'_> {
    fn search(
        &mut self,
        cinit: Option<Vec<T>>,
        assumes: &[E],
        init: &[T],
        next: &[T],
        invs: &[Inv],
        props: &[Property],
    ) -> Res<Outcome> {
        if let Some(ts) = cinit {
            let all = self.enabled(&ts, true, &[])?;
            let all = match all {
                Ok(x) => x,
                Err(o) => return Ok(o),
            };
            if all.is_empty() {
                return input("--cinit allows no values of the constants");
            }
            self.e.consts = self.join(all)?;
        }
        for a in assumes {
            let b = self.e.watch(|e| e.holds(a, &None, false, true))?;
            let (b, doubt) = self.settled(b).apart();
            if let Err(o) = self.note_states(doubt, || "an ASSUME".into()) {
                return Ok(o);
            }
            self.assert(&b);
        }
        match self.ask(&Bool::from_bool(true), None) {
            Query::Yes(_) => (),
            Query::No => return input(NO_CONSTANTS),
            Query::Unknown(w) => return Ok(Outcome::Unknown(w)),
        }

        let mut props = props.iter().map(|p| p.open(&mut self.e)).collect::<Res<Vec<_>>>()?;

        let possible = self.ends.then(|| possible(next));
        for step in 0..=self.opt.length {
            let ts = if step == 0 { init } else { next };
            self.e.next = State::new();
            let known = step == 0 && self.assumed;
            let on = match self.enabled(ts, false, if known { &[] } else { invs })? {
                Ok(x) => x,
                Err(o) => return Ok(o),
            };
            self.log(|| format!("Step {step}: {} of {} transition(s) enabled", on.len(), ts.len()));
            if on.is_empty() && self.skipped {
                // Maybe one of those that were left out is possible.
                return Ok(Outcome::TooShort(step.saturating_sub(1)));
            }
            if on.is_empty() {
                let observe = !self.opt.observe.is_empty();
                if step == 0 {
                    return if self.opt.deadlock || observe {
                        input(format!("{} allows no state", self.opt.init))
                    } else {
                        Ok(Outcome::TooShort(0))
                    };
                }
                // After a deadlock, there is nothing more to observe.
                if !self.opt.deadlock || observe {
                    // With a loop, there would be longer executions.
                    return Ok(self.find_open(&props)?.unwrap_or(Outcome::TooShort(step - 1)));
                }
                return match self.ask(&Bool::from_bool(true), None) {
                    Query::Yes(t) => Ok(Outcome::Deadlock(*t)),
                    Query::No => unreachable!("the path was satisfiable before"),
                    Query::Unknown(w) => Ok(Outcome::Unknown(w)),
                };
            }
            let s = self.join(on)?;
            self.e.cur = s.clone();
            self.path.push(s);
            for p in &mut props {
                if self.e.strict {
                    break; // It only asks whether an execution has a loop.
                }
                if let Some(possible) = &possible {
                    p.extend(&mut self.e, &self.path)?;
                    match self.find_end(p, possible)? {
                        Query::No => (),
                        Query::Yes(_) => self.no_loop = Some(p.name.clone()),
                        Query::Unknown(w) => return Ok(Outcome::Unknown(w)),
                    }
                } else if let Err(o) = self.check_temporal(p)? {
                    return Ok(o);
                }
            }
            if self.ends && (self.no_loop.is_some() || step + 1 >= self.opt.length) {
                return Ok(Outcome::NoError);
            }
        }
        if props.iter().any(|p| p.needs_loop()) {
            // An execution with a loop can go around it until the last step, so it is enough to ask there.
            let (_, back) = self.loops()?;
            match self.ask(&back, None) {
                Query::Yes(_) if self.e.strict || !self.e.guessed => (),
                // Maybe there is only one for some of the values that TLA+ does not specify. Then it is as if there were none.
                Query::Yes(_) => {
                    self.vague_loop = true;
                    return Ok(self.find_open(&props)?.unwrap_or(Outcome::NoError));
                }
                Query::No if self.e.strict => return Ok(Outcome::TooShort(self.opt.length)),
                Query::No => return Ok(self.find_open(&props)?.unwrap_or(Outcome::NoError)),
                Query::Unknown(w) => return Ok(Outcome::Unknown(w)),
            }
        }
        Ok(Outcome::NoError)
    }

    /// The result of `search`, unless it depends on values that are missing.
    fn judge(&mut self, result: Res<Outcome>) -> Res<Outcome> {
        // A violation is real (see `Doubt::unreal`), but without one, there can be others that need the values that are missing.
        let vague = match &result {
            Ok(Outcome::Violation(..) | Outcome::Violations(..) | Outcome::Observed(..) | Outcome::Unknown(_)) | Err(Error::Unsupported(_)) => None,
            Ok(Outcome::Deadlock(_)) | Err(_) => self.vague_states.take(),
            Ok(Outcome::NoError | Outcome::TooShort(_) | Outcome::Inductive) => self.vague_states.take().or(self.vague_inv.take()),
        };
        match vague {
            Some(place) if self.e.folds => unsupported(format!(
                "/ or % with a negative number that Apalache may compute before its search, where it rounds in another way: -7 / 2 is -3 then, and -4 \
                 otherwise. It is used in {place}. Write the result as a number, or add a condition that the numbers are not negative. \
                 In the same spec, it can also be another value that is not specified, such as Head(<<>>)"
            )),
            Some(place) => unsupported(format!(
                "a set, a function or a sequence that TLA+ does not specify, if the result depends on it. \
                 It is f[x] for an x outside of the domain, Head(<<>>), a CHOOSE without a witness, or a..b with such a number. \
                 For Quint, it can also be a place that is not there, in set, setBy, replaceAt, slice, tail or range, or an assert that fails. \
                 It matters for {place}. A condition before it helps, such as x \\in DOMAIN f (in Quint: f.keys().contains(x)). \
                 To add a key to a map in Quint, use put"
            )),
            None => result,
        }
    }

    /// Is there an execution that ends here and leaves the property open? Others may go on.
    fn find_end(&mut self, p: &Search, possible: &E) -> Res<Query> {
        let open = p.open(self.path.len() - 1);
        if !p.needs_loop() || open.as_bool() == Some(false) {
            return Ok(Query::No);
        }
        // Most often, this is enough, and it is much cheaper.
        match self.ask(&open, None) {
            Query::Yes(_) => (),
            r => return Ok(r),
        }
        match can_fail(&mut self.e, possible, self.path.last().expect("there is a state")) {
            Ok(end) => Ok(self.ask(&and([open, end]), None)),
            Err(Error::Unsupported(e)) => {
                unsupported(format!("the question whether an execution ends and leaves {} open, if none comes back to one of its states: {e}", p.name))
            }
            Err(e) => Err(e),
        }
    }

    /// Where no execution has a loop: remembers a property that needs one, and that an execution leaves open. The result is only for
    /// a solver that gives up.
    fn find_open(&mut self, props: &[Search]) -> Res<Option<Outcome>> {
        if self.e.strict {
            return Ok(None);
        }
        self.way_back = false;
        for p in props.iter().filter(|p| p.needs_loop()) {
            match self.ask(&p.open(self.path.len() - 1), None) {
                Query::No => (),
                Query::Yes(_) => {
                    self.no_loop = Some(p.name.clone());
                    break;
                }
                Query::Unknown(w) => return Ok(Some(Outcome::Unknown(w))),
            }
        }
        Ok(None)
    }

    /// One formula for each state before the last one, exactly one of which holds. The other result says that the last state is
    /// the same as the one that is chosen this way.
    fn loops(&mut self) -> Res<(Vec<Bool>, Bool)> {
        let Some((last, before)) = self.path.split_last().filter(|x| !x.1.is_empty()) else {
            return Ok((vec![], Bool::from_bool(false)));
        };
        let loops = self.e.oracle(before.len());
        let mut same = vec![];
        for (l, s) in loops.iter().zip(before) {
            for v in &self.vars {
                let q = self.e.equal(s[v], last[v])?;
                same.push(or([not(l), q]));
            }
        }
        Ok((loops, and(same)))
    }

    /// Is there an execution up to the last state that violates the property?
    fn check_temporal(&mut self, p: &mut Search) -> Res<Result<(), Outcome>> {
        let last = self.path.len() - 1;
        p.extend(&mut self.e, &self.path)?;
        let whole = self.real();
        let mut ways = vec![(vec![], p.now(last, Which::Sure), p.now(last, Which::Maybe))];
        if last > 0 && p.uses_loop() {
            let (loops, back) = self.loops()?;
            let [sure, maybe] = [Which::Sure, Which::Maybe].map(|w| and([back.clone(), p.forever(&loops, w)]));
            ways.push((loops, sure, maybe));
        }
        for (loops, sure, maybe) in ways {
            self.loops = loops;
            let found = self.ask(&and([sure.clone(), whole.clone()]), None);
            self.loops.clear();
            if let Query::No = found {
                // The solver knows this now, but it does not remember it by itself. The next question is much faster this way.
                self.assert(&not(&and([sure.clone(), whole.clone()])));
            }
            match found {
                Query::Yes(t) => {
                    self.log(|| format!("State {last}: the temporal property {} is violated", p.name));
                    return Ok(Err(Outcome::Violation(*t, format!("{} is violated", p.name))));
                }
                Query::Unknown(w) => return Ok(Err(Outcome::Unknown(w))),
                Query::No if maybe == sure => (),
                // Is it only not violated because some values are missing?
                Query::No => {
                    if let Err(o) = self.note(&maybe, false, || format!("the temporal property {} after step {last}", p.name)) {
                        return Ok(Err(o));
                    }
                }
            }
        }
        // This makes the spec a mistake, also if another part decides the result.
        Ok(self.note(&p.fails(last), false, || format!("an assert in the temporal property {} after step {last}", p.name)))
    }

    /// For a condition on the states. With `strict`, they never depend on a value that TLA+ does not specify.
    fn settled(&self, b: Vague<Bool>) -> Vague<Bool> {
        if self.e.strict { Vague::new(b.surely(), Doubt::none()) } else { b }
    }

    /// The execution so far is possible, as far as `unreal` says.
    fn real(&self) -> Bool {
        not(&or(self.unreal.iter().cloned()))
    }

    /// `note` for the states
    fn note_states(&mut self, doubt: Doubt, place: impl Fn() -> String) -> Result<(), Outcome> {
        self.note(doubt.is_missing(), true, place)?;
        if self.vague_states.is_some() && doubt.is_unreal().as_bool() != Some(false) {
            self.unreal.push(doubt.is_unreal().clone());
        }
        Ok(())
    }

    /// Remembers the place if a value can be vague there. This needs one more question for the solver, but only for specs
    /// that can have such values.
    fn note(&mut self, vague: &Bool, states: bool, place: impl Fn() -> String) -> Result<(), Outcome> {
        let known = if states { &self.vague_states } else { &self.vague_inv };
        if known.is_some() || vague.as_bool() == Some(false) {
            return Ok(());
        }
        match self.ask(vague, None) {
            Query::No => return Ok(()),
            Query::Unknown(w) => return Err(Outcome::Unknown(w)),
            Query::Yes(_) => (),
        }
        *(if states { &mut self.vague_states } else { &mut self.vague_inv }) = Some(place());
        Ok(())
    }

    fn log(&self, m: impl Fn() -> String) {
        if !self.opt.quiet {
            println!("{}", m());
        }
    }

    /// Adds a constraint to the whole search from here on.
    fn assert(&mut self, b: &Bool) {
        self.flush();
        self.solver.assert(b);
    }

    /// Hands over the constraints on choices. This never happens inside of `ask`'s scope, where they would get lost.
    fn flush(&mut self) {
        for s in self.e.side.drain(..) {
            self.solver.assert(&s);
        }
    }

    /// Is there an execution so far for which `cond` holds? If so, returns it, with `last` as one more state.
    fn ask(&mut self, cond: &Bool, last: Option<&State>) -> Query {
        self.flush();
        if cond.as_bool() == Some(false) {
            return Query::No;
        }
        self.solver.push();
        self.solver.assert(cond);
        let r = match self.solver.check() {
            SatResult::Unsat => Query::No,
            SatResult::Unknown => {
                Query::Unknown(self.solver.get_reason_unknown().unwrap_or_else(|| "no reason given".into()))
            }
            SatResult::Sat => match self.solver.get_model() {
                Some(m) => Query::Yes(Box::new(self.trace(&m, last))),
                None => Query::Unknown("Z3 has no model".into()),
            },
        };
        self.solver.pop(1).expect("pop() has a push()");
        r
    }

    fn trace(&self, m: &Model, last: Option<&State>) -> Trace {
        let states = self.path.iter().chain(last).map(|s| {
            let all = s.iter().chain(&self.e.consts);
            all.map(|(n, id)| (n.clone(), self.value(m, *id))).collect()
        });
        let back_to = self.loops.iter().position(|l| m.eval(l, true).and_then(|b| b.as_bool()) == Some(true));
        Trace { vars: self.vars.clone(), consts: self.consts.clone(), states: states.collect(), back_to }
    }

    fn value(&self, m: &Model, id: Id) -> Value {
        let truth = |b: &Bool| m.eval(b, true).and_then(|b| b.as_bool()).unwrap_or(false);
        let int = |i: &Int| m.eval(i, true).map_or_else(|| "?".to_string(), |i| number(&i));
        match self.e.cell(id) {
            V::B(b) => Value::Bool(truth(b)),
            V::I(i) => Value::Int(int(i)),
            V::S(i) => {
                let n = int(i);
                let known = n.parse::<usize>().ok().and_then(|n| self.e.strings.get(n).cloned());
                Value::Str(known.unwrap_or_else(|| format!("unknown_{n}")))
            }
            V::Tup(xs) => Value::Tup(xs.iter().map(|x| self.value(m, *x)).collect()),
            V::Rec(xs) => Value::Rec(xs.iter().map(|(n, x)| (n.to_string(), self.value(m, *x))).collect()),
            V::Set(es) => {
                let mut v: Vec<_> = es.iter().filter(|(_, g)| truth(g)).map(|(e, _)| self.value(m, *e)).collect();
                v.sort();
                v.dedup();
                Value::Set(v)
            }
            V::Fun(ps) => {
                let on = ps.iter().filter(|p| truth(&p.2));
                let mut v: Vec<_> = on.map(|(k, x, _)| (self.value(m, *k), self.value(m, *x))).collect();
                v.sort();
                Value::Fun(v)
            }
            V::Seq(xs, n) => {
                let n = int(n).parse().unwrap_or(0);
                Value::Seq(xs.iter().take(n).map(|x| self.value(m, *x)).collect())
            }
            V::Variant(i, xs) => {
                let tag = int(i).parse::<usize>().ok().and_then(|n| self.e.strings.get(n)).cloned().unwrap_or_default();
                match xs.iter().find(|x| *x.0 == *tag) {
                    Some(x) => Value::Variant(tag, Box::new(self.value(m, x.1))),
                    None => Value::Name("a variant with an unknown tag"),
                }
            }
            V::FunSet(d, r) => match (self.value(m, *d), self.value(m, *r)) {
                (Value::Set(d), Value::Set(r)) if (r.len() as f64).powi(d.len() as i32) <= 5000.0 => {
                    let mut all: Vec<Vec<(Value, Value)>> = vec![vec![]];
                    for k in d {
                        let more = |f: &Vec<(Value, Value)>, x: &Value| f.iter().cloned().chain([(k.clone(), x.clone())]).collect();
                        all = all.iter().flat_map(|f| r.iter().map(move |x| more(f, x))).collect();
                    }
                    let mut all: Vec<_> = all.into_iter().map(Value::Fun).collect();
                    all.sort();
                    Value::Set(all)
                }
                _ => Value::Name("[... -> ...]"),
            },
            V::Pow(s) => match self.value(m, *s) {
                Value::Set(xs) if xs.len() <= 12 => {
                    let part = |bits: u32| xs.iter().enumerate().filter(move |(i, _)| bits >> i & 1 == 1).map(|(_, x)| x.clone());
                    let mut all: Vec<_> = (0..1u32 << xs.len()).map(|b| Value::Set(part(b).collect())).collect();
                    all.sort();
                    Value::Set(all)
                }
                _ => Value::Name("SUBSET (...)"),
            },
            V::IntSet => Value::Name("Int"),
            V::NatSet => Value::Name("Nat"),
            V::StrSet => Value::Name("STRING"),
            V::Any(ss) => {
                let on = ss.iter().filter(|(_, g)| truth(g)).map(|(s, _)| self.value(m, *s));
                let mut all = vec![];
                for s in on {
                    match s {
                        Value::Set(xs) => all.extend(xs),
                        other if ss.len() == 1 => return other,
                        _ => return Value::Name("a large set"),
                    }
                }
                all.sort();
                all.dedup();
                Value::Set(all)
            }
            V::Vague(v) => self.value(m, *v.peek()),
            V::Again(s) => self.value(m, *s),
            V::Range(..) | V::Seqs(_) | V::Tuples(_) | V::Records(_) | V::Minus(..) | V::Both(..) | V::Where(..) | V::Image(..) => {
                Value::Name("a set that is not listed")
            }
        }
    }

    /// Translates each transition, keeps those that are possible, and checks the invariants after each of them.
    fn enabled(&mut self, ts: &[T], constants: bool, invs: &[Inv]) -> Res<Result<Vec<Enabled>, Outcome>> {
        let mut on = vec![];
        let step = self.path.len();
        let mut ts: Vec<_> = ts.iter().enumerate().collect();
        // The constants can have all their values in each run.
        let one = !constants && self.random.is_some();
        self.skipped = false;
        if let (Some(r), true) = (&mut self.random, one) {
            r.shuffle(&mut ts);
        }
        for (no, tr) in ts {
            self.e.next = State::new();
            self.e.vague_next.clear();
            // In the first state of an induction, an `assert` is a part of the invariant like any other.
            self.e.trust = step == 0 && self.opt.inductive.as_ref() == Some(&self.opt.init);
            self.mistakes = (!self.e.trust && tr.has_assert()).then(Mistakes::default);
            let executed = self.watch_exec(tr, &None);
            if std::mem::take(&mut self.e.trust) {
                self.e.forget_constants();
            }
            let mut cond = executed?;
            if let Some(m) = self.mistakes.take() {
                // What a strict search finds has to be there without an `assert` that only may fail.
                let failed = or(m.failed.into_iter().chain(m.vague.iter().filter(|_| self.e.strict).cloned()));
                let new = self.not_seen(None)?;
                match self.ask(&and([failed.clone(), new, self.real()]), None) {
                    Query::No => (),
                    Query::Yes(t) if self.opt.observe.is_empty() => {
                        let place = if step == 0 { "at the start" } else { "in the step after the last state" };
                        return Ok(Err(Outcome::Violation(*t, format!("{ASSERT_FAILS} {place}"))));
                    }
                    // A search for an observation reports no mistakes. It goes on where no `assert` fails, and then it cannot
                    // say that nothing reaches the observation.
                    Query::Yes(_) => {
                        let (c, doubt) = cond.apart();
                        cond = Vague::new(and([c, not(&failed)]), doubt);
                        self.vague_states.get_or_insert(format!("step {step}, where {ASSERT_FAILS}"));
                    }
                    Query::Unknown(w) => return Ok(Err(Outcome::Unknown(w))),
                }
                if let Err(o) = self.note_states(Doubt::missing(or(m.vague)), || format!("step {step}, next to an assert")) {
                    return Ok(Err(o));
                }
            }
            let (cond, doubt) = self.settled(cond).apart();
            let place = || if step == 0 { "the first state".to_string() } else { format!("step {step}") };
            if let Err(o) = self.note_states(doubt, place) {
                return Ok(Err(o));
            }
            // From here on, `vague_states` says it.
            self.e.vague_next.clear();
            if cond.as_bool() == Some(false) {
                continue;
            }
            let mut next = std::mem::take(&mut self.e.next);
            if let (Some(view), false) = (self.view.clone(), constants) {
                let old = std::mem::replace(&mut self.e.cur, next.clone());
                let value = self.e.watch_strictly(|e| e.eval(&view, &None));
                self.e.cur = old;
                let (value, doubt) = value?.apart();
                // Otherwise the solver could choose another value for the same states, and find the same violation again.
                match self.ask(&and([cond.clone(), doubt.is_missing().clone()]), None) {
                    Query::No => (),
                    Query::Yes(_) => {
                        return unsupported(
                            "a --view with a value that TLA+ does not specify, such as f[x] for an x outside of the domain, Head(<<>>), a division by 0, \
                             or a CHOOSE without a witness or with several of them. A condition before it helps, such as IF x \\in DOMAIN f THEN f[x] ELSE ...",
                        );
                    }
                    Query::Unknown(w) => return Ok(Err(Outcome::Unknown(w))),
                }
                next.insert(VIEW.into(), value);
            }
            let last = if constants { None } else { Some(&next) };
            match self.ask(&cond, last) {
                Query::Yes(_) => (),
                Query::No => continue,
                Query::Unknown(_) if one => {
                    (self.skipped, self.left_out) = (true, true);
                    continue;
                }
                Query::Unknown(w) => return Ok(Err(Outcome::Unknown(w))),
            }
            for (i, inv) in invs.iter().enumerate() {
                loop {
                    let new = self.not_seen(Some(&next))?;
                    match self.check_inv(step, no, i, inv, &and([cond.clone(), new]), &next)? {
                        Ok(()) => break,
                        Err(Outcome::Violation(t, what)) if self.found.len() + 1 < self.opt.max_error => {
                            self.seen.push(t.states.iter().map(|s| s[VIEW].clone()).collect());
                            self.found.push((t, what));
                        }
                        Err(o) => return Ok(Err(o)),
                    }
                }
            }
            on.push(Enabled { cond, next });
            if one {
                break;
            }
        }
        Ok(Ok(on))
    }

    /// Is the execution so far, and then `next`, different from those in `seen`, and does it not go on from one of them?
    fn not_seen(&mut self, next: Option<&State>) -> Res<Bool> {
        let views: Vec<Id> = if self.seen.is_empty() { vec![] } else { self.path.iter().chain(next).map(|s| s[VIEW]).collect() };
        let same = |x: &Vec<Value>| x.iter().zip(&views).map(|(v, id)| self.e.is(*id, v)).collect::<Res<Vec<_>>>();
        let seen = self.seen.iter().filter(|x| x.len() <= views.len()).map(same).collect::<Res<Vec<_>>>()?;
        Ok(and(seen.into_iter().map(|x| not(&and(x)))))
    }

    fn check_inv(&mut self, step: usize, no: usize, i: usize, inv: &Inv, cond: &Bool, next: &State) -> Res<Result<(), Outcome>> {
        let old = self.e.cur.clone();
        // In an inductive invariant, an `assert` is a condition like any other.
        let condition = self.opt.inductive.as_ref() == Some(&inv.name);
        let broken = |e: &mut Engine, env: &Env| if condition { e.holds(&inv.body, env, true, true) } else { e.judge(&inv.body, env, true) };
        let bad = if inv.action {
            if step == 0 {
                return Ok(Ok(()));
            }
            self.e.next = next.clone();
            self.e.watch(|e| broken(e, &None))
        } else {
            // A step that leaves all variables of the invariant alone cannot break it.
            if step > 0 && inv.trace.is_none() && inv.vars.iter().all(|v| old.get(v) == next.get(v)) {
                return Ok(Ok(()));
            }
            self.e.cur = next.clone();
            self.e.next = State::new();
            let env = inv.trace.as_ref().and_then(|(p, fields)| {
                let states: Vec<&State> = self.path.iter().chain([next]).collect();
                bind(&None, p, self.e.history(&states, fields))
            });
            self.e.watch(|e| broken(e, &env))
        };
        self.e.cur = old;
        self.e.next = State::new();
        let bad = bad?;
        if self.e.strict {
            return Ok(match self.ask(&and([cond.clone(), bad.surely()]), Some(next)) {
                Query::Yes(t) => Err(Outcome::Observed(*t, inv.observes.expect("only a search for an observation is strict"))),
                Query::No => Ok(()),
                Query::Unknown(w) => Err(Outcome::Unknown(w)),
            });
        }
        match self.ask(&and([cond.clone(), bad.really(), self.real()]), Some(next)) {
            Query::No => {
                // If a violation is only not real, something is missing for the invariant or an earlier state there.
                let vague = and([cond.clone(), bad.doubt().is_missing().clone()]);
                let kind = if inv.observes.is_some() { "observation" } else { "invariant" };
                Ok(self.note(&vague, false, || format!("the {kind} {} after step {step}", inv.name)))
            }
            Query::Yes(t) => {
                if let Some(i) = inv.observes {
                    return Ok(Err(Outcome::Observed(*t, i)));
                }
                self.log(|| format!("State {step}: conjunct {i} of the invariants is violated after transition {no}"));
                Ok(Err(Outcome::Violation(*t, format!("{} is violated", inv.name))))
            }
            Query::Unknown(w) => Ok(Err(Outcome::Unknown(w))),
        }
    }

    /// Continues with any one of the enabled transitions.
    fn join(&mut self, on: Vec<Enabled>) -> Res<State> {
        let o = self.e.oracle(on.len());
        let some = or(o.iter().zip(&on).map(|(o, x)| and([o.clone(), x.cond.clone()])));
        self.assert(&some);
        let mut memo = HashMap::new();
        let mut names: Vec<_> = on[0].next.keys().cloned().collect();
        names.sort();
        let mut s = State::new();
        for n in names {
            let cells: Vec<Id> = on.iter().map(|x| x.next[&n]).collect();
            let c = self.e.merge(&o, &cells)?;
            let c = self.e.freeze(c, &mut memo);
            s.insert(n, c);
        }
        self.flush();
        Ok(s)
    }

    /// `exec`, with the doubt about its result. `exec` goes through `self.e`, so it cannot be an argument of `Engine::watch`.
    fn watch_exec(&mut self, tr: &T, env: &Env) -> Res<Vague<Bool>> {
        let before = self.e.start_watch();
        let r = self.exec(tr, env);
        let doubt = self.e.end_watch(before);
        Ok(Vague::new(r?, doubt))
    }

    /// Evaluates a part of a transition, and notes when it needs something that is not specified. The caller gets the doubt again, for
    /// places that use the value later.
    fn part<R>(&mut self, f: impl FnOnce(&mut Engine) -> Res<R>) -> Res<(R, Doubt)> {
        let (r, doubt) = self.e.watch(f)?.apart();
        self.e.note(doubt.clone());
        if let Some(m) = &mut self.mistakes {
            m.vague.push(doubt.is_missing().clone());
        }
        Ok((r, doubt))
    }

    /// Remembers when an `assert` in a part of a transition fails.
    fn mistake(&mut self, fails: impl FnOnce(&mut Engine) -> Res<Vague<Bool>>) -> Res<()> {
        if self.mistakes.is_some() {
            let f = fails(&mut self.e)?;
            let m = self.mistakes.as_mut().unwrap();
            m.failed.push(f.really());
            // The result of the part can be clear where this is not.
            m.vague.push(f.doubt().is_missing().clone());
        }
        Ok(())
    }

    /// Executes a transition: sets the next values, and returns the condition under which it is possible.
    fn exec(&mut self, tr: &T, env: &Env) -> Res<Bool> {
        match tr {
            T::Cond(e) => {
                self.mistake(|f| f.fails(e, env))?;
                Ok(self.part(|x| x.holds(e, env, false, true))?.0)
            }
            T::Assign(v, x) => {
                self.mistake(|e| e.fails(x, env))?;
                let (c, doubt) = self.part(|e| e.eval(x, env))?;
                self.e.next.insert(v.clone(), c);
                self.e.vague_next.insert(v.clone(), doubt);
                Ok(Bool::from_bool(true))
            }
            T::AssignIn(v, s) => {
                self.mistake(|e| e.fails(s, env))?;
                let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                self.e.next.insert(v.clone(), c);
                self.e.vague_next.insert(v.clone(), doubt);
                Ok(g)
            }
            T::And(ts) => {
                let (mut r, mut real, mut vague) = (vec![], vec![], vec![]);
                for x in ts {
                    let before = self.mistakes.as_ref().map(Mistakes::count);
                    let b = self.watch_exec(x, env)?;
                    if let Some((m, before)) = self.mistakes.as_mut().zip(before) {
                        m.only_if(before, &r, &real);
                    }
                    real.push(b.really());
                    let (b, v) = b.apart();
                    vague.push((b.clone(), v));
                    if b.as_bool() == Some(false) {
                        self.e.note(Doubt::of_parts(true, &vague));
                        return Ok(b);
                    }
                    r.push(b);
                }
                self.e.note(Doubt::of_parts(true, &vague));
                Ok(and(r))
            }
            T::Exists(x, s, body) => {
                self.mistake(|e| e.fails(s, env))?;
                let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                if g.as_bool() == Some(false) {
                    return Ok(g);
                }
                let real = Vague::new(g.clone(), doubt.clone()).really();
                // A next value that comes from x has the same doubt as x.
                let before = self.mistakes.as_ref().map(Mistakes::count);
                let (b, v) = self.watch_exec(body, &bind_vague(env, x, Vague::new(c, doubt)))?.apart();
                if let Some((m, before)) = self.mistakes.as_mut().zip(before) {
                    m.only_if(before, &[g.clone()], &[real]);
                }
                self.e.note(v.only_if(&g));
                Ok(and([g, b]))
            }
            T::Let(ds, body) => {
                let env = bind_defs(env, ds);
                self.mistake(|e| e.fails_first(ds, &env))?;
                self.exec(body, &env)
            }
        }
    }
}

/// Z3 prints negative numbers as `(- 5)`.
fn number(i: &Int) -> String {
    i.to_string().replace("(- ", "-").replace(')', "")
}

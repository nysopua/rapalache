//! Preprocessing: applies the user's operators, gives each bound name a name of its own, and moves primes
//! down to the state variables. In Apalache, this is spread over the passes Desugarer, Inline and Priming.

use crate::ir::*;
use crate::temporal::is_temporal_operator;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What a name stands for while operators are applied.
#[derive(Clone)]
enum Sub {
    /// An expression that is already preprocessed.
    Ex(E),
    /// An operator together with the names that its body can see.
    Op(Rc<Def>, Env),
}
type Env = Option<Rc<Node>>;
struct Node {
    name: Rc<str>,
    sub: Sub,
    next: Env,
}

fn bind(env: &Env, name: Rc<str>, sub: Sub) -> Env {
    Some(Rc::new(Node { name, sub, next: env.clone() }))
}
fn find(env: &Env, name: &str) -> Option<Sub> {
    let mut e = env;
    while let Some(n) = e {
        if &*n.name == name {
            return Some(n.sub.clone());
        }
        e = &n.next;
    }
    None
}

/// `d` for a place where it has the type `ty`.
fn instance(d: &Rc<Def>, ty: &Ty) -> Res<Rc<Def>> {
    let unreadable = matches!(d.body.as_op(), Some((UNREADABLE, _)));
    if !unreadable && !d.ty.result().fits(ty.result()) {
        return input(format!("{} is used with another type than it has", d.name));
    }
    Ok(d.instance(ty).unwrap_or_else(|| d.clone()))
}

pub struct Prep<'a> {
    module: &'a Module,
    defs: HashMap<Rc<str>, Rc<Def>>,
    /// Names whose value can differ between two states: variables, and LET definitions that mention one.
    stateful: HashSet<Rc<str>>,
    /// The names of definitions with an `assert`. It fails where the name is used.
    pub asserted: HashSet<Rc<str>>,
    /// The same, for what `quint run` evaluates before the body of the LET, also if nothing uses it
    pub eager: HashSet<Rc<str>>,
    /// The values of the names from `share`
    shared: HashMap<Rc<str>, E>,
    fresh: usize,
    depth: usize,
    /// The definitions without parameters, for each type, whose value is the same in all states.
    constant: HashMap<(Rc<str>, Ty), E>,
    /// Mark `[A]_v` and `<A>_v`, see `KEEP_OR`.
    brackets: bool,
}

/// Can two evaluations of an expression give different results in the same state?
fn has_choice(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => matches!(&**o, "CHOOSE3" | "Apalache!Guess" | GEN) || a.iter().any(|x| has_choice(x)),
        K::Let(ds, b) => has_choice(b) || ds.iter().any(|d| has_choice(&d.body)),
        _ => false,
    }
}

/// `Gen(n)` is some value of its type, a new one for each place where it is written.
pub const GEN: &str = "Apalache!Gen";

const UNNAMED_GEN: &str = "Gen inside of another expression, since Apalache can make several values of it. \
                           Give it a name first, as in `\\E x \\in { Gen(3) }: P(x)`";

pub fn has_gen(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => &**o == GEN || a.iter().any(|x| has_gen(x)),
        K::Let(ds, b) => has_gen(b) || ds.iter().any(|d| has_gen(&d.body)),
        _ => false,
    }
}

/// `foldr` of Quint, which Apalache does not have: the operator takes the element first.
pub const FOLD_RIGHT: &str = "rapalache!FoldRight";

/// `any { a, b }` of Quint: like OR, but each of them can be the first one that is evaluated.
pub const ANY: &str = "rapalache!Any";
/// `assert(x)` of Quint. It has the value of x, and it is a mistake in the spec if this is false.
pub const ASSERT: &str = "rapalache!Assert";
/// Like `EXCEPT`, `SubSeq` and `Tail`, for the operators of Quint. There, it is a mistake if the place does not exist.
pub const REPLACE: &str = "rapalache!Replace";
/// Like `DIV` and `MOD`, for `/` and `%` of Quint. Its checkers do not agree on them if a number is negative.
pub const QUOTIENT: &str = "rapalache!Quotient";
pub const REMAINDER: &str = "rapalache!Remainder";
pub const SLICE: &str = "rapalache!Slice";
pub const TAIL: &str = "rapalache!Tail";
/// `range(a, b)` of Quint: whether a <= b, and the sequence
pub const RANGE: &str = "rapalache!Range";

/// The body of a definition that could not be read. Its only argument says why.
pub const UNREADABLE: &str = "rapalache!Unreadable";

/// `[A]_v` and `<A>_v` in a temporal property, where it matters that it has this form. The only argument is what it means.
pub const KEEP_OR: &str = "STUTTER";
pub const MUST_CHANGE: &str = "NO_STUTTER";

const MAX_DEPTH: usize = 2_000;

/// The name of the value of a `match` starts with this.
pub const MATCHED: &str = "match!";

pub fn mentions(e: &Ex, names: &HashSet<Rc<str>>) -> bool {
    match &e.k {
        K::Name(n) => names.contains(n),
        K::Op(_, a) => a.iter().any(|x| mentions(x, names)),
        K::Let(ds, b) => mentions(b, names) || ds.iter().any(|d| mentions(&d.body, names)),
        _ => false,
    }
}

pub fn has_assert(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => &**o == ASSERT || a.iter().any(|x| has_assert(x)),
        K::Let(ds, b) => has_assert(b) || ds.iter().any(|d| has_assert(&d.body)),
        _ => false,
    }
}

/// Does an expression mention the next state?
pub fn has_prime(e: &Ex) -> bool {
    match &e.k {
        K::Op(o, a) => matches!(&**o, "PRIME" | "UNCHANGED" | "STUTTER" | "NO_STUTTER") || a.iter().any(|x| has_prime(x)),
        K::Let(ds, b) => has_prime(b) || ds.iter().any(|d| has_prime(&d.body)),
        _ => false,
    }
}

/// `e` without the marks of `KEEP_OR` and `MUST_CHANGE`.
fn without_brackets(e: &E) -> E {
    if !has_prime(e) {
        return e.clone();
    }
    match &e.k {
        K::Op(o, a) if matches!(&**o, KEEP_OR | MUST_CHANGE) => without_brackets(&a[0]),
        K::Op(o, a) => mk(e.ty.clone(), K::Op(o.clone(), a.iter().map(without_brackets).collect())),
        K::Let(ds, b) => {
            let ds = ds.iter().map(|d| Rc::new(Def { body: without_brackets(&d.body), ..(**d).clone() })).collect();
            mk(e.ty.clone(), K::Let(ds, without_brackets(b)))
        }
        _ => e.clone(),
    }
}

impl<'a> Prep<'a> {
    pub fn new(module: &'a Module) -> Self {
        Prep {
            module,
            defs: module.defs.iter().map(|d| (d.name.clone(), d.clone())).collect(),
            stateful: module.vars.iter().cloned().collect(),
            asserted: HashSet::new(),
            eager: HashSet::new(),
            shared: HashMap::new(),
            fresh: 0,
            depth: 0,
            constant: HashMap::new(),
            brackets: false,
        }
    }

    /// The body of a definition without parameters, ready for the translation to SMT.
    pub fn operator(&mut self, name: &str) -> Res<E> {
        match self.defs.get(name).cloned() {
            None => input(format!("operator {name} not found")),
            Some(d) if !d.params.is_empty() => input(format!("{name} has parameters. Only an invariant can have one, for the states so far")),
            Some(d) => {
                let e = self.apply_def(&d, &None)?;
                if !self.brackets {
                    self.named_gen(&e)?; // A temporal property cannot have it at all.
                }
                Ok(e)
            }
        }
    }

    /// Is each `Gen` in a place where it gets a name? Apalache copies expressions in several of its passes (`ExprOptimizer`, `Keramelizer`,
    /// `Desugarer`), and compares their text (`ConstSimplifier`). There, one `Gen` has several values, or two have the same one.
    /// It does nothing like this to names. So this goes only into operators of which Apalache does not copy or compare the arguments.
    fn named_gen(&self, e: &E) -> Res<()> {
        if !has_gen(e) {
            return Ok(());
        }
        let is_gen = |e: &E| matches!(e.as_op(), Some((GEN, [n])) if !has_gen(n));
        let is_variable = |e: &E| match e.as_op() {
            Some(("PRIME", [x])) => x.as_name().is_some(),
            _ => e.as_name().is_some_and(|n| self.module.vars.contains(n) || self.module.consts.contains(n)),
        };
        match &e.k {
            K::Let(ds, b) if ds.iter().all(|d| !has_gen(&d.body) || is_gen(&d.body)) => self.named_gen(b),
            K::Op(o, a) => match (&**o, &a[..]) {
                ("AND" | "OR" | "NOT" | "IMPLIES", _) => a.iter().try_for_each(|x| self.named_gen(x)),
                ("IF_THEN_ELSE", [c, x, y]) if !has_gen(c) => self.named_gen(x).and(self.named_gen(y)),
                ("EXISTS3" | "FORALL3", [_, s, b]) if matches!(s.as_op(), Some(("SET_ENUM", [g])) if is_gen(g)) => self.named_gen(b),
                ("EXISTS3" | "FORALL3", [_, s, b]) if !has_gen(s) => self.named_gen(b),
                ("EQ", [x, g]) if is_variable(x) && is_gen(g) => Ok(()),
                _ => unsupported(UNNAMED_GEN),
            },
            _ => unsupported(UNNAMED_GEN),
        }
    }

    /// A trace invariant `Inv(hist) == body`: a fresh name for the parameter, its type, and the body. None if it is another invariant.
    pub fn trace_invariant(&mut self, name_of: &str) -> Res<Option<(Rc<str>, Ty, E)>> {
        let Some(d) = self.defs.get(name_of).cloned().filter(|d| !d.params.is_empty()) else { return Ok(None) };
        let ([(p, 0)], Ty::Oper(ts, _)) = (&d.params[..], &d.ty) else {
            return input(format!("the invariant {name_of} needs no parameters, or one for the states so far"));
        };
        let (n, ty) = (self.fresh(p), ts[0].clone());
        let body = self.apply_def(&d, &bind(&None, p.clone(), Sub::Ex(name(ty.clone(), &n))))?;
        self.named_gen(&body)?;
        if has_prime(&body) || self.mentions_state(&body) {
            return input(format!("the trace invariant {name_of} can only read the states from its parameter"));
        }
        Ok(Some((n, ty, body)))
    }

    /// As `operator`, for a temporal property.
    pub fn property(&mut self, name: &str) -> Res<E> {
        self.brackets = true;
        let r = self.operator(name);
        self.brackets = false;
        r
    }

    pub fn expr(&mut self, e: &E) -> Res<E> {
        self.go(e, &None)
    }

    /// Reads `names` in the next state. An initial predicate `x = 1` becomes the action `x' = 1`.
    pub fn prime_names(&self, e: &E, names: &HashSet<Rc<str>>) -> E {
        match &e.k {
            K::Name(n) if names.contains(n) => op(e.ty.clone(), "PRIME", vec![e.clone()]),
            K::Op(o, _) if &**o == "PRIME" => e.clone(),
            // Shared, so it has to stay the same expression. With --cinit, it can mention a CONSTANT.
            K::Op(o, a) if &**o == "constant" && !mentions(&a[0], names) => e.clone(),
            // Each case of --cinit gives its own values to the constants, so this is not the same in all of them.
            K::Op(o, a) if &**o == "constant" => self.prime_names(&a[0], names),
            K::Op(o, a) => mk(e.ty.clone(), K::Op(o.clone(), a.iter().map(|x| self.prime_names(x, names)).collect())),
            K::Let(ds, b) => {
                let ds = ds
                    .iter()
                    .map(|d| Rc::new(Def { body: self.prime_names(&d.body, names), ..(**d).clone() }))
                    .collect();
                mk(e.ty.clone(), K::Let(ds, self.prime_names(b, names)))
            }
            _ => e.clone(),
        }
    }

    fn fresh(&mut self, base: &str) -> Rc<str> {
        self.fresh += 1;
        let base = base.split('$').next().unwrap_or(base);
        format!("{base}${}", self.fresh).into()
    }

    fn may_assert(&self, e: &Ex) -> bool {
        has_assert(e) || mentions(e, &self.asserted)
    }

    fn mentions_state(&self, e: &Ex) -> bool {
        match &e.k {
            K::Name(n) => self.stateful.contains(n),
            K::Op(_, a) => a.iter().any(|x| self.mentions_state(x)),
            K::Let(ds, b) => self.mentions_state(b) || ds.iter().any(|d| self.mentions_state(&d.body)),
            _ => false,
        }
    }

    fn apply_def(&mut self, d: &Rc<Def>, env: &Env) -> Res<E> {
        if d.recursive {
            return unsupported(format!("the recursive operator {}", d.name));
        }
        if let Some((UNREADABLE, a)) = d.body.as_op() {
            if let K::Str(m) = &a[0].k {
                return unsupported(format!("{} ({m})", d.name));
            }
        }
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return unsupported("operators that call each other too deeply");
        }
        let r = self.go(&d.body, env);
        self.depth -= 1;
        r
    }

    /// A top-level definition without parameters. If it is a constant, the engine computes it only once.
    fn global(&mut self, d: &Rc<Def>) -> Res<E> {
        if let Some(e) = self.constant.get(&(d.name.clone(), d.ty.clone())) {
            return Ok(e.clone());
        }
        let e = self.apply_def(d, &None)?;
        let compound = matches!(e.k, K::Op(..) | K::Let(..));
        if !compound || e.ty == Ty::Bool || has_prime(&e) || has_choice(&e) || self.mentions_state(&e) {
            return Ok(e);
        }
        let e = op(e.ty.clone(), "constant", vec![e]);
        self.constant.insert((d.name.clone(), d.ty.clone()), e.clone());
        Ok(e)
    }

    /// Applies an operator argument to fresh names, for the operators that call it for each element.
    /// Returns the names and the body.
    fn abstraction(&mut self, f: &E, params: &[(&str, Ty)], env: &Env) -> Res<(Vec<E>, E)> {
        let Sub::Op(d, denv) = self.as_operator(f, env)? else { unreachable!() };
        if d.params.len() != params.len() || d.params.iter().any(|p| p.1 > 0) {
            return input(format!("{} should have {} parameters", d.name, params.len()));
        }
        let mut inner = denv;
        let mut names = vec![];
        for ((p, _), (n, ty)) in d.params.iter().zip(params) {
            let v = name(ty.clone(), &self.fresh(n));
            inner = bind(&inner, p.clone(), Sub::Ex(v.clone()));
            names.push(v);
        }
        let body = self.apply_def(&d, &inner)?;
        Ok((names, body))
    }

    /// An argument for a higher-order parameter: the name of an operator, or a LAMBDA.
    fn as_operator(&mut self, e: &E, env: &Env) -> Res<Sub> {
        match &e.k {
            K::Name(n) => match find(env, n) {
                Some(Sub::Op(d, denv)) => Ok(Sub::Op(instance(&d, &e.ty)?, denv)),
                _ => match self.defs.get(n) {
                    Some(d) => Ok(Sub::Op(instance(d, &e.ty)?, None)),
                    None => unsupported(format!("{n} as an operator")),
                },
            },
            K::Let(ds, b) => {
                let mut env = env.clone();
                for d in ds {
                    env = bind(&env, d.name.clone(), Sub::Op(d.clone(), env.clone()));
                }
                self.as_operator(b, &env)
            }
            _ => unsupported("this kind of operator argument"),
        }
    }

    fn call(&mut self, ty: &Ty, args: &[E], env: &Env) -> Res<E> {
        let Sub::Op(d, denv) = self.as_operator(&args[0], env)? else { unreachable!() };
        if matches!(d.body.as_op(), Some((UNREADABLE, _))) {
            return self.apply_def(&d, &None); // says why it is not supported
        }
        if d.params.len() != args.len() - 1 {
            return input(format!("{} is called with {} arguments", d.name, args.len() - 1));
        }
        let mut inner = denv;
        let mut shared = vec![];
        for ((p, arity), a) in d.params.iter().zip(&args[1..]) {
            let sub = if *arity > 0 {
                self.as_operator(a, env)?
            } else {
                let a = self.go(a, env)?;
                // Apalache makes a new value for each use of the parameter.
                if has_gen(&a) {
                    return unsupported(UNNAMED_GEN);
                }
                let first = self.may_assert(&a);
                if first && has_prime(&a) {
                    return unsupported(format!("an action with an assert as an argument of {}", d.name));
                }
                // A large argument is computed once. A Boolean one stays in place, since it can be an action.
                let atom = !matches!(a.k, K::Op(..) | K::Let(..));
                if !first && (atom || a.ty == Ty::Bool || has_prime(&a)) {
                    Sub::Ex(a)
                } else {
                    let n = self.fresh(p);
                    Sub::Ex(self.share(n, a, first, &mut shared))
                }
            };
            inner = bind(&inner, p.clone(), sub);
        }
        let body = self.apply_def(&d, &inner)?;
        Ok(if shared.is_empty() { body } else { mk(ty.clone(), K::Let(shared, body)) })
    }

    /// Gives `value` a name in `defs`, and returns the name. `first`: does `quint run` evaluate it before the body?
    fn share(&mut self, n: Rc<str>, value: E, first: bool, defs: &mut Vec<Rc<Def>>) -> E {
        if self.mentions_state(&value) {
            self.stateful.insert(n.clone());
        }
        if self.may_assert(&value) {
            if first { &mut self.eager } else { &mut self.asserted }.insert(n.clone());
        }
        let r = name(value.ty.clone(), &n);
        self.shared.insert(n.clone(), value.clone());
        defs.push(Def::value(n, value));
        r
    }

    /// Binds a name, or each name in a tuple such as `<<x, y>>`, to parts of `value`.
    fn bind_pattern(&mut self, pat: &E, value: E, env: &Env) -> Res<Env> {
        match &pat.k {
            K::Name(n) => Ok(bind(env, n.clone(), Sub::Ex(value))),
            K::Op(o, ps) if &**o == "TUPLE" => {
                let mut env = env.clone();
                for (i, p) in ps.iter().enumerate() {
                    let idx = mk(Ty::Int, K::Int((i + 1).to_string()));
                    let part = op(p.ty.clone(), "FUN_APP", vec![value.clone(), idx]);
                    env = self.bind_pattern(p, part, &env)?;
                }
                Ok(env)
            }
            _ => unsupported("this kind of bound variable"),
        }
    }

    fn bound(&mut self, pat: &E, env: &Env) -> Res<(E, Env)> {
        let n = self.fresh(pat.as_name().map_or("t", |n| n));
        let v = name(pat.ty.clone(), &n);
        let env = self.bind_pattern(pat, v.clone(), env)?;
        Ok((v, env))
    }

    fn go(&mut self, e: &E, env: &Env) -> Res<E> {
        let ty = &e.ty;
        match &e.k {
            K::Name(n) => match find(env, n) {
                Some(Sub::Ex(x)) => Ok(x),
                Some(Sub::Op(d, denv)) if d.params.is_empty() => self.apply_def(&instance(&d, ty)?, &denv),
                Some(Sub::Op(..)) => unsupported(format!("the operator {n} as a value")),
                None => match self.defs.get(n).cloned() {
                    Some(d) if d.params.is_empty() => self.global(&instance(&d, ty)?),
                    Some(_) => unsupported(format!("the operator {n} as a value")),
                    None if self.module.vars.contains(n) || self.module.consts.contains(n) => Ok(e.clone()),
                    None => input(format!("unknown name {n}")),
                },
            },
            K::Let(ds, body) => {
                let mut env = env.clone();
                let mut kept = vec![];
                for d in ds {
                    let sub = if d.params.is_empty() && !d.recursive {
                        let v = self.apply_def(d, &env)?;
                        // It depends on the negations around it whether Apalache makes one value of it or several.
                        if v.ty == Ty::Bool && has_gen(&v) {
                            return unsupported(UNNAMED_GEN);
                        }
                        // Boolean definitions stay in place: they can be actions, or have quantifiers that need a witness.
                        let atom = !matches!(v.k, K::Op(..) | K::Let(..));
                        let first = d.name.starts_with(MATCHED) && self.may_assert(&v);
                        if !first && (atom || has_prime(&v) || v.ty == Ty::Bool) {
                            Sub::Ex(v)
                        } else {
                            let n = self.fresh(&d.name);
                            Sub::Ex(self.share(n, v, first, &mut kept))
                        }
                    } else {
                        Sub::Op(d.clone(), env.clone())
                    };
                    env = bind(&env, d.name.clone(), sub);
                }
                let b = self.go(body, &env)?;
                Ok(if kept.is_empty() { b } else { mk(ty.clone(), K::Let(kept, b)) })
            }
            K::Op(o, a) => match &**o {
                // A nullary LET definition is applied to nothing, but may be computed already.
                "OPER_APP" if a.len() == 1 && matches!(a[0].k, K::Name(_)) => self.go(&a[0], env),
                "OPER_APP" => self.call(ty, a, env),
                "LABEL" | "Apalache!Skolem" | "Apalache!Expand" | "Apalache!ConstCardinality" | "Apalache!<:" => {
                    self.go(&a[0], env)
                }
                "EXISTS3" | "FORALL3" | "CHOOSE3" | "SET_FILTER" => {
                    let set = self.go(&a[1], env)?;
                    let (v, inner) = self.bound(&a[0], env)?;
                    let body = self.go(&a[2], &inner)?;
                    Ok(mk(ty.clone(), K::Op(o.clone(), vec![v, set, body])))
                }
                "SET_MAP" | "FUN_CTOR" => {
                    let mut args = vec![e.clone()];
                    let mut inner = env.clone();
                    for p in a[1..].chunks(2) {
                        let set = self.go(&p[1], env)?;
                        let (v, i2) = self.bound(&p[0], &inner)?;
                        inner = i2;
                        args.extend([v, set]);
                    }
                    args[0] = self.go(&a[0], &inner)?;
                    Ok(mk(ty.clone(), K::Op(o.clone(), args)))
                }
                // op, start, set or sequence => acc, x, body, start, set or sequence
                "Apalache!ApaFoldSet" | "Apalache!ApaFoldSeqLeft" | FOLD_RIGHT | "Apalache!Repeat" => {
                    let (start, over) = if &**o == "Apalache!Repeat" { (&a[2], &a[1]) } else { (&a[1], &a[2]) };
                    let elem = match &over.ty {
                        Ty::Set(t) | Ty::Seq(t) => (**t).clone(),
                        Ty::Int => Ty::Int,
                        t => t.clone(),
                    };
                    let mut params = [("acc", start.ty.clone()), ("x", elem)];
                    if &**o == FOLD_RIGHT {
                        params.reverse();
                    }
                    let (mut ns, body) = self.abstraction(&a[0], &params, env)?;
                    if &**o == FOLD_RIGHT {
                        ns.reverse();
                    }
                    let (start, over) = (self.go(start, env)?, self.go(over, env)?);
                    ns.extend([body, start, over]);
                    Ok(mk(ty.clone(), K::Op(o.clone(), ns)))
                }
                "Apalache!MkSeq" => {
                    let n = self.go(&a[0], env)?;
                    let (mut ns, body) = self.abstraction(&a[1], &[("i", Ty::Int)], env)?;
                    ns.extend([body, n]);
                    Ok(mk(ty.clone(), K::Op(o.clone(), ns)))
                }
                "Sequences!SelectSeq" => {
                    let s = self.go(&a[0], env)?;
                    let elem = if let Ty::Seq(t) = &s.ty { (**t).clone() } else { s.ty.clone() };
                    let (mut ns, body) = self.abstraction(&a[1], &[("x", elem)], env)?;
                    ns.extend([body, s]);
                    Ok(mk(ty.clone(), K::Op(o.clone(), ns)))
                }
                "EXISTS2" | "FORALL2" | "CHOOSE2" => unsupported("quantifiers without a set (`\\E x: P`)"),
                "PRIME" => {
                    let x = self.go(&a[0], env)?;
                    self.next_state(&x)
                }
                // Refused here, and not where its value is needed, since that place is maybe never reached.
                "ENABLED" => unsupported("ENABLED (in Quint: enabled)"),
                "UNCHANGED" => {
                    let x = self.go(&a[0], env)?;
                    self.unchanged(&x)
                }
                KEEP_OR | MUST_CHANGE => {
                    // It can have others inside, also from a LET definition or an argument.
                    let act = without_brackets(&self.go(&a[0], env)?);
                    let mut v = self.go(&a[1], env)?;
                    if let Some(e) = self.only_variables(&v) {
                        v = e;
                    } else if self.module.quint {
                        let o = if &**o == KEEP_OR { "orKeep" } else { "mustChange" };
                        return unsupported(format!(
                            "{o} with something else than variables. Other values can stay the same although a variable changes, \
                             so write a variable or a tuple of them, as in `{o}((x, y))`"
                        ));
                    }
                    let same = self.unchanged(&v)?;
                    let e = if &**o == KEEP_OR {
                        op(Ty::Bool, "OR", vec![act, same])
                    } else {
                        op(Ty::Bool, "AND", vec![act, op(Ty::Bool, "NOT", vec![same])])
                    };
                    Ok(if self.brackets { op(Ty::Bool, o, vec![e]) } else { e })
                }
                _ => {
                    let args = a.iter().map(|x| self.go(x, env)).collect::<Res<_>>()?;
                    Ok(mk(ty.clone(), K::Op(o.clone(), args)))
                }
            },
            _ => Ok(e.clone()),
        }
    }

    /// `e` without other names, if it is a variable or a tuple or a record of them. For one variable, `Set(x)` and `[x]` say the same.
    fn only_variables(&self, e: &E) -> Option<E> {
        match &e.k {
            K::Name(n) if self.module.vars.contains(n) => Some(e.clone()),
            K::Name(n) => self.only_variables(self.shared.get(n)?),
            K::Op(o, a) if &**o == "SET_ENUM" && a.len() == 1 => self.only_variables(&a[0]),
            K::Op(o, a) if matches!(&**o, "TUPLE" | "RECORD") => {
                let is_name = |i: usize| &**o == "RECORD" && i % 2 == 0;
                let part = |(i, x): (usize, &E)| if is_name(i) { Some(x.clone()) } else { self.only_variables(x) };
                let parts = a.iter().enumerate().map(part).collect::<Option<Vec<_>>>()?;
                Some(mk(e.ty.clone(), K::Op(o.clone(), parts)))
            }
            _ => None,
        }
    }

    fn unchanged(&self, e: &E) -> Res<E> {
        if let Some(("TUPLE", a)) = e.as_op() {
            let parts = a.iter().map(|x| self.unchanged(x)).collect::<Res<Vec<_>>>()?;
            return Ok(op(Ty::Bool, "AND", parts));
        }
        Ok(op(Ty::Bool, "EQ", vec![self.next_state(e)?, e.clone()]))
    }

    /// The value of a preprocessed expression in the next state.
    fn next_state(&self, e: &E) -> Res<E> {
        match &e.k {
            K::Name(n) if self.module.vars.contains(n) => Ok(op(e.ty.clone(), "PRIME", vec![e.clone()])),
            K::Name(n) if self.stateful.contains(n) => {
                unsupported(format!("the prime of the LET definition or argument {n}, which depends on the state"))
            }
            K::Op(o, _) if &**o == "constant" => Ok(e.clone()),
            K::Op(o, _) if &**o == "PRIME" => input("two primes on one expression"),
            K::Op(o, _) if is_temporal_operator(o) => input("a prime on a temporal formula"),
            K::Op(o, a) => {
                let a = a.iter().map(|x| self.next_state(x)).collect::<Res<_>>()?;
                Ok(mk(e.ty.clone(), K::Op(o.clone(), a)))
            }
            K::Let(ds, b) => {
                // These definitions are inside of the primed expression, so they move to the next state with it.
                let own: HashSet<_> = ds.iter().map(|d| d.name.clone()).collect();
                if own.iter().any(|n| self.stateful.contains(n)) {
                    return unsupported("the prime of an expression with a LET definition that depends on the state");
                }
                Ok(mk(e.ty.clone(), K::Let(ds.clone(), self.next_state(b)?)))
            }
            _ => Ok(e.clone()),
        }
    }
}

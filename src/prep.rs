//! Preprocessing: applies the user's operators, gives each bound name a name of its own, and moves primes
//! down to the state variables. In Apalache, this is spread over the passes Desugarer, Inline and Priming.
//! It takes an expression as it was written (`ir::Ex`) and returns one for the rest of rapalache (`prepared::Ex`).

use crate::ir::{self, Module, K as Raw};
use crate::prepared::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What a name stands for while operators are applied.
#[derive(Clone)]
enum Sub {
    /// An expression that is already preprocessed.
    Ex(E),
    /// An operator together with the names that its body can see.
    Op(Rc<ir::Def>, Env),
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
fn instance(d: &Rc<ir::Def>, ty: &Ty) -> Res<Rc<ir::Def>> {
    if d.unreadable().is_none() && !d.ty.result().fits(ty.result()) {
        return input(format!("{} is used with another type than it has", d.name));
    }
    Ok(d.instance(ty).unwrap_or_else(|| d.clone()))
}

pub struct Prep<'a> {
    module: &'a Module,
    defs: HashMap<Rc<str>, Rc<ir::Def>>,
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
    /// Mark `[A]_v` and `<A>_v`, see `K::Bracket`.
    brackets: bool,
}

const UNNAMED_GEN: &str = "Gen inside of another expression, since Apalache can make several values of it. \
                           Give it a name first, as in `\\E x \\in { Gen(3) }: P(x)`";

const MAX_DEPTH: usize = 2_000;

/// The name of the value of a `match` starts with this.
pub const MATCHED: &str = "match!";

/// `e` without the marks of `K::Bracket`.
fn without_brackets(e: &E) -> E {
    match &e.k {
        K::Bracket(_, x) => without_brackets(x),
        _ if !has_prime(e) => e.clone(),
        _ => e.map(&mut without_brackets),
    }
}

/// Is it cheaper to repeat this than to give it a name?
fn is_atom(e: &Ex) -> bool {
    !matches!(e.k, K::Op(..)) && !e.any_part(&mut |_| true)
}

fn wrong<T>(what: &str) -> Res<T> {
    input(format!("{what} with other arguments than it has"))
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
        let is_gen = |e: &E| matches!(e.as_op(), Some((Op::Gen, [n])) if !has_gen(n));
        let is_variable = |e: &E| match &e.k {
            K::Next(_) => true,
            K::Name(n) => self.module.vars.contains(n) || self.module.consts.contains(n),
            _ => false,
        };
        match &e.k {
            K::Let(ds, b) if ds.iter().all(|d| !has_gen(&d.body) || is_gen(&d.body)) => self.named_gen(b),
            K::Op(o, a) => match (*o, &a[..]) {
                (Op::And | Op::Or | Op::Not | Op::Implies, _) => a.iter().try_for_each(|x| self.named_gen(x)),
                (Op::If, [c, x, y]) if !has_gen(c) => self.named_gen(x).and(self.named_gen(y)),
                (Op::Eq, [x, g]) if is_variable(x) && is_gen(g) => Ok(()),
                _ => unsupported(UNNAMED_GEN),
            },
            K::Each(Each::Exists | Each::Forall, _, s, b) if !has_gen(s) || matches!(s.as_op(), Some((Op::Set, [g])) if is_gen(g)) => self.named_gen(b),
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

    pub fn expr(&mut self, e: &ir::E) -> Res<E> {
        self.go(e, &None)
    }

    /// Reads `names` in the next state. An initial predicate `x = 1` becomes the action `x' = 1`.
    pub fn prime_names(&self, e: &E, names: &HashSet<Rc<str>>) -> E {
        match &e.k {
            K::Name(n) if names.contains(n) => mk(e.ty.clone(), K::Next(n.clone())),
            // Shared, so it has to stay the same expression. With --cinit, it can mention a CONSTANT.
            K::Constant(x) if !mentions(x, names) => e.clone(),
            // Each case of --cinit gives its own values to the constants, so this is not the same in all of them.
            K::Constant(x) => self.prime_names(x, names),
            _ => e.map(&mut |x| self.prime_names(x, names)),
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
        mentions(e, &self.stateful)
    }

    fn apply_def(&mut self, d: &Rc<ir::Def>, env: &Env) -> Res<E> {
        if d.recursive {
            return unsupported(format!("the recursive operator {}", d.name));
        }
        if let Some(why) = d.unreadable() {
            return unsupported(format!("{} ({why})", d.name));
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
    fn global(&mut self, d: &Rc<ir::Def>) -> Res<E> {
        if let Some(e) = self.constant.get(&(d.name.clone(), d.ty.clone())) {
            return Ok(e.clone());
        }
        let e = self.apply_def(d, &None)?;
        if is_atom(&e) || e.ty == Ty::Bool || has_prime(&e) || has_choice(&e) || self.mentions_state(&e) {
            return Ok(e);
        }
        let e = mk(e.ty.clone(), K::Constant(e));
        self.constant.insert((d.name.clone(), d.ty.clone()), e.clone());
        Ok(e)
    }

    /// Applies an operator argument to fresh names, for the operators that call it for each element.
    /// Returns the names and the body.
    fn abstraction<const N: usize>(&mut self, f: &ir::E, params: [(&str, Ty); N], env: &Env) -> Res<([Rc<str>; N], E)> {
        let Sub::Op(d, denv) = self.as_operator(f, env)? else { unreachable!() };
        if d.params.len() != params.len() || d.params.iter().any(|p| p.1 > 0) {
            return input(format!("{} should have {} parameters", d.name, params.len()));
        }
        let mut inner = denv;
        let names = params.each_ref().map(|(n, _)| self.fresh(n));
        for ((p, _), (n, (_, ty))) in d.params.iter().zip(names.iter().zip(params)) {
            inner = bind(&inner, p.clone(), Sub::Ex(name(ty, n)));
        }
        let body = self.apply_def(&d, &inner)?;
        Ok((names, body))
    }

    /// An argument for a higher-order parameter: the name of an operator, or a LAMBDA.
    fn as_operator(&mut self, e: &ir::E, env: &Env) -> Res<Sub> {
        match &e.k {
            Raw::Name(n) => match find(env, n) {
                Some(Sub::Op(d, denv)) => Ok(Sub::Op(instance(&d, &e.ty)?, denv)),
                _ => match self.defs.get(n) {
                    Some(d) => Ok(Sub::Op(instance(d, &e.ty)?, None)),
                    None => unsupported(format!("{n} as an operator")),
                },
            },
            Raw::Let(ds, b) => {
                let mut env = env.clone();
                for d in ds {
                    env = bind(&env, d.name.clone(), Sub::Op(d.clone(), env.clone()));
                }
                self.as_operator(b, &env)
            }
            _ => unsupported("this kind of operator argument"),
        }
    }

    fn call(&mut self, ty: &Ty, f: &ir::E, args: &[ir::E], env: &Env) -> Res<E> {
        let Sub::Op(d, denv) = self.as_operator(f, env)? else { unreachable!() };
        if d.unreadable().is_some() {
            return self.apply_def(&d, &None); // says why it is not supported
        }
        if d.params.len() != args.len() {
            return input(format!("{} is called with {} arguments", d.name, args.len()));
        }
        let mut inner = denv;
        let mut shared = vec![];
        for ((p, arity), a) in d.params.iter().zip(args) {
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
                let atom = is_atom(&a);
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
    fn bind_pattern(&mut self, pat: &ir::E, value: E, env: &Env) -> Res<Env> {
        match &pat.k {
            Raw::Name(n) => Ok(bind(env, n.clone(), Sub::Ex(value))),
            Raw::Op(Syntax::Op(Op::Tuple), ps) => {
                let mut env = env.clone();
                for (i, p) in ps.iter().enumerate() {
                    let idx = mk(Ty::Int, K::Int((i + 1).to_string()));
                    let part = op(p.ty.clone(), Op::Apply, vec![value.clone(), idx]);
                    env = self.bind_pattern(p, part, &env)?;
                }
                Ok(env)
            }
            _ => unsupported("this kind of bound variable"),
        }
    }

    fn bound(&mut self, pat: &ir::E, env: &Env) -> Res<(Rc<str>, Env)> {
        let n = self.fresh(pat.as_name().map_or("t", |n| n));
        let env = self.bind_pattern(pat, name(pat.ty.clone(), &n), env)?;
        Ok((n, env))
    }

    fn go(&mut self, e: &ir::E, env: &Env) -> Res<E> {
        let ty = &e.ty;
        match &e.k {
            Raw::Name(n) => match find(env, n) {
                Some(Sub::Ex(x)) => Ok(x),
                Some(Sub::Op(d, denv)) if d.params.is_empty() => self.apply_def(&instance(&d, ty)?, &denv),
                Some(Sub::Op(..)) => unsupported(format!("the operator {n} as a value")),
                None => match self.defs.get(n).cloned() {
                    Some(d) if d.params.is_empty() => self.global(&instance(&d, ty)?),
                    Some(_) => unsupported(format!("the operator {n} as a value")),
                    None if self.module.vars.contains(n) || self.module.consts.contains(n) => Ok(name(ty.clone(), n)),
                    None => input(format!("unknown name {n}")),
                },
            },
            Raw::Let(ds, body) => {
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
                        let atom = is_atom(&v);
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
            Raw::Op(Syntax::Op(o), a) => {
                if !o.takes(a.len()) {
                    return wrong(o.name());
                }
                let args = a.iter().map(|x| self.go(x, env)).collect::<Res<_>>()?;
                Ok(op(ty.clone(), *o, args))
            }
            Raw::Op(Syntax::Form(f), a) => self.form(*f, a, ty, env),
            Raw::Int(i) => Ok(mk(ty.clone(), K::Int(i.clone()))),
            Raw::Bool(b) => Ok(mk(ty.clone(), K::Bool(*b))),
            Raw::Str(s) => Ok(mk(ty.clone(), K::Str(s.clone()))),
            Raw::IntSet => Ok(mk(ty.clone(), K::IntSet)),
            Raw::NatSet => Ok(mk(ty.clone(), K::NatSet)),
            Raw::BoolSet => Ok(mk(ty.clone(), K::BoolSet)),
            Raw::StrSet => Ok(mk(ty.clone(), K::StrSet)),
        }
    }

    fn form(&mut self, f: Form, a: &[ir::E], ty: &Ty, env: &Env) -> Res<E> {
        let k = match (f, a) {
            // A nullary LET definition is applied to nothing, but may be computed already.
            (Form::OperApp, [x]) if x.as_name().is_some() => return self.go(x, env),
            (Form::OperApp, [f, args @ ..]) => return self.call(ty, f, args, env),
            (Form::OperApp, _) => return wrong("the use of an operator"),
            (Form::Label | Form::Skolem | Form::Expand | Form::ConstCardinality | Form::TypeHint, [x, ..]) => return self.go(x, env),
            (Form::Label | Form::Skolem | Form::Expand | Form::ConstCardinality | Form::TypeHint, _) => return wrong("a hint"),
            (Form::Each(Each::Exists | Each::Forall), _) if *ty != Ty::Bool => return input("a quantifier that is not Boolean"),
            (Form::Each(o), [x, s, body]) => {
                let set = self.go(s, env)?;
                let (x, inner) = self.bound(x, env)?;
                K::Each(o, x, set, self.go(body, &inner)?)
            }
            (Form::Each(_), _) => return wrong("a quantifier, CHOOSE or a filter"),
            (Form::Build(o), [body, sets @ ..]) if sets.len() % 2 == 0 => {
                let (mut names, mut inner) = (vec![], env.clone());
                for p in sets.chunks(2) {
                    let set = self.go(&p[1], env)?;
                    let (x, more) = self.bound(&p[0], &inner)?;
                    inner = more;
                    names.push((x, set));
                }
                K::Build(o, self.go(body, &inner)?, names)
            }
            (Form::Build(_), _) => return wrong("a set or a function with a value for each element"),
            (Form::Fold(kind), [f, y, z]) => {
                let (start, over) = if kind == Fold::Repeat { (z, y) } else { (y, z) };
                let elem = match &over.ty {
                    Ty::Set(t) | Ty::Seq(t) => (**t).clone(),
                    t => t.clone(),
                };
                let (acc, x) = (("acc", start.ty.clone()), ("x", elem));
                let ([acc, x], body) = if kind == Fold::Right {
                    let ([x, acc], body) = self.abstraction(f, [x, acc], env)?;
                    ([acc, x], body)
                } else {
                    self.abstraction(f, [acc, x], env)?
                };
                K::Fold(Box::new(Folded { kind, acc, x, body, start: self.go(start, env)?, over: self.go(over, env)? }))
            }
            (Form::Fold(_), _) => return wrong("a fold"),
            (Form::MkSeq, [n, f]) => {
                let n = self.go(n, env)?;
                let ([x], body) = self.abstraction(f, [("i", Ty::Int)], env)?;
                K::MkSeq { x, body, n }
            }
            (Form::MkSeq, _) => return wrong("MkSeq"),
            (Form::Select, [s, f]) => {
                let seq = self.go(s, env)?;
                let elem = if let Ty::Seq(t) = &seq.ty { (**t).clone() } else { seq.ty.clone() };
                let ([x], body) = self.abstraction(f, [("x", elem)], env)?;
                K::Select { x, body, seq }
            }
            (Form::Select, _) => return wrong("SelectSeq"),
            (Form::ExistsAny | Form::ForallAny | Form::ChooseAny, _) => return unsupported("quantifiers without a set (`\\E x: P`)"),
            (Form::Prime, [x]) => {
                let x = self.go(x, env)?;
                return self.next_state(&x);
            }
            (Form::Prime, _) => return wrong("a prime"),
            // Refused here, and not where its value is needed, since that place is maybe never reached.
            (Form::Enabled, _) => return unsupported("ENABLED (in Quint: enabled)"),
            (Form::Unchanged, [x]) => {
                let x = self.go(x, env)?;
                return self.unchanged(&x);
            }
            (Form::Unchanged, _) => return wrong("UNCHANGED"),
            (Form::Bracket(o), [act, v]) => {
                // It can have others inside, also from a LET definition or an argument.
                let act = without_brackets(&self.go(act, env)?);
                let mut v = self.go(v, env)?;
                if let Some(e) = self.only_variables(&v) {
                    v = e;
                } else if self.module.quint {
                    let o = if o == Bracket::KeepOr { "orKeep" } else { "mustChange" };
                    return unsupported(format!(
                        "{o} with something else than variables. Other values can stay the same although a variable changes, \
                         so write a variable or a tuple of them, as in `{o}((x, y))`"
                    ));
                }
                let same = self.unchanged(&v)?;
                let e = match o {
                    Bracket::KeepOr => op(Ty::Bool, Op::Or, vec![act, same]),
                    Bracket::MustChange => op(Ty::Bool, Op::And, vec![act, op(Ty::Bool, Op::Not, vec![same])]),
                };
                if !self.brackets {
                    return Ok(e);
                }
                K::Bracket(o, e)
            }
            (Form::Bracket(_), _) => return wrong("[A]_v or <A>_v"),
            (Form::Unreadable, _) => return unsupported("a definition that could not be read"),
        };
        Ok(mk(ty.clone(), k))
    }

    /// `e` without other names, if it is a variable or a tuple or a record of them. For one variable, `Set(x)` and `[x]` say the same.
    fn only_variables(&self, e: &E) -> Option<E> {
        match &e.k {
            K::Name(n) if self.module.vars.contains(n) => Some(e.clone()),
            K::Name(n) => self.only_variables(self.shared.get(n)?),
            K::Op(Op::Set, a) if a.len() == 1 => self.only_variables(&a[0]),
            K::Op(o, a) if matches!(o, Op::Tuple | Op::Record) => {
                let is_name = |i: usize| *o == Op::Record && i % 2 == 0;
                let part = |(i, x): (usize, &E)| if is_name(i) { Some(x.clone()) } else { self.only_variables(x) };
                let parts = a.iter().enumerate().map(part).collect::<Option<Vec<_>>>()?;
                Some(mk(e.ty.clone(), K::Op(*o, parts)))
            }
            _ => None,
        }
    }

    fn unchanged(&self, e: &E) -> Res<E> {
        if let Some((Op::Tuple, a)) = e.as_op() {
            let parts = a.iter().map(|x| self.unchanged(x)).collect::<Res<Vec<_>>>()?;
            return Ok(op(Ty::Bool, Op::And, parts));
        }
        Ok(op(Ty::Bool, Op::Eq, vec![self.next_state(e)?, e.clone()]))
    }

    /// The value of a preprocessed expression in the next state.
    fn next_state(&self, e: &E) -> Res<E> {
        match &e.k {
            K::Name(n) if self.module.vars.contains(n) => Ok(mk(e.ty.clone(), K::Next(n.clone()))),
            K::Name(n) if self.stateful.contains(n) => {
                unsupported(format!("the prime of the LET definition or argument {n}, which depends on the state"))
            }
            K::Constant(_) => Ok(e.clone()),
            K::Next(_) => input("two primes on one expression"),
            K::Op(Op::Temporal(_), _) => input("a prime on a temporal formula"),
            K::Let(ds, b) => {
                // These definitions are inside of the primed expression, so they move to the next state with it.
                if ds.iter().any(|d| self.stateful.contains(&d.name)) {
                    return unsupported("the prime of an expression with a LET definition that depends on the state");
                }
                Ok(mk(e.ty.clone(), K::Let(ds.clone(), self.next_state(b)?)))
            }
            _ => e.try_map(&mut |x| self.next_state(x)),
        }
    }
}

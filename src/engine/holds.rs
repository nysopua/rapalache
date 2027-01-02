//! When does a condition hold, and when does an `assert` fail?

use super::eval::literal_name;
use super::*;

/// A `CASE` with Boolean arms. As in Apalache, all arms count, even if their guards overlap.
pub fn case_as_or(o: Op, a: &[E]) -> E {
    let (arms, other) = if o == Op::Case { (a, None) } else { (&a[1..], Some(&a[0])) };
    let mut d: Vec<E> = arms.chunks(2).map(|p| op(Ty::Bool, Op::And, p.to_vec())).collect();
    if let Some(x) = other {
        let none = arms.chunks(2).map(|p| op(Ty::Bool, Op::Not, vec![p[0].clone()]));
        d.push(op(Ty::Bool, Op::And, none.chain([x.clone()]).collect()));
    }
    op(Ty::Bool, Op::Or, d)
}

/// Refuses a condition with `Gen`, if it decides whether an `assert` is evaluated. The solver only looks for one value of it,
/// but the next part of `(\E x \in {Gen(1)}: P(x)) \/ A` counts if P holds for none.
fn decides(e: &E) -> Res<()> {
    if has_gen(e) { unsupported("an assert after a condition with Gen, such as `or { ..generate(1).., assert(x) }`") } else { Ok(()) }
}

impl Engine {
    /// When does an `assert` in `e` fail, if the parts of `e` are evaluated in their order, as `quint run` does it?
    ///
    /// The doubt is only about this question. So there is none about a part that is not evaluated.
    pub fn fails(&mut self, e: &E, env: &Env) -> Res<Vague<Bool>> {
        let never = || Vague::sure(t(false));
        if !self.may_assert(e) {
            return Ok(never());
        }
        let (o, a) = match &e.k {
            K::Let(ds, b) => {
                let env = bind_defs(env, ds);
                return Ok(Vague::or(vec![self.fails_first(ds, &env)?, self.fails(b, &env)?]));
            }
            K::Op(o, a) => (*o, &a[..]),
            // A definition is evaluated where it is used.
            K::Name(n) => match slot(env, n) {
                Some(Slot::Lazy(d, env, _, known, _)) => {
                    if known.get().is_none() {
                        let _ = known.set(self.fails(d, env)?);
                    }
                    return Ok(known.get().unwrap().clone());
                }
                _ => return Ok(never()),
            },
            K::Each(_, x, s, p) => return self.fails_for(&[(x, s)], p, env),
            K::Build(_, p, over) => return self.fails_for(&over.iter().map(|(x, s)| (x, s)).collect::<Vec<_>>(), p, env),
            K::Fold(f) => return self.fails_around(&f.body, &[&f.start, &f.over], env),
            K::MkSeq { body, n: x, .. } | K::Select { body, seq: x, .. } => return self.fails_around(body, &[x], env),
            K::Constant(x) => return self.fails(x, &None),
            K::Bracket(_, x) => return self.fails(x, env),
            _ => return Ok(never()),
        };
        match (o, a) {
            (Op::Assert, [x]) => Ok(Vague::or(vec![self.fails(x, env)?, self.watch(|e| e.holds(x, env, true, false))?])),
            (Op::And | Op::Or | Op::Implies, _) => {
                let (mut all, mut before) = (vec![], Vague::sure(t(true)));
                for (i, x) in a.iter().enumerate() {
                    let f = self.fails(x, env)?;
                    all.push(Vague::and(vec![before.clone(), f]));
                    if !a[i + 1..].iter().any(|y| self.may_assert(y)) {
                        break;
                    }
                    decides(x)?;
                    // The next part counts if this one does not decide the result.
                    let go_on = self.watch(|e| e.holds(x, env, o == Op::Or || (o == Op::Implies && i > 0), false))?;
                    before = Vague::and(vec![before, go_on]);
                }
                Ok(Vague::or(all))
            }
            (Op::If, [c, x, y]) => {
                let f = self.fails(c, env)?;
                if !self.may_assert(x) && !self.may_assert(y) {
                    return Ok(f);
                }
                decides(c)?;
                let yes = self.watch(|e| e.holds(c, env, false, false))?;
                let no = yes.not();
                let (x, y) = (self.fails(x, env)?, self.fails(y, env)?);
                Ok(Vague::or(vec![f, Vague::and(vec![yes, x]), Vague::and(vec![no, y])]))
            }
            // From `match`. The guards only compare tags.
            (Op::Case | Op::CaseOther, _) => {
                let (arms, other) = if o == Op::Case { (a, None) } else { (&a[1..], Some(&a[0])) };
                let (mut all, mut before) = (vec![], vec![]);
                for p in arms.chunks(2) {
                    let guard = self.watch(|e| e.holds(&p[0], env, false, false))?;
                    let mut now = before.clone();
                    now.extend([guard.clone(), self.fails(&p[1], env)?]);
                    all.push(Vague::and(now));
                    before.push(guard.not());
                }
                if let Some(x) = other {
                    before.push(self.fails(x, env)?);
                    all.push(Vague::and(before));
                }
                Ok(Vague::or(all))
            }
            // All arguments are evaluated. For `any`, each of them can be the first one.
            _ => self.fails_any(a, env),
        }
    }

    fn fails_any<'a>(&mut self, parts: impl IntoIterator<Item = &'a E>, env: &Env) -> Res<Vague<Bool>> {
        Ok(Vague::or(parts.into_iter().map(|x| self.fails(x, env)).collect::<Res<_>>()?))
    }

    /// `fails` for a body that is evaluated several times, one after another, and the parts that are evaluated before.
    fn fails_around(&mut self, body: &E, before: &[&E], env: &Env) -> Res<Vague<Bool>> {
        if self.may_assert(body) {
            return unsupported("an assert inside of a fold, or of select for a list");
        }
        self.fails_any(before.iter().copied(), env)
    }

    /// `fails` for the definitions that `quint run` evaluates before the body of the LET. They are in `env` already.
    pub fn fails_first(&mut self, defs: &[Rc<Def>], env: &Env) -> Res<Vague<Bool>> {
        let first: Vec<_> = defs.iter().filter(|d| self.settings.eager.contains(&d.name)).collect();
        let all = first.iter().map(|d| match slot(env, &d.name) {
            Some(Slot::Lazy(x, env, ..)) => self.fails(x, env),
            _ => unreachable!("a definition of this LET"),
        });
        Ok(Vague::or(all.collect::<Res<_>>()?))
    }

    /// `fails` for a body that is evaluated for each element. `sets` has the name and the set for each of them.
    pub(super) fn fails_for(&mut self, sets: &[(&Rc<str>, &E)], body: &E, env: &Env) -> Res<Vague<Bool>> {
        let [(x, s), rest @ ..] = sets else { return self.fails(body, env) };
        let mut all = vec![self.fails(s, env)?];
        if self.may_assert(body) || rest.iter().any(|(_, s)| self.may_assert(s)) {
            let (elems, doubt) = self
                .watch(|e| {
                    let s = e.lazy(s, env)?;
                    e.elems(s)
                })?
                .apart();
            // An element that is missing can make one fail.
            all.push(Vague::new(t(false), doubt));
            for (c, g) in elems {
                let f = self.fails_for(rest, body, &bind(env, x, c))?;
                all.push(Vague::and(vec![Vague::sure(g), f]));
            }
        }
        Ok(Vague::or(all))
    }

    pub fn may_assert(&self, e: &E) -> bool {
        has_assert(e) || mentions(e, &self.settings.asserted)
    }

    /// The truth of `e`, or of its negation if `neg`.
    ///
    /// With `witness`, the result is only used where it helps the solver if it is true. Then it is enough that an
    /// existential quantifier takes one element of the solver's choice, instead of trying each one (Skolemization).
    pub fn holds(&mut self, e: &E, env: &Env, neg: bool, witness: bool) -> Res<Bool> {
        let (o, a) = match &e.k {
            K::Bool(b) => return Ok(t(*b != neg)),
            K::Let(ds, b) => return self.holds(b, &bind_defs(env, ds), neg, witness),
            K::Op(o, a) => (*o, &a[..]),
            K::Each(o @ (Each::Exists | Each::Forall), x, s, p) => return self.quantifier(*o, (x, s, p), env, neg, witness),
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
                let (b, v) = this.watch(|e| e.holds(p, env, *n != neg, witness))?.apart();
                // Another part can decide it without a doubt.
                let decided = b.as_bool() == Some(!conj) && v.is_none();
                vague.push((b.clone(), v));
                if decided {
                    this.note(Doubt::of_parts(conj, &vague));
                    return Ok(b);
                }
                r.push(b);
            }
            this.note(Doubt::of_parts(conj, &vague));
            Ok(if conj { and(r) } else { or(r) })
        };
        let atom = match (o, a) {
            (Op::And, _) => return parts(self, true, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            (Op::Or | Op::Any, _) => return parts(self, false, &a.iter().map(|x| (x, false)).collect::<Vec<_>>()),
            (Op::Implies, [x, y]) => return parts(self, false, &[(x, true), (y, false)]),
            (Op::Not, [x]) => return self.holds(x, env, !neg, witness),
            (Op::Assert, [x]) => {
                let b = self.holds(x, env, false, false)?;
                if !self.settings.trust {
                    self.note(Doubt::missing(not(&b)));
                }
                b
            }
            (Op::OneArm, guards) => {
                self.arms(guards, true, env)?;
                t(true)
            }
            (Op::If, [c, x, y]) => {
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
            (Op::Case | Op::CaseOther, _) => {
                let guards: Vec<E> = if o == Op::Case { a } else { &a[1..] }.chunks(2).map(|p| p[0].clone()).collect();
                self.arms(&guards, o != Op::Case, env)?;
                return self.holds(&case_as_or(o, a), env, neg, witness);
            }
            (Op::Equiv, [x, y]) => {
                let (x, y) = (self.holds(x, env, false, false)?, self.holds(y, env, false, false)?);
                iff(&x, &y)
            }
            (Op::Eq | Op::Ne | Op::Assign, [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                let r = self.equal(x, y)?;
                if o == Op::Ne { not(&r) } else { r }
            }
            (Op::Compare(o), [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                self.compare(o, &x, &y)
            }
            (Op::In | Op::NotIn, [x, s]) => {
                let x = self.eval(x, env)?;
                let s = self.lazy(s, env)?;
                let r = self.member(x, s)?;
                if o == Op::NotIn { not(&r) } else { r }
            }
            (Op::SubsetEq, [x, y]) => {
                let (x, y) = (self.lazy(x, env)?, self.lazy(y, env)?);
                self.subset(x, y)?
            }
            (Op::IsFinite, [x]) => {
                let x = self.lazy(x, env)?;
                match self.is_finite(x) {
                    Some(b) => t(b),
                    None => return unsupported("the question whether this set is finite"),
                }
            }
            (Op::Distinct, _) => {
                let ids = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                let mut c = vec![];
                for (i, x) in ids.iter().enumerate() {
                    for y in &ids[..i] {
                        c.push(not(&self.equal(*x, *y)?));
                    }
                }
                and(c)
            }
            (Op::Apply | Op::Guess | Op::Gen | Op::Head | Op::VariantGetUnsafe | Op::Payload | Op::VariantGetOrElse, _) => {
                let c = self.eval(e, env)?;
                return self.truth(c, neg);
            }
            (Op::Unknown, [n, ..]) => return unsupported(format!("the operator {}", literal_name(n)?)),
            _ => return unsupported(format!("the operator {o} with {} arguments", a.len())),
        };
        Ok(if neg { not(&atom) } else { atom })
    }

    /// `holds` for a quantifier
    fn quantifier(&mut self, o: Each, (x, s, p): (&Rc<str>, &E, &E), env: &Env, neg: bool, witness: bool) -> Res<Bool> {
        let exists = (o == Each::Exists) != neg;
        if exists && witness {
            let Some((c, g)) = self.pick(s, env)? else { return Ok(t(false)) };
            if g.as_bool() == Some(false) {
                return Ok(g);
            }
            let b = self.under(&g, |e| e.holds(p, &bind(env, x, c), neg, true))?;
            return Ok(and([g, b]));
        }
        let s = self.lazy(s, env)?;
        let (mut r, mut vague) = (vec![], vec![]);
        for (c, g) in self.elems(s)? {
            self.spend(CHOICE)?;
            let (b, v) = self.watch(|e| e.holds(p, &bind(env, x, c), neg, witness))?.apart();
            let v = v.only_if(&g);
            let b = if exists { and([g, b]) } else { or([not(&g), b]) };
            let decided = b.as_bool() == Some(exists) && v.is_none();
            vague.push((b.clone(), v));
            if decided {
                self.note(Doubt::of_parts(!exists, &vague));
                return Ok(b);
            }
            r.push(b);
        }
        self.note(Doubt::of_parts(!exists, &vague));
        Ok(if exists { or(r) } else { and(r) })
    }

    pub(super) fn truth(&self, c: Id, neg: bool) -> Res<Bool> {
        match self.cell(c) {
            V::B(b) => Ok(if neg { not(b) } else { b.clone() }),
            _ => input(format!("{} is used as a Boolean", self.kind(c))),
        }
    }
}

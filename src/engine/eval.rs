//! The value of an expression.

use super::*;

pub(super) fn literal_name(e: &E) -> Res<&str> {
    match &e.k {
        K::Str(s) => Ok(s),
        _ => unsupported("a record field that is not a constant"),
    }
}

impl Engine {
    /// Calls `f` for each combination of possible elements of the sets in `args`: x1, S1, x2, S2, ...
    pub(super) fn product(
        &mut self,
        over: &[(Rc<str>, E)],
        env: &Env,
        f: &mut dyn FnMut(&mut Self, &Env, Bool) -> Res<()>,
    ) -> Res<()> {
        let mut sets = vec![];
        let mut size = 1usize;
        for (x, s) in over {
            let s = self.lazy(s, env)?;
            let es = self.elems(s)?;
            size = size.saturating_mul(es.len());
            sets.push((x.clone(), es));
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

    fn fold(&mut self, f: &Folded, env: &Env) -> Res<Id> {
        let (mut r, s) = (self.eval(&f.start, env)?, self.eval(&f.over, env)?);
        let steps: Vec<(Id, Bool)> = match f.kind {
            Fold::Set => {
                let es = self.elems(s)?;
                self.once(es)?
            }
            Fold::Repeat => {
                let V::I(n) = self.cell(s).clone() else { return input("Repeat needs a number") };
                self.interval(&Int::from_i64(1), &n)?
            }
            Fold::Left | Fold::Right => {
                let (xs, n) = self.sequence(s)?;
                let mut steps: Vec<_> = xs.into_iter().enumerate().map(|(i, x)| (x, self.below(i, &n))).collect();
                if f.kind == Fold::Right {
                    steps.reverse();
                }
                steps
            }
        };
        for (y, g) in steps {
            if g.as_bool() != Some(false) {
                let env = bind(&bind(env, &f.acc, r), &f.x, y);
                let more = self.under(&g, |e| e.eval(&f.body, &env))?;
                r = self.either(&g, more, r)?;
            }
        }
        Ok(r)
    }

    /// An element of the set, which the solver chooses. `choose`: as CHOOSE, which always gives the same one
    fn an_element(&mut self, set: Id, ty: &Ty, choose: bool) -> Res<Id> {
        let es = self.elems(set)?;
        if es.is_empty() {
            return self.unspecified(None, ty, t(true));
        }
        // The last choice is for the empty set. Then nothing is known about the result.
        let empty = and(es.iter().map(|x| not(&x.1)));
        let cells: Vec<Id> = es.iter().map(|x| x.0).collect();
        let any = self.unspecified(self.largest(&cells), ty, empty.clone())?;
        let o = self.oracle(es.len() + 1);
        let ok = o.iter().zip(es.iter().map(|x| x.1.clone()).chain([empty]));
        let ok = or(ok.map(|(o, g)| and([o.clone(), g])));
        self.side.push(ok);
        let cells: Vec<Id> = cells.into_iter().chain([any]).collect();
        let r = self.merge(&o, &cells)?;
        if choose && es.len() > 1 {
            self.seen.guessed = true;
            if self.settings.strict {
                // With several candidates, TLA+ does not say which one it is.
                let mut others = vec![];
                for (c, g) in &es {
                    others.push(and([g.clone(), not(&self.equal(*c, r)?)]));
                }
                self.guess(or(others));
            }
        }
        Ok(r)
    }

    /// The value of a definition, which can be used in several places.
    fn named(&mut self, e: &E, env: &Env) -> Res<Id> {
        let v = self.lazy(e, env)?;
        if self.is_steady_set(v) { Ok(v) } else { self.settle(v) }
    }

    pub(super) fn lookup(&mut self, n: &Rc<str>, env: &Env) -> Res<Id> {
        let mut e = env;
        while let Some(b) = e {
            if b.name == *n {
                return match &b.slot {
                    Slot::Cell(v) => Ok(self.take(v.clone())),
                    Slot::Lazy(x, env, cache, ..) => {
                        if cache.get().is_none() {
                            let r = self.watch(|e| e.named(x, env))?;
                            let _ = cache.set(r);
                        }
                        Ok(self.take(cache.get().unwrap().clone()))
                    }
                };
            }
            e = &b.next;
        }
        if let Some(id) = self.at.cur.get(n).or_else(|| self.consts.get(n)) {
            return Ok(*id);
        }
        input(format!("{n} has no value here (a CONSTANT needs --cinit)"))
    }

    pub fn eval(&mut self, e: &E, env: &Env) -> Res<Id> {
        let v = self.lazy(e, env)?;
        self.settle(v)
    }

    /// `eval`, but a set stays as it was written. See `sets`.
    pub(super) fn lazy(&mut self, e: &E, env: &Env) -> Res<Id> {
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
            K::Next(n) => {
                if let Some(v) = self.at.vague_next.get(n).cloned() {
                    self.note(v);
                }
                return match self.at.next.get(n) {
                    Some(id) => Ok(*id),
                    None => input(format!("{n}' has no value here")),
                };
            }
            K::Constant(x) => {
                let key = Rc::as_ptr(e);
                let known = match self.results.constants.get(&key) {
                    Some((_, known)) => known.clone(),
                    None => {
                        let known = self.watch(|e| e.named(x, &None))?;
                        self.results.constants.insert(key, (e.clone(), known.clone()));
                        known
                    }
                };
                return Ok(self.take(known));
            }
            K::Let(ds, b) => return self.lazy(b, &bind_defs(env, ds)),
            K::Each(Each::Exists | Each::Forall, ..) => {
                let b = self.holds(e, env, false, false)?;
                return Ok(self.boolean(b));
            }
            K::Each(Each::Filter, x, s, p) => return self.filter(x, s, p, env),
            K::Each(Each::Choose, x, s, p) => {
                let s = self.filter(x, s, p, env)?;
                return self.an_element(s, &e.ty, true);
            }
            K::Build(Build::Map, body, over) => return self.image(body, over, env),
            K::Build(Build::Fun, body, over) => {
                let mut ps = vec![];
                self.product(over, env, &mut |this, env, g| {
                    let ks = over.iter().map(|(n, _)| this.lookup(n, env)).collect::<Res<Vec<_>>>()?;
                    let k = if ks.len() == 1 { ks[0] } else { this.add(V::Tup(ks)) };
                    ps.push((k, this.under(&g, |e| e.eval(body, env))?, g));
                    Ok(())
                })?;
                return self.function(ps);
            }
            K::Fold(f) => return self.fold(f, env),
            K::MkSeq { x, body, n } => {
                let n = self.integer(n, env)?;
                // The places after the end have elements as well, which do not matter.
                let places = self.interval(&Int::from_i64(1), &n)?;
                let mut xs = vec![];
                for (i, g) in places {
                    xs.push(self.under(&g, |e| e.eval(body, &bind(env, x, i)))?);
                }
                let (zero, all) = (Int::from_i64(0), Int::from_u64(xs.len() as u64));
                let n = ite_int(&self.compare(Compare::Lt, &n, &zero), &zero, &n);
                // Only a number that TLA+ does not specify can be greater than its limits.
                let n = ite_int(&self.compare(Compare::Lt, &all, &n), &all, &n);
                return Ok(self.add_seq(xs, n));
            }
            K::Select { x, body, seq } => {
                let s = self.eval(seq, env)?;
                let (xs, n) = self.sequence(s)?;
                let mut r = self.add(V::Seq(vec![], Int::from_i64(0)));
                for (i, y) in xs.into_iter().enumerate() {
                    let here = self.below(i, &n);
                    let g = self.under(&here, |e| e.holds(body, &bind(env, x, y), false, false))?;
                    let g = and([here, g]);
                    let more = self.append(r, y)?;
                    r = self.either(&g, more, r)?;
                }
                return Ok(r);
            }
            K::Bracket(..) => return unsupported("[A]_v or <A>_v in another place than after [] or <>"),
            K::Op(o, a) => (*o, &a[..]),
        };
        if let Some(s) = self.set_operator(o, a, env)? {
            return Ok(s);
        }
        Ok(match (o, a) {
            (Op::Arith(o), [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let r = self.arith(o, &x, &y)?;
                self.add(V::I(r))
            }
            (Op::Quotient | Op::Remainder, [x, y]) => {
                let (x, y) = (self.integer(x, env)?, self.integer(y, env)?);
                let r = self.divide(o == Op::Quotient, &x, &y, |e| [&a[0], &a[1]].iter().any(|x| is_steady(x, env, &e.consts)))?;
                self.add(V::I(r))
            }
            (Op::Negate, [x]) => {
                let x = self.integer(x, env)?;
                let r = self.arith(Arith::Minus, &Int::from_i64(0), &x)?;
                self.add(V::I(r))
            }
            (Op::If, [c, x, y]) if e.ty != Ty::Bool => {
                let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.lazy(x, env),
                    Some(false) => return self.lazy(y, env),
                    None => (),
                }
                let x = self.under(&c, |e| e.lazy(x, env))?;
                let y = self.under(&not(&c), |e| e.lazy(y, env))?;
                self.merge(&[c.clone(), not(&c)], &[x, y])?
            }
            (Op::Case | Op::CaseOther, _) if e.ty != Ty::Bool => {
                // As in Apalache: the first arm whose guard holds, or else OTHER, or else the last arm.
                let (arms, other) = if o == Op::Case { (a, None) } else { (&a[1..], Some(&a[0])) };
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
            (Op::Tuple, _) => {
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
            (Op::Record, _) => {
                let mut fs = vec![];
                for p in a.chunks(2) {
                    fs.push((literal_name(&p[0])?.into(), self.eval(&p[1], env)?));
                }
                self.record(fs)
            }
            (Op::Apply, [f, i]) => {
                let f = self.eval(f, env)?;
                if matches!(self.cell(f), V::Tup(_) | V::Rec(_)) {
                    return self.part(f, i);
                }
                let i = self.eval(i, env)?;
                self.apply(f, i, &e.ty)?
            }
            (Op::Domain, [f]) => {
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
            (Op::Except | Op::Replace, _) => {
                let mut f = self.eval(&a[0], env)?;
                for p in a[1..].chunks(2) {
                    let Some((Op::Tuple, path @ [first, ..])) = p[0].as_op() else { return unsupported("this form of EXCEPT") };
                    let (v, doubt) = self.watch(|e| e.eval(&p[1], env))?.apart();
                    // Outside of the domain, EXCEPT changes nothing. So in [f EXCEPT ![k] = f[k] + 1], f[k] matters only inside.
                    if o == Op::Replace {
                        // For Quint, it is a mistake to change what is not there.
                        let k = self.eval(first, env)?;
                        let inside = self.has_place(f, k)?;
                        self.note(doubt.or(Doubt::missing(not(&inside))));
                    } else if let (V::Fun(_), false) = (self.cell(f), doubt.is_none()) {
                        let k = self.eval(first, env)?;
                        let inside = self.has_place(f, k)?;
                        self.note(doubt.only_if(&inside));
                    } else {
                        self.note(doubt);
                    }
                    f = self.update(f, path, v, env)?;
                }
                f
            }
            (Op::SetAsFun, [s]) => {
                let s = self.eval(s, env)?;
                self.set_as_fun(s)?
            }
            (Op::Put, [m, k, v]) => {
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
            (Op::Len | Op::Capacity, [s]) => {
                let s = self.eval(s, env)?;
                let n = self.sequence(s)?.1;
                self.add(V::I(n))
            }
            (Op::Append, [s, x]) => {
                let (s, x) = (self.eval(s, env)?, self.eval(x, env)?);
                self.append(s, x)?
            }
            (Op::Concat, [x, y]) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                self.concat(x, y)?
            }
            (Op::Head, [s]) => {
                let (s, one) = (self.eval(s, env)?, self.int(1));
                self.apply(s, one, &e.ty)?
            }
            (Op::Tail | Op::Rest, [s]) => {
                let s = self.eval(s, env)?;
                let n = self.sequence(s)?.1;
                let empty = eq_int(&n, &Int::from_i64(0));
                if o == Op::Rest { self.note(Doubt::missing(empty)) } else { self.guess(empty) }
                self.slice(s, &Int::from_i64(1), &n)?
            }
            (Op::Range, [fine, s]) => {
                let fine = self.holds(fine, env, false, false)?;
                self.note(Doubt::missing(not(&fine)));
                self.eval(s, env)?
            }
            (Op::SubSeq | Op::Slice, [s, x, y]) => {
                let (s, x, y) = (self.eval(s, env)?, self.integer(x, env)?, self.integer(y, env)?);
                let x = self.arith(Arith::Minus, &x, &Int::from_i64(1))?;
                let n = self.sequence(s)?.1;
                let outside = or([self.compare(Compare::Lt, &x, &Int::from_i64(0)), self.compare(Compare::Gt, &y, &n)]);
                if o == Op::Slice {
                    let reversed = self.compare(Compare::Gt, &x, &y);
                    self.note(Doubt::missing(or([reversed, outside])));
                } else {
                    let some = self.compare(Compare::Lt, &x, &y);
                    self.guess(and([some, outside]));
                }
                self.slice(s, &x, &y)?
            }
            (Op::Variant, [tag, x]) => {
                let n = literal_name(tag)?;
                let (i, x) = (self.tag(n), self.eval(x, env)?);
                self.add(V::Variant(i, vec![(n.into(), x)]))
            }
            (Op::VariantTag, [v]) => {
                let v = self.eval(v, env)?;
                let i = self.variant(v)?.0;
                self.add(V::S(i))
            }
            (Op::VariantGetUnsafe, [tag, v]) => {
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
            (Op::Payload, [tag, v]) => {
                let v = self.eval(v, env)?;
                let n = literal_name(tag)?;
                match self.variant(v)?.1.iter().find(|x| *x.0 == *n) {
                    Some(x) => x.1,
                    None => self.default(&e.ty)?,
                }
            }
            (Op::VariantGetOrElse, [tag, v, d]) => {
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
            (Op::VariantFilter, [tag, s]) => {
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
            (Op::Cardinality, [s]) => {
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
            (Op::Gen, [n]) => {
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
            (Op::Guess, [s]) => {
                let s = self.eval(s, env)?;
                self.an_element(s, &e.ty, false)?
            }
            (Op::Unknown, [n, ..]) => return unsupported(format!("the operator {}", literal_name(n)?)),
            _ if e.ty == Ty::Bool => {
                let b = self.holds(e, env, false, false)?;
                self.boolean(b)
            }
            _ => return unsupported(format!("the operator {o} with {} arguments, of type {:?}", a.len(), e.ty)),
        })
    }
}

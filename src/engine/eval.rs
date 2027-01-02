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

    pub(super) fn lookup(&mut self, n: &Rc<str>, env: &Env) -> Res<Id> {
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
}

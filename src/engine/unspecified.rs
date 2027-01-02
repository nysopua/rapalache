//! Values that TLA+ does not specify, and those of `Gen`.

use super::*;

/// How many elements of `Engine::pool` there are for each type. More of them find more violations, but take more time.
pub(super) const POOL: usize = 2;

/// For `Gen`, in the whole search
pub(super) const MAX_GENERATED: usize = 100_000;

impl Engine {
    /// The result of an operator if `when` holds, and TLA+ does not specify it then.
    pub(super) fn unspecified(&mut self, like: Option<Id>, ty: &Ty, when: Bool) -> Res<Id> {
        let r = match like {
            Some(like) => self.arbitrary(like, ty)?,
            None => self.anything(ty)?,
        };
        if self.has_elements(r) {
            self.note(when);
        } else {
            self.guess(when);
        }
        Ok(r)
    }

    /// A value is used that TLA+ does not specify if `when` holds, but that can be any of its type here.
    pub(super) fn guess(&mut self, when: Bool) {
        if when.as_bool() != Some(false) {
            self.guessed = true;
            if self.strict {
                self.note(when);
            }
        }
    }

    /// TLA+ does not say which arm a CASE takes if several guards hold, nor its value if none does and there is no OTHER.
    pub(super) fn arms(&mut self, guards: &[E], other: bool, env: &Env) -> Res<()> {
        self.guessed |= guards.len() > 1 || !other;
        if self.strict {
            let gs = guards.iter().map(|g| self.holds(g, env, false, false)).collect::<Res<Vec<_>>>()?;
            for (i, g) in gs.iter().enumerate() {
                self.guess(and([g.clone(), or(gs[..i].iter().cloned())]));
            }
            if !other {
                self.guess(not(&or(gs)));
            }
        }
        Ok(())
    }

    /// A value of a type, about which nothing is known. But sets, functions and sequences have only a few elements.
    /// Use `unspecified` for the result of an operator.
    pub fn anything(&mut self, ty: &Ty) -> Res<Id> {
        let d = self.default(ty)?;
        self.arbitrary(d, ty)
    }

    /// A value about which nothing is known, but its shape: a set has some of the elements of `like` and of `pool`, and
    /// so on. So the caller has to `note` when it is used, as `unspecified` does.
    /// The type may be unknown. Then the tags of a variant come from the only type in the spec that has those of `like`.
    pub(super) fn arbitrary(&mut self, like: Id, ty: &Ty) -> Res<Id> {
        let unknown = Ty::Other("unknown".into());
        let v = match (self.cell(like).clone(), ty) {
            (V::B(_), _) => V::B(Bool::fresh_const("any")),
            (V::I(_), _) => V::I(self.fresh_int("any", Known::Any)),
            (V::S(_), _) => V::S(Int::fresh_const("any")),
            (V::Tup(xs), _) => {
                let ts = if let Ty::Tup(ts) = ty { &ts[..] } else { &[] };
                let mut out = vec![];
                for (i, x) in xs.into_iter().enumerate() {
                    out.push(self.arbitrary(x, ts.get(i).unwrap_or(&unknown))?);
                }
                V::Tup(out)
            }
            (V::Rec(xs), _) => {
                let ts = if let Ty::Rec(ts) = ty { &ts[..] } else { &[] };
                let mut out = vec![];
                for (n, x) in xs {
                    let t = ts.iter().find(|t| *t.0 == *n).map_or(&unknown, |t| &t.1);
                    out.push((n, self.arbitrary(x, t)?));
                }
                V::Rec(out)
            }
            (V::Set(es), _) => {
                let t = if let Ty::Set(t) = ty { t } else { &unknown };
                let all: Vec<Id> = es.into_iter().map(|e| e.0).chain(self.pool(t)).collect();
                let all: Vec<_> = all.into_iter().map(|e| (e, t_any())).collect();
                return Ok(self.add_set(all));
            }
            (V::Fun(ps), _) => {
                let (s, t) = if let Ty::Fun(s, t) = ty { (&**s, &**t) } else { (&unknown, &unknown) };
                let mut out = vec![];
                for (k, v, g) in ps {
                    // Not in more places than before, so that the arguments stay different.
                    out.push((k, self.arbitrary(v, t)?, and([g, t_any()])));
                }
                for k in self.pool(s) {
                    let v = match out.first() {
                        _ if out.iter().any(|p| p.0 == k) => continue,
                        Some(p) => self.arbitrary(p.1, t)?,
                        None => match self.anything(t) {
                            Ok(v) => v,
                            Err(_) => break,
                        },
                    };
                    let mut c = vec![t_any()];
                    for (l, _, h) in &out {
                        c.push(not(&and([h.clone(), self.equal(k, *l)?])));
                    }
                    out.push((k, v, and(c)));
                }
                V::Fun(out)
            }
            (V::Seq(xs, _), _) => {
                let t = if let Ty::Seq(t) = ty { t } else { &unknown };
                let mut out = xs.into_iter().map(|x| self.arbitrary(x, t)).collect::<Res<Vec<_>>>()?;
                if out.is_empty() {
                    out.extend(self.anything(t).ok());
                }
                let all = Int::from_u64(out.len() as u64);
                let n = self.fresh_int("any", Known::Between(Int::from_i64(0), all.clone()));
                self.side.push(and([n.ge(Int::from_i64(0)), n.le(&all)]));
                V::Seq(out, n)
            }
            (V::Variant(_, xs), t) if !matches!(t, Ty::Variant(_)) => {
                let has = |t: &&Ty| match t {
                    Ty::Variant(ts) => xs.iter().all(|x| ts.iter().any(|t| *t.0 == *x.0)),
                    _ => false,
                };
                let mut found = self.variants.iter().filter(has);
                let (Some(t), None) = (found.next().cloned(), found.next()) else {
                    return unsupported("a variant about which nothing is known, not even its type");
                };
                return self.arbitrary(like, &t);
            }
            (V::Variant(_, xs), Ty::Variant(ts)) => {
                let n = Int::fresh_const("any");
                let mut out = vec![];
                let mut is = vec![];
                // `like` may have only some of the tags, but the value can have any.
                for (tag, t) in ts.iter() {
                    is.push(self.has_tag(&n, tag));
                    let x = match xs.iter().find(|x| *x.0 == **tag) {
                        Some(x) => self.arbitrary(x.1, t)?,
                        None => self.anything(t)?,
                    };
                    out.push((tag.as_str().into(), x));
                }
                self.side.push(or(is));
                V::Variant(n, out)
            }
            (
                V::IntSet | V::NatSet | V::StrSet | V::Pow(_) | V::FunSet(..) | V::Range(..) | V::Seqs(_) | V::Tuples(_) | V::Records(_) | V::Any(_)
                | V::Vague(..) | V::Again(_) | V::Minus(..) | V::Both(..) | V::Where(..) | V::Image(..),
                _,
            ) => return Ok(like),
            _ => return unsupported(format!("a value of type {ty:?} about which nothing is known")),
        };
        Ok(self.add(v))
    }

    /// Any value of a type, where each set, function and sequence has up to `n` elements. This is a choice of the spec, and
    /// not a value that TLA+ does not specify.
    pub(super) fn generate(&mut self, ty: &Ty, n: usize) -> Res<Id> {
        self.generated += 1;
        if self.generated > MAX_GENERATED {
            return unsupported(format!("Gen for more than {MAX_GENERATED} values in all. A smaller bound helps"));
        }
        let v = match ty {
            Ty::Int => V::I(self.fresh_int("gen", Known::Any)),
            Ty::Bool => V::B(Bool::fresh_const("gen")),
            Ty::Str | Ty::Const(_) => V::S(Int::fresh_const("gen")),
            Ty::Tup(ts) => V::Tup(ts.iter().map(|t| self.generate(t, n)).collect::<Res<_>>()?),
            Ty::Rec(fs) => V::Rec(fs.iter().map(|(f, t)| Ok((f.as_str().into(), self.generate(t, n)?))).collect::<Res<_>>()?),
            Ty::Set(t) => {
                let es = (0..n).map(|_| Ok((self.generate(t, n)?, Bool::fresh_const("gen")))).collect::<Res<Vec<_>>>()?;
                return Ok(self.add_set(es));
            }
            Ty::Fun(s, t) => {
                let mut ps: Vec<(Id, Id, Bool)> = vec![];
                for _ in 0..n {
                    let (k, v) = (self.generate(s, n)?, self.generate(t, n)?);
                    let mut c = vec![Bool::fresh_const("gen")];
                    for (l, _, g) in &ps {
                        c.push(not(&and([g.clone(), self.equal(k, *l)?])));
                    }
                    ps.push((k, v, and(c)));
                }
                V::Fun(ps)
            }
            Ty::Seq(t) => {
                let xs = (0..n).map(|_| self.generate(t, n)).collect::<Res<Vec<_>>>()?;
                let all = Int::from_u64(n as u64);
                let len = self.fresh_int("gen", Known::Between(Int::from_i64(0), all.clone()));
                self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));
                V::Seq(xs, len)
            }
            Ty::Variant(ts) => {
                let tag = Int::fresh_const("gen");
                let is: Vec<Bool> = ts.iter().map(|t| self.has_tag(&tag, &t.0)).collect();
                self.side.push(or(is));
                V::Variant(tag, ts.iter().map(|(t, x)| Ok((t.as_str().into(), self.generate(x, n)?))).collect::<Res<_>>()?)
            }
            Ty::Var(_) | Ty::Oper(..) | Ty::Open(..) | Ty::Other(_) => return unsupported("Gen for a type that is not known"),
        };
        Ok(self.add(v))
    }

    /// Some elements of a type about which nothing is known. None if the type is not known.
    pub(super) fn pool(&mut self, ty: &Ty) -> Vec<Id> {
        if let Some(r) = self.pool.get(ty) {
            return r.clone();
        }
        let r: Vec<Id> = (0..POOL).filter_map(|_| self.anything(ty).ok()).collect();
        self.pool.insert(ty.clone(), r.clone());
        r
    }

    pub(super) fn default(&mut self, ty: &Ty) -> Res<Id> {
        let v = match ty {
            Ty::Int => V::I(Int::from_i64(0)),
            Ty::Bool => V::B(t(false)),
            Ty::Str | Ty::Const(_) => return Ok(self.string("None")),
            Ty::Set(_) => V::Set(vec![]),
            Ty::Tup(ts) => V::Tup(ts.iter().map(|x| self.default(x)).collect::<Res<_>>()?),
            Ty::Rec(fs) => V::Rec(fs.iter().map(|(n, x)| Ok((n.as_str().into(), self.default(x)?))).collect::<Res<_>>()?),
            Ty::Fun(..) => V::Fun(vec![]),
            Ty::Seq(_) => V::Seq(vec![], Int::from_i64(0)),
            Ty::Variant(os) => {
                let mut xs = vec![];
                for (n, x) in os {
                    xs.push((n.as_str().into(), self.default(x)?));
                }
                V::Variant(self.tag(&os[0].0), xs)
            }
            Ty::Var(o) | Ty::Open(_, o) | Ty::Other(o) => return unsupported(format!("a value of type {o}")),
            Ty::Oper(..) => return unsupported("an operator as a value"),
        };
        Ok(self.add(v))
    }
}

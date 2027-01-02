//! When are two values equal?

use super::*;

fn is_set(v: &V) -> bool {
    !matches!(v, V::B(_) | V::I(_) | V::S(_) | V::Tup(_) | V::Rec(_) | V::Fun(_) | V::Seq(..) | V::Variant(..))
}

impl Engine {
    /// Does the cell have this value?
    pub fn is(&self, id: Id, v: &Value) -> Res<Bool> {
        let all = |xs: &[Id], vs: &[Value]| xs.iter().zip(vs).map(|(x, v)| self.is(*x, v)).collect::<Res<Vec<_>>>();
        let number = |n: &str| n.parse::<Int>().or_else(|_| unsupported("a view with a number that Z3 does not give"));
        let text = |s: &str| match self.strings.iter().position(|x| x == s) {
            Some(i) => Ok(Int::from_i64(i as i64)),
            None => number(s.strip_prefix("unknown_").unwrap_or("-1")),
        };
        // For each element on one side, there is one on the other.
        let same = |es: Vec<(Bool, Vec<Bool>)>, n: usize| {
            let known = es.iter().map(|(g, is)| or([not(g), or(is.iter().cloned())])).collect::<Vec<_>>();
            let there = (0..n).map(|i| or(es.iter().map(|(g, is)| and([g.clone(), is[i].clone()])))).collect::<Vec<_>>();
            and(known.into_iter().chain(there))
        };
        Ok(match (self.cell(id), v) {
            (V::B(b), Value::Bool(v)) => if *v { b.clone() } else { not(b) },
            (V::I(i), Value::Int(v)) => i.eq(number(v)?),
            (V::S(i), Value::Str(v)) => i.eq(text(v)?),
            (V::Tup(xs), Value::Tup(vs)) => and(all(xs, vs)?),
            (V::Rec(xs), Value::Rec(vs)) => and(xs.iter().zip(vs).map(|(x, v)| self.is(x.1, &v.1)).collect::<Res<Vec<_>>>()?),
            (V::Set(es), Value::Set(vs)) => {
                let one = |(e, g): &(Id, Bool)| Ok((g.clone(), vs.iter().map(|v| self.is(*e, v)).collect::<Res<Vec<_>>>()?));
                same(es.iter().map(one).collect::<Res<_>>()?, vs.len())
            }
            (V::Fun(ps), Value::Fun(vs)) => {
                let pair = |k: Id, x: Id, v: &(Value, Value)| Ok(and([self.is(k, &v.0)?, self.is(x, &v.1)?]));
                let one = |(k, x, g): &(Id, Id, Bool)| Ok((g.clone(), vs.iter().map(|v| pair(*k, *x, v)).collect::<Res<Vec<_>>>()?));
                same(ps.iter().map(one).collect::<Res<_>>()?, vs.len())
            }
            (V::Seq(xs, n), Value::Seq(vs)) if vs.len() <= xs.len() => {
                and([n.eq(Int::from_u64(vs.len() as u64))].into_iter().chain(all(xs, vs)?))
            }
            (V::Seq(..), Value::Seq(_)) => Bool::from_bool(false),
            (V::Variant(i, xs), Value::Variant(tag, v)) => match xs.iter().find(|x| *x.0 == **tag) {
                Some(x) => and([i.eq(text(tag)?), self.is(x.1, v)?]),
                None => Bool::from_bool(false),
            },
            _ => return unsupported("a view with an infinite set, or with a set such as SUBSET S or [S -> T]"),
        })
    }

    pub fn equal(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        if self.plain[a as usize] && self.plain[b as usize] {
            return Ok(t(false));
        }
        let key = (a.min(b), a.max(b));
        if let Some(r) = self.eqs.get(&key) {
            return Ok(r.clone());
        }
        let before = self.cut.len();
        let (r, vague) = self.watch(|e| e.compare_cells(a, b))?;
        // The next comparison has to say this again.
        if vague.as_bool() == Some(false) && self.cut.len() == before {
            self.eqs.insert(key, r.clone());
        }
        self.note(vague);
        Ok(r)
    }

    fn compare_cells(&mut self, a: Id, b: Id) -> Res<Bool> {
        Ok(match (self.cell(a).clone(), self.cell(b).clone()) {
            (V::B(x), V::B(y)) => iff(&x, &y),
            (V::I(x), V::I(y)) | (V::S(x), V::S(y)) => eq_int(&x, &y),
            (V::Tup(x), V::Tup(y)) if x.len() == y.len() => {
                let mut c = vec![];
                for (x, y) in x.iter().zip(&y) {
                    c.push(self.equal(*x, *y)?);
                }
                and(c)
            }
            (V::Rec(x), V::Rec(y)) => {
                if x.iter().map(|f| &f.0).ne(y.iter().map(|f| &f.0)) {
                    return unsupported("the comparison of records with different fields");
                }
                let mut c = vec![];
                for (x, y) in x.iter().zip(&y) {
                    c.push(self.equal(x.1, y.1)?);
                }
                and(c)
            }
            (V::Fun(x), V::Fun(y)) => {
                let mut c = vec![];
                let mut back = vec![vec![]; y.len()];
                for (k, v, g) in &x {
                    let mut d = vec![not(g)];
                    for (j, (l, w, h)) in y.iter().enumerate() {
                        let q = self.equal(*k, *l)?;
                        if q.as_bool() == Some(false) {
                            continue;
                        }
                        let r = self.equal(*v, *w)?;
                        d.push(and([h.clone(), q.clone(), r]));
                        back[j].push(and([g.clone(), q]));
                    }
                    c.push(or(d));
                }
                for ((_, _, h), b) in y.iter().zip(back) {
                    c.push(or([not(h)].into_iter().chain(b)));
                }
                and(c)
            }
            (V::Seq(x, m), V::Seq(y, n)) => {
                let mut c = vec![eq_int(&m, &n)];
                if c[0].as_bool() != Some(false) {
                    for (i, (x, y)) in x.iter().zip(&y).enumerate() {
                        let q = self.equal(*x, *y)?;
                        c.push(or([not(&self.below(i, &m)), q]));
                    }
                }
                and(c)
            }
            (V::Variant(m, x), V::Variant(n, y)) => {
                let mut c = vec![eq_int(&m, &n)];
                for (tag, x) in &x {
                    if let Some((_, y)) = y.iter().find(|y| y.0 == *tag) {
                        let is = self.has_tag(&m, tag);
                        if is.as_bool() != Some(false) {
                            let q = self.equal(*x, *y)?;
                            c.push(or([not(&is), q]));
                        }
                    }
                }
                and(c)
            }
            (V::Pow(x), V::Pow(y)) => self.equal(x, y)?,
            (V::IntSet, V::NatSet) | (V::NatSet, V::IntSet) => t(false),
            (x, y) if is_set(&x) && is_set(&y) => match (self.is_finite(a), self.is_finite(b)) {
                (Some(x), Some(y)) if x != y => t(false),
                _ => {
                    let x = self.subset(a, b)?;
                    if x.as_bool() == Some(false) {
                        x
                    } else {
                        and([x, self.subset(b, a)?])
                    }
                }
            },
            _ => return unsupported(format!("the comparison of {} with {}", self.kind(a), self.kind(b))),
        })
    }
}

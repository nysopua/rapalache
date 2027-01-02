//! Sets. A set is a value that can answer three questions: is `x` in it (`member`), take any one of its elements (`pick`), and go
//! through all of them (`elems`). Only the last one needs a finite set. So a set stays as it was written, such as `V::Range` or
//! `V::Where`, until something asks for all of its elements. It does not matter for the answers whether the spec writes a set where
//! it is used, or gives it a name.
//!
//! `Engine::lazy` evaluates an expression and leaves a set like this. `Engine::eval` also lists the elements (see `settle`), so the sets
//! inside of other values are `V::Set`, if they are finite.

use super::*;

pub(super) const MAX_POWERSET: usize = 12;

pub(super) const MAX_FUNCTIONS: usize = 5_000;

/// An expression with names for some values, which is evaluated later, in the state where it was written.
pub struct Later {
    names: Vec<Rc<str>>,
    body: E,
    env: Env,
    cur: State,
    next: State,
    vague_next: HashMap<Rc<str>, Doubt>,
}

/// Each `Later` is only equal to itself.
#[derive(Clone)]
pub struct Code(Rc<Later>);

impl PartialEq for Code {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Code {}
impl std::hash::Hash for Code {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        Rc::as_ptr(&self.0).hash(h);
    }
}

/// Does TLA+ specify the value of `e`, so that two translations of it have the same one? This can say no too often.
fn is_specified(e: &E) -> bool {
    match &e.k {
        K::Op(o, a) => {
            let ok = match o {
                Op::Apply => matches!(a[0].ty, Ty::Tup(_) | Ty::Rec(_)),
                Op::And | Op::Or | Op::Any | Op::Not | Op::Implies | Op::Equiv | Op::If | Op::Eq | Op::Ne => true,
                Op::Compare(_) | Op::Arith(Arith::Plus | Arith::Minus | Arith::Mult) | Op::Negate | Op::Interval => true,
                Op::Set | Op::In | Op::NotIn | Op::SubsetEq | Op::Union | Op::BigUnion | Op::Intersect | Op::SetMinus => true,
                Op::Times | Op::Powerset | Op::Cardinality | Op::IsFinite | Op::Seqs | Op::FunSet | Op::RecordSet => true,
                Op::Tuple | Op::Record | Op::Domain | Op::Variant | Op::Len => true,
                _ => false,
            };
            ok && a.iter().all(is_specified)
        }
        K::Each(Each::Choose, ..) | K::Build(Build::Fun, ..) | K::Fold(_) | K::MkSeq { .. } | K::Select { .. } | K::Bracket(..) => false,
        _ => e.parts().into_iter().all(is_specified),
    }
}

impl Engine {
    /// `{ x \in S: body }` and `{ body: x \in S, y \in T }`, for later
    fn later(&self, names: Vec<Rc<str>>, body: &E, env: &Env) -> Code {
        let (cur, next) = (self.cur.clone(), self.next.clone());
        Code(Rc::new(Later { names, body: body.clone(), env: env.clone(), cur, next, vague_next: self.vague_next.clone() }))
    }

    /// Runs `f` with the body of `code` and its names for `xs`.
    fn run<T>(&mut self, code: &Code, xs: &[Id], f: impl FnOnce(&mut Self, &E, &Env) -> Res<T>) -> Res<T> {
        let Later { names, body, env, cur, next, vague_next } = &*code.0;
        let env = names.iter().zip(xs).fold(env.clone(), |env, (n, x)| bind(&env, n, *x));
        if self.cur == *cur && self.next == *next && self.vague_next == *vague_next {
            return f(self, body, &env);
        }
        let now = (
            std::mem::replace(&mut self.cur, cur.clone()),
            std::mem::replace(&mut self.next, next.clone()),
            std::mem::replace(&mut self.vague_next, vague_next.clone()),
        );
        let r = f(self, body, &env);
        (self.cur, self.next, self.vague_next) = now;
        r
    }

    fn test(&mut self, code: &Code, x: Id) -> Res<Bool> {
        self.run(code, &[x], |this, p, env| this.holds(p, env, false, false))
    }

    /// A set that is only a part of the result, so that it is not always used.
    fn part_of_set(&mut self, e: &E, env: &Env) -> Res<Id> {
        let known = self.watch(|this| this.lazy(e, env))?;
        Ok(if known.doubt().is_none() { *known.peek() } else { self.add(V::Vague(known)) })
    }

    /// `{ x \in S: p }`
    pub(super) fn filter(&mut self, x: &Rc<str>, s: &E, p: &E, env: &Env) -> Res<Id> {
        let v = V::Where(self.lazy(s, env)?, self.later(vec![x.clone()], p, env));
        Ok(self.add(v))
    }

    /// `{ body: x \in S, y \in T }`
    pub(super) fn image(&mut self, body: &E, over: &[(Rc<str>, E)], env: &Env) -> Res<Id> {
        let sets = over.iter().map(|(_, s)| self.lazy(s, env)).collect::<Res<_>>()?;
        let v = V::Image(sets, self.later(over.iter().map(|(x, _)| x.clone()).collect(), body, env));
        Ok(self.add(v))
    }

    /// The operators whose result is a set. `None` for the others.
    pub(super) fn set_operator(&mut self, o: Op, a: &[E], env: &Env) -> Res<Option<Id>> {
        let v = match (o, a) {
            (Op::Set, _) => {
                let es = a.iter().map(|x| Ok((self.eval(x, env)?, t(true)))).collect::<Res<Vec<_>>>()?;
                return Ok(Some(self.add_set(es)));
            }
            (Op::Interval, [x, y]) => V::Range(self.integer(x, env)?, self.integer(y, env)?),
            (Op::Powerset, [s]) => V::Pow(self.lazy(s, env)?),
            (Op::FunSet, [d, r]) => V::FunSet(self.lazy(d, env)?, self.lazy(r, env)?),
            (Op::Seqs, [s]) => V::Seqs(self.lazy(s, env)?),
            (Op::Times, _) => V::Tuples(a.iter().map(|s| self.lazy(s, env)).collect::<Res<_>>()?),
            (Op::RecordSet, _) => {
                let fields = a.chunks(2).map(|p| Ok((literal_name(&p[0])?.into(), self.lazy(&p[1], env)?)));
                let mut fields = fields.collect::<Res<Vec<(Rc<str>, Id)>>>()?;
                fields.sort_by(|a, b| a.0.cmp(&b.0));
                V::Records(fields)
            }
            (Op::Union, [x, y]) => V::Any(vec![(self.part_of_set(x, env)?, t(true)), (self.part_of_set(y, env)?, t(true))]),
            (Op::BigUnion, [x]) => {
                let x = self.lazy(x, env)?;
                V::Any(self.elems(x)?)
            }
            (Op::SetMinus, [x, y]) => V::Minus(self.part_of_set(x, env)?, self.part_of_set(y, env)?),
            (Op::Intersect, [x, y]) => V::Both(self.part_of_set(x, env)?, self.part_of_set(y, env)?),
            _ => return Ok(None),
        };
        Ok(Some(self.add(v)))
    }

    /// Does this set stay the same, if it is used more than once? Not if each use evaluates an expression again that TLA+ does not
    /// specify, such as a CHOOSE. Such a set is listed before it gets a name or a place in another value.
    pub(super) fn is_steady_set(&self, v: Id) -> bool {
        let all = |ss: &[Id]| ss.iter().all(|s| self.is_steady_set(*s));
        match self.cell(v) {
            V::Vague(v) => self.is_steady_set(*v.peek()),
            V::Pow(s) | V::Seqs(s) => self.is_steady_set(*s),
            V::FunSet(a, b) | V::Minus(a, b) | V::Both(a, b) => all(&[*a, *b]),
            V::Tuples(ss) => all(ss),
            V::Records(fs) => fs.iter().all(|f| self.is_steady_set(f.1)),
            V::Any(ss) => ss.iter().all(|s| self.is_steady_set(s.0)),
            V::Where(s, code) => self.is_steady_set(*s) && is_specified(&code.0.body),
            V::Image(ss, code) => all(ss) && is_specified(&code.0.body),
            _ => true,
        }
    }

    /// Is this set surely finite, or surely infinite?
    pub(super) fn is_finite(&self, set: Id) -> Option<bool> {
        let all = |ss: &[Id]| ss.iter().all(|s| self.is_finite(*s) == Some(true)).then_some(true);
        match self.cell(set) {
            V::IntSet | V::NatSet | V::StrSet => Some(false),
            V::Pow(s) => self.is_finite(*s),
            V::Seqs(_) => None,
            V::Minus(a, b) => match (self.is_finite(*a), self.is_finite(*b)) {
                (Some(false), Some(true)) => Some(false),
                (Some(true), _) => Some(true),
                _ => None,
            },
            V::Both(a, b) => (self.is_finite(*a) == Some(true) || self.is_finite(*b) == Some(true)).then_some(true),
            // A set that TLA+ does not specify can be infinite, whatever it is here.
            V::Vague(..) => None,
            V::Again(s) => self.is_finite(*s),
            V::Where(s, _) => self.is_finite(*s).filter(|f| *f),
            V::FunSet(d, r) => all(&[*d, *r]),
            V::Tuples(ss) | V::Image(ss, _) => all(ss),
            V::Records(fs) => all(&fs.iter().map(|f| f.1).collect::<Vec<_>>()),
            V::Any(ss) => all(&ss.iter().map(|s| s.0).collect::<Vec<_>>()),
            _ => Some(true),
        }
    }

    /// At most how many elements does this set have? `None` if it is infinite, or has more than `list` allows.
    fn size(&mut self, set: Id) -> Option<usize> {
        let most = |n: Option<usize>, most: usize| n.filter(|n| *n <= most);
        match self.cell(set).clone() {
            V::Set(es) => Some(es.len()),
            V::Range(lo, hi) => match (self.limits(&lo), self.limits(&hi)) {
                (Some((Some(from), _)), Some((_, Some(to)))) => {
                    most(usize::try_from(to.checked_sub(from)?.checked_add(1)?.max(0)).ok(), MAX_PRODUCT)
                }
                _ => Some(1),
            },
            V::Pow(s) => most(self.size(s), MAX_POWERSET).map(|n| 1 << n),
            V::FunSet(d, r) => {
                let (d, r) = (self.size(d)?, self.size(r)?);
                most(r.checked_pow(d.try_into().ok()?), MAX_FUNCTIONS)
            }
            V::Tuples(ss) | V::Image(ss, _) => self.combined_size(&ss),
            V::Records(fs) => self.combined_size(&fs.iter().map(|f| f.1).collect::<Vec<_>>()),
            V::Any(ss) => ss.iter().try_fold(0usize, |n, s| n.checked_add(self.size(s.0)?)),
            V::Both(a, b) => match (self.size(a), self.size(b)) {
                (Some(m), Some(n)) => Some(m.max(n)),
                (m, n) => m.or(n),
            },
            V::Vague(v) => self.size(*v.peek()),
            V::Again(s) | V::Minus(s, _) | V::Where(s, _) => self.size(s),
            _ => None,
        }
    }

    fn combined_size(&mut self, sets: &[Id]) -> Option<usize> {
        let n = sets.iter().try_fold(1usize, |n, s| n.checked_mul(self.size(*s)?));
        n.filter(|n| *n <= MAX_PRODUCT)
    }

    /// Lists the elements of a set if they can be listed. A powerset and a set of functions stay, since they have many.
    pub(super) fn settle(&mut self, v: Id) -> Res<Id> {
        let s = self.list_finite(v)?;
        Ok(if self.is_steady_set(s) { s } else { self.add(V::Again(s)) })
    }

    /// Runs `f` with the set `s` of `V::Again(s)`.
    fn again<T>(&mut self, s: Id, f: impl FnOnce(&mut Self, Id) -> Res<T>) -> Res<T> {
        let before = std::mem::replace(&mut self.guessed, false);
        let r = self.watch(|e| f(e, s))?;
        let guessed = std::mem::replace(&mut self.guessed, before);
        if guessed || !r.doubt().is_none() {
            return unsupported("a set that cannot be listed, with a condition or elements that TLA+ does not specify, if it has a name or is in another value");
        }
        Ok(self.take(r))
    }

    fn list_finite(&mut self, v: Id) -> Res<Id> {
        match self.cell(v).clone() {
            V::Range(..) | V::Tuples(_) | V::Records(_) | V::Minus(..) | V::Both(..) | V::Where(..) | V::Image(..)
                if self.size(v).is_some() =>
            {
                self.expand(v)
            }
            V::Vague(known) => {
                let s = self.take(known);
                self.list_finite(s)
            }
            V::Any(ss) if self.size(v).is_some() => {
                if ss.iter().any(|s| matches!(self.cell(s.0), V::Pow(_) | V::FunSet(..) | V::Any(_))) {
                    let ss = ss.into_iter().map(|(s, g)| Ok((self.list_finite(s)?, g))).collect::<Res<Vec<_>>>()?;
                    if ss.iter().any(|s| !matches!(self.cell(s.0), V::Set(_))) {
                        return Ok(self.add(V::Any(ss)));
                    }
                }
                self.expand(v)
            }
            V::Pow(s) => {
                let s = self.list_finite(s)?;
                Ok(self.add(V::Pow(s)))
            }
            V::FunSet(d, r) => {
                let (d, r) = (self.list_finite(d)?, self.list_finite(r)?);
                Ok(self.add(V::FunSet(d, r)))
            }
            _ => Ok(v),
        }
    }

    pub(super) fn subset(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        match (self.cell(a).clone(), self.cell(b).clone()) {
            (V::Again(s), _) => return self.again(s, |e, s| e.subset(s, b)),
            (_, V::Again(s)) => return self.again(s, |e, s| e.subset(a, s)),
            (V::Vague(known), _) => {
                let s = self.take(known);
                return self.subset(s, b);
            }
            (_, V::Vague(known)) => {
                let s = self.take(known);
                return self.subset(a, s);
            }
            (_, V::IntSet | V::StrSet) => return Ok(t(true)),
            (V::IntSet, V::NatSet) => return Ok(t(false)),
            (V::Pow(x), V::Pow(y)) => return self.subset(x, y),
            (V::FunSet(d, r), V::FunSet(e, s)) if d == e => {
                let none = self.elems(d)?.into_iter().map(|(_, g)| not(&g));
                let none = and(none);
                let all = self.subset(r, s)?;
                return Ok(or([none, all]));
            }
            (V::Any(ss), _) => {
                let mut c = vec![];
                for (s, g) in ss {
                    let all = self.under(&g, |e| e.subset(s, b))?;
                    c.push(or([not(&g), all]));
                }
                return Ok(and(c));
            }
            // A part of an infinite set
            (V::Minus(s, _) | V::Where(s, _), _) if self.is_finite(a) != Some(true) => {
                let all = self.watch(|e| e.subset(s, b))?;
                if all.peek().as_bool() == Some(true) {
                    return Ok(self.take(all));
                }
            }
            _ => (),
        }
        let mut c = vec![];
        for (e, g) in self.elems(a)? {
            let m = self.under(&g, |this| this.member(e, b))?;
            let x = or([not(&g), m]);
            if x.as_bool() == Some(false) {
                return Ok(x);
            }
            c.push(x);
        }
        Ok(and(c))
    }

    pub fn member(&mut self, x: Id, set: Id) -> Res<Bool> {
        // If the elements are known already, they are as good.
        let set = match self.cell(set) {
            V::Where(..) | V::Image(..) if self.listed.contains_key(&set) => self.expand(set)?,
            _ => set,
        };
        Ok(match self.cell(set).clone() {
            V::Set(es) => {
                // The cell itself, if its guard is true, needs no comparisons.
                if es.iter().any(|(e, g)| *e == x && g.as_bool() == Some(true)) {
                    return Ok(t(true));
                }
                let mut d = vec![];
                for (e, g) in es {
                    let q = self.equal(x, e)?;
                    d.push(and([g, q]));
                }
                or(d)
            }
            V::Pow(s) => self.subset(x, s)?,
            V::FunSet(d, r) => {
                let V::Fun(ps) = self.cell(x).clone() else { return input("a set of functions has only functions") };
                let own = self.add_set(ps.iter().map(|p| (p.0, p.2.clone())));
                let mut c = vec![self.equal(own, d)?];
                for (_, v, g) in ps {
                    let m = self.member(v, r)?;
                    c.push(or([not(&g), m]));
                }
                and(c)
            }
            V::Vague(known) => {
                let s = self.take(known);
                self.member(x, s)?
            }
            V::Again(s) => self.again(s, |e, s| e.member(x, s))?,
            V::Seqs(s) => {
                let (xs, n) = self.sequence(x)?;
                let mut c = vec![];
                for (i, x) in xs.into_iter().enumerate() {
                    let m = self.member(x, s)?;
                    c.push(or([not(&self.below(i, &n)), m]));
                }
                and(c)
            }
            V::Tuples(ss) => {
                let V::Tup(xs) = self.cell(x).clone() else { return input("a set of tuples has only tuples") };
                let mut c = vec![];
                for (x, s) in xs.iter().zip(ss) {
                    c.push(self.member(*x, s)?);
                }
                and(c)
            }
            V::Records(ss) => {
                let V::Rec(fs) = self.cell(x).clone() else { return input("a set of records has only records") };
                if fs.iter().map(|f| &f.0).ne(ss.iter().map(|s| &s.0)) {
                    return unsupported("a record and a set of records with different fields");
                }
                let mut c = vec![];
                for (f, s) in fs.iter().zip(ss) {
                    c.push(self.member(f.1, s.1)?);
                }
                and(c)
            }
            V::IntSet | V::StrSet => t(true),
            V::NatSet => match self.cell(x) {
                V::I(i) => self.compare(Compare::Ge, i, &Int::from_i64(0)),
                _ => return input("Nat has only integers"),
            },
            V::Range(lo, hi) => match self.cell(x) {
                V::I(i) => and([self.compare(Compare::Le, &lo, i), self.compare(Compare::Le, i, &hi)]),
                _ => return input("an interval has only integers"),
            },
            V::Any(ss) => {
                let mut d = vec![];
                for (s, g) in ss {
                    let m = self.under(&g, |e| e.member(x, s))?;
                    let m = and([g, m]);
                    if m.as_bool() == Some(true) {
                        return Ok(m);
                    }
                    d.push(m);
                }
                or(d)
            }
            V::Minus(a, b) | V::Both(a, b) => {
                let m = self.member(x, a)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let n = self.under(&m, |e| e.member(x, b))?;
                and([m, if matches!(self.cell(set), V::Minus(..)) { not(&n) } else { n }])
            }
            V::Where(s, p) => {
                let m = self.member(x, s)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let p = self.under(&m, |e| e.test(&p, x))?;
                and([m, p])
            }
            V::Image(..) => {
                let s = self.expand(set)?;
                self.member(x, s)?
            }
            _ => return input(format!("{} is used as a set", self.kind(set))),
        })
    }

    /// The set with all its elements listed.
    pub(super) fn expand(&mut self, set: Id) -> Res<Id> {
        if let V::Set(_) = self.cell(set) {
            return Ok(set);
        }
        let known = match self.listed.get(&set) {
            Some(known) => known.clone(),
            None => {
                let known = self.watch(|e| e.list(set))?;
                self.listed.insert(set, known.clone());
                known
            }
        };
        Ok(self.take(known))
    }

    fn list(&mut self, set: Id) -> Res<Id> {
        let es = match self.cell(set).clone() {
            V::Vague(known) => {
                let s = self.take(known);
                self.elems(s)?
            }
            V::Again(s) => self.again(s, |e, s| e.elems(s))?,
            V::Pow(s) => {
                let es = self.elems(s)?;
                if es.len() > MAX_POWERSET {
                    return unsupported(format!("the enumeration of SUBSET S for more than {MAX_POWERSET} possible elements"));
                }
                let mut subsets = vec![];
                for bits in 0u32..1 << es.len() {
                    let part = es.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, x)| x.clone());
                    let (ids, guards): (Vec<_>, Vec<_>) = part.unzip();
                    let sub = self.add_set(ids.into_iter().map(|i| (i, t(true))));
                    subsets.push((sub, and(guards)));
                }
                subsets
            }
            V::FunSet(d, r) => {
                let (d, r) = (self.elems(d)?, self.elems(r)?);
                let mut rows: Vec<(Vec<(Id, Id, Bool)>, Bool)> = vec![(vec![], t(true))];
                for (k, g) in &d {
                    if rows.len().saturating_mul(r.len()) > MAX_FUNCTIONS {
                        return unsupported(format!("the enumeration of [S -> T] with more than {MAX_FUNCTIONS} functions"));
                    }
                    let mut out = vec![];
                    for (row, c) in &rows {
                        // The argument is not in the domain.
                        if g.as_bool() != Some(true) && r.is_empty() {
                            out.push((row.clone(), and([c.clone(), not(g)])));
                        }
                        for (v, h) in &r {
                            let row = row.iter().cloned().chain([(*k, *v, g.clone())]).collect();
                            out.push((row, and([c.clone(), or([not(g), h.clone()])])));
                        }
                    }
                    rows = out;
                }
                let mut es = vec![];
                for (row, c) in rows {
                    es.push((self.function(row)?, c));
                }
                es
            }
            V::Range(lo, hi) => self.interval(&lo, &hi)?,
            V::Tuples(ss) => {
                let rows = self.rows(&ss)?;
                rows.into_iter().map(|(r, g)| (self.add(V::Tup(r)), g)).collect()
            }
            V::Records(fs) => {
                let rows = self.rows(&fs.iter().map(|f| f.1).collect::<Vec<_>>())?;
                let record = |r: Vec<Id>| V::Rec(fs.iter().map(|f| f.0.clone()).zip(r).collect());
                rows.into_iter().map(|(r, g)| (self.add(record(r)), g)).collect()
            }
            V::Any(ss) => {
                let mut es = vec![];
                for (s, g) in ss {
                    for (c, h) in self.under(&g, |e| e.elems(s))? {
                        es.push((c, and([g.clone(), h])));
                    }
                }
                es
            }
            V::Minus(a, b) => {
                let mut es = vec![];
                for (c, g) in self.elems(a)? {
                    let m = self.under(&g, |e| e.member(c, b))?;
                    es.push((c, and([g, not(&m)])));
                }
                es
            }
            V::Both(a, b) => {
                let (a, b) = if self.size(a).is_some() { (a, b) } else { (b, a) };
                let mut es = vec![];
                for (c, g) in self.elems(a)? {
                    let m = self.under(&g, |e| e.member(c, b))?;
                    es.push((c, and([g, m])));
                }
                es
            }
            V::Where(s, p) => {
                let mut es = vec![];
                for (c, g) in self.elems(s)? {
                    let h = self.under(&g, |e| e.test(&p, c))?;
                    es.push((c, and([g, h])));
                }
                es
            }
            V::Image(ss, body) => {
                let mut es = vec![];
                for (xs, g) in self.rows(&ss)? {
                    if g.as_bool() != Some(false) {
                        let c = self.under(&g, |e| e.run(&body, &xs, |e, b, env| e.eval(b, env)))?;
                        es.push((c, g));
                    }
                }
                es
            }
            V::IntSet | V::NatSet | V::StrSet | V::Seqs(_) => return unsupported("going through the elements of an infinite set"),
            _ => return input(format!("{} is used as a set", self.kind(set))),
        };
        Ok(self.add_set(es))
    }

    /// Each combination of possible elements
    fn rows(&mut self, sets: &[Id]) -> Res<Vec<(Vec<Id>, Bool)>> {
        let mut rows: Vec<(Vec<Id>, Bool)> = vec![(vec![], t(true))];
        for s in sets {
            let es = self.elems(*s)?;
            small(rows.len().saturating_mul(es.len()))?;
            let row = |r: &Vec<Id>, g: &Bool, (e, h): &(Id, Bool)| (r.iter().copied().chain([*e]).collect(), and([g.clone(), h.clone()]));
            rows = rows.iter().flat_map(|(r, g)| es.iter().map(move |e| row(r, g, e))).collect();
        }
        Ok(rows)
    }

    pub fn elems(&mut self, set: Id) -> Res<Vec<(Id, Bool)>> {
        let s = self.expand(set)?;
        let V::Set(es) = self.cell(s).clone() else { unreachable!() };
        self.spend(es.len())?;
        Ok(es)
    }

    /// Any one element of a set, and the condition under which it is one. `None` if the set is empty.
    pub fn pick(&mut self, set: &E, env: &Env) -> Res<Option<(Id, Bool)>> {
        let s = self.lazy(set, env)?;
        self.pick_from(s)
    }

    /// An element of each set
    fn pick_each(&mut self, sets: &[Id]) -> Res<Option<(Vec<Id>, Bool)>> {
        let (mut xs, mut gs) = (vec![], vec![]);
        for s in sets {
            let Some((x, g)) = self.pick_from(*s)? else { return Ok(None) };
            xs.push(x);
            gs.push(g);
        }
        Ok(Some((xs, and(gs))))
    }

    fn pick_from(&mut self, set: Id) -> Res<Option<(Id, Bool)>> {
        Ok(Some(match self.cell(set).clone() {
            V::IntSet => (self.add(V::I(Int::fresh_const("int"))), t(true)),
            V::NatSet => {
                let i = self.fresh_int("nat", Known::Natural);
                (self.add(V::I(i.clone())), i.ge(Int::from_i64(0)))
            }
            V::Range(lo, hi) => {
                let i = self.fresh_int("int", Known::Between(lo.clone(), hi.clone()));
                let g = and([self.compare(Compare::Le, &lo, &i), self.compare(Compare::Le, &i, &hi)]);
                (self.add(V::I(i)), g)
            }
            V::Vague(known) => {
                let s = self.take(known);
                return self.pick_from(s);
            }
            V::Again(s) => return self.again(s, |e, s| e.pick_from(s)),
            V::Pow(s) => {
                let es = self.elems(s)?;
                let sub = es.into_iter().map(|(e, g)| (e, and([g, Bool::fresh_const("sub")]))).collect::<Vec<_>>();
                (self.add_set(sub), t(true))
            }
            V::Set(es) => {
                if es.is_empty() {
                    return Ok(None);
                }
                let o = self.oracle(es.len());
                let cells: Vec<Id> = es.iter().map(|e| e.0).collect();
                let c = self.merge(&o, &cells)?;
                (c, or(o.iter().zip(&es).map(|(o, e)| and([o.clone(), e.1.clone()]))))
            }
            V::FunSet(d, r) => {
                let (mut ps, mut gs) = (vec![], vec![]);
                for (k, g) in self.elems(d)? {
                    match self.pick_from(r)? {
                        Some((v, h)) => {
                            gs.push(or([not(&g), h]));
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                (self.function(ps)?, and(gs))
            }
            V::Tuples(ss) => {
                let Some((xs, g)) = self.pick_each(&ss)? else { return Ok(None) };
                (self.add(V::Tup(xs)), g)
            }
            V::Records(fs) => {
                let Some((xs, g)) = self.pick_each(&fs.iter().map(|f| f.1).collect::<Vec<_>>())? else { return Ok(None) };
                (self.add(V::Rec(fs.into_iter().map(|f| f.0).zip(xs).collect())), g)
            }
            V::Any(ss) if ss.iter().any(|s| !matches!(self.cell(s.0), V::Set(_))) => {
                let (mut cells, mut gs) = (vec![], vec![]);
                for (s, g) in ss {
                    if let Some((x, h)) = self.under(&g, |e| e.pick_from(s))? {
                        cells.push(x);
                        gs.push(and([g, h]));
                    }
                }
                if cells.is_empty() {
                    return Ok(None);
                }
                let o = self.oracle(cells.len());
                let c = self.merge(&o, &cells)?;
                (c, or(o.iter().zip(gs).map(|(o, g)| and([o.clone(), g]))))
            }
            V::Any(_) => {
                let s = self.expand(set)?;
                return self.pick_from(s);
            }
            V::Minus(a, b) | V::Both(a, b) => {
                let minus = matches!(self.cell(set), V::Minus(..));
                // Both orders are right, but the elements of an infinite set have no limits.
                let (a, b) = if !minus && self.size(a).is_none() { (b, a) } else { (a, b) };
                let Some((x, g)) = self.pick_from(a)? else { return Ok(None) };
                let m = self.under(&g, |e| e.member(x, b))?;
                (x, and([g, if minus { not(&m) } else { m }]))
            }
            V::Where(s, p) => {
                let Some((x, g)) = self.pick_from(s)? else { return Ok(None) };
                let p = self.under(&g, |e| e.test(&p, x))?;
                (x, and([g, p]))
            }
            // An element of { e: x \in S } is e for some x.
            V::Image(ss, body) => {
                let Some((xs, g)) = self.pick_each(&ss)? else { return Ok(None) };
                (self.under(&g, |e| e.run(&body, &xs, |e, b, env| e.eval(b, env)))?, g)
            }
            V::StrSet => return unsupported("a choice from STRING"),
            V::Seqs(_) => return unsupported("a choice from Seq(S), which has sequences of each length"),
            _ => return input(format!("{} is used as a set", self.kind(set))),
        }))
    }
}

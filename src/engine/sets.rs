//! Sets: is a value in one, take one of its elements, go through all of them.

use super::*;

pub(super) const MAX_POWERSET: usize = 12;

pub(super) const MAX_FUNCTIONS: usize = 5_000;

/// Sets for which a choice or a membership test need not compute the set.
pub(super) fn is_lazy(e: &E) -> bool {
    let ops = ["INT_RANGE", "SET_POWERSET", "SET_TIMES", "RECORD_SET", "SET_UNION2", "SET_FILTER", "FUN_SET", "Sequences!Seq", "constant"];
    match &e.k {
        K::IntSet | K::NatSet => true,
        K::Let(_, b) => is_lazy(b),
        K::Op(o, a) if &**o == "SET_MAP" => a[1..].chunks(2).any(|p| is_lazy(&p[1])),
        K::Op(o, a) if &**o == "SET_MINUS" => is_lazy(&a[0]),
        K::Op(o, a) if &**o == "SET_INTERSECT" => a.iter().any(is_lazy),
        K::Op(o, _) => ops.contains(&&**o),
        _ => false,
    }
}

/// Can the set be infinite, even if all that it reads is finite?
pub(super) fn is_endless(e: &E) -> bool {
    match &e.k {
        K::IntSet | K::NatSet => true,
        K::Op(o, a) => match &**o {
            "SET_MINUS" => is_endless(&a[0]),
            "SET_FILTER" => is_endless(&a[1]),
            "SET_INTERSECT" => a.iter().all(is_endless),
            "SET_UNION2" => a.iter().any(is_endless),
            _ => false,
        },
        _ => false,
    }
}

/// Does TLA+ specify the value of `e`, so that two translations of it have the same one? This can say no too often.
pub(super) fn is_specified(e: &E) -> bool {
    match &e.k {
        K::Op(o, a) => {
            let ok = match &**o {
                "FUN_APP" => matches!(a[0].ty, Ty::Tup(_) | Ty::Rec(_)),
                "EQ" | "NE" | "AND" | "OR" | ANY | "NOT" | "LT" | "LE" | "GT" | "GE" | "PLUS" | "MINUS" | "UNARY_MINUS" | "SET_IN" | "SET_NOT_IN"
                | "TUPLE" | "RECORD" | "SET_ENUM" | "SET_MAP" | "SET_FILTER" | "SET_TIMES" | "SET_UNION2" | "SET_MINUS" | "SET_INTERSECT"
                | "RECORD_SET" | "FUN_SET" | "INT_RANGE" | "SET_POWERSET" | "Variants!Variant" | "constant" => true,
                _ => false,
            };
            ok && a.iter().all(is_specified)
        }
        K::Let(ds, b) => is_specified(b) && ds.iter().all(|d| is_specified(&d.body)),
        _ => true,
    }
}

impl Engine {
    pub(super) fn subset(&mut self, a: Id, b: Id) -> Res<Bool> {
        if a == b {
            return Ok(t(true));
        }
        let a = self.expand(a)?;
        let V::Set(es) = self.cell(a).clone() else { unreachable!() };
        let mut c = vec![];
        for (e, g) in es {
            let m = self.member(e, b)?;
            let x = or([not(&g), m]);
            if x.as_bool() == Some(false) {
                return Ok(x);
            }
            c.push(x);
        }
        Ok(and(c))
    }

    pub fn member(&mut self, x: Id, set: Id) -> Res<Bool> {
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
            V::IntSet | V::StrSet => t(true),
            V::NatSet => match self.cell(x) {
                V::I(i) => self.compare("GE", i, &Int::from_i64(0)),
                _ => return input("Nat has only integers"),
            },
            _ => return input(format!("{} is used as a set", self.kind(set))),
        })
    }

    /// `x \in S`, where S need not be computed. This way, S can be infinite or large.
    pub(super) fn member_of(&mut self, x: Id, set: &E, env: &Env) -> Res<Bool> {
        if let K::Let(ds, b) = &set.k {
            return self.member_of(x, b, &bind_defs(env, ds));
        }
        match set.as_op() {
            Some(("constant", [s])) if is_lazy(s) => return self.member_of(x, s, env),
            Some(("FUN_SET", [d, r])) => {
                if let V::Fun(ps) = self.cell(x).clone() {
                    let d = self.eval(d, env)?;
                    let own = self.add_set(ps.iter().map(|p| (p.0, p.2.clone())));
                    let mut c = vec![self.equal(own, d)?];
                    for (_, v, g) in ps {
                        let m = self.member_of(v, r, env)?;
                        c.push(or([not(&g), m]));
                    }
                    return Ok(and(c));
                }
            }
            Some(("Sequences!Seq", [s])) => {
                if let V::Seq(xs, n) = self.cell(x).clone() {
                    let mut c = vec![];
                    for (i, x) in xs.into_iter().enumerate() {
                        let m = self.member_of(x, s, env)?;
                        c.push(or([not(&self.below(i, &n)), m]));
                    }
                    return Ok(and(c));
                }
            }
            Some(("INT_RANGE", [a, b])) => {
                let (V::I(i), lo, hi) = (self.cell(x).clone(), self.integer(a, env)?, self.integer(b, env)?) else {
                    return input("an interval has only integers");
                };
                return Ok(and([self.compare("LE", &lo, &i), self.compare("LE", &i, &hi)]));
            }
            Some(("SET_POWERSET", [s])) => {
                let V::Set(es) = self.cell(x).clone() else { return Ok(self.eval(set, env).and_then(|s| self.member(x, s))?) };
                let mut c = vec![];
                for (e, g) in es {
                    let m = self.member_of(e, s, env)?;
                    c.push(or([not(&g), m]));
                }
                return Ok(and(c));
            }
            Some(("SET_TIMES", ss)) => {
                if let V::Tup(xs) = self.cell(x).clone() {
                    let mut c = vec![];
                    for (x, s) in xs.iter().zip(ss) {
                        c.push(self.member_of(*x, s, env)?);
                    }
                    return Ok(and(c));
                }
            }
            Some(("RECORD_SET", a)) => {
                if let V::Rec(fs) = self.cell(x).clone() {
                    let mut c = vec![];
                    for p in a.chunks(2) {
                        let k = literal_name(&p[0])?;
                        let Some(f) = fs.iter().find(|f| *f.0 == *k) else {
                            return unsupported("a record and a set of records with different fields");
                        };
                        c.push(self.member_of(f.1, &p[1], env)?);
                    }
                    if fs.len() != a.len() / 2 {
                        return unsupported("a record and a set of records with different fields");
                    }
                    return Ok(and(c));
                }
            }
            Some(("SET_UNION2", [a, b])) => {
                let (a, b) = (self.member_of(x, a, env)?, self.member_of(x, b, env)?);
                return Ok(or([a, b]));
            }
            Some((o @ ("SET_MINUS" | "SET_INTERSECT"), [a, b])) => {
                let m = self.member_of(x, a, env)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let n = self.under(&m, |e| e.member_of(x, b, env))?;
                return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let m = self.member_of(x, s, env)?;
                if m.as_bool() == Some(false) {
                    return Ok(m);
                }
                let p = self.under(&m, |e| e.holds(p, &bind(env, v.as_name().unwrap(), x), false, false))?;
                return Ok(and([m, p]));
            }
            _ => (),
        }
        let s = self.eval(set, env)?;
        self.member(x, s)
    }

    /// Turns a powerset into a set of its subsets, and leaves a finite set as it is.
    pub(super) fn expand(&mut self, set: Id) -> Res<Id> {
        match self.cell(set).clone() {
            V::Set(_) => Ok(set),
            V::Pow(s) => {
                let s = self.expand(s)?;
                let V::Set(es) = self.cell(s).clone() else { unreachable!() };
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
                Ok(self.add_set(subsets))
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
                Ok(self.add_set(es))
            }
            V::IntSet | V::NatSet | V::StrSet => unsupported("going through the elements of an infinite set"),
            _ => input(format!("{} is used as a set", self.kind(set))),
        }
    }

    pub fn elems(&mut self, set: Id) -> Res<Vec<(Id, Bool)>> {
        let s = self.expand(set)?;
        let V::Set(es) = self.cell(s).clone() else { unreachable!() };
        self.spend(es.len())?;
        Ok(es)
    }

    /// Takes some element of a set, and says when it is one: `None` if the set has no possible elements.
    pub(super) fn pick_from(&mut self, set: Id) -> Res<Option<(Id, Bool)>> {
        Ok(Some(match self.cell(set).clone() {
            V::IntSet => (self.add(V::I(Int::fresh_const("int"))), t(true)),
            V::NatSet => {
                let i = self.fresh_int("nat", Known::Natural);
                (self.add(V::I(i.clone())), i.ge(Int::from_i64(0)))
            }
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
            V::StrSet => return unsupported("a choice from STRING"),
            _ => return input(format!("{} is used as a set", self.kind(set))),
        }))
    }

    /// `pick_from` for an expression, so that the set can be infinite or large.
    pub fn pick(&mut self, set: &E, env: &Env) -> Res<Option<(Id, Bool)>> {
        if let K::Let(ds, b) = &set.k {
            return self.pick(b, &bind_defs(env, ds));
        }
        if let Some((e, env)) = set.as_name().and_then(|n| definition(env, n)) {
            if is_lazy(&e) && is_specified(&e) {
                return self.pick(&e, &env);
            }
        }
        match set.as_op() {
            Some(("constant", [s])) if is_lazy(s) => self.pick(s, env),
            // An element of { e: x \in S } is e for some x.
            Some(("SET_MAP", a)) if is_lazy(set) => {
                let (mut inner, mut gs) = (env.clone(), vec![]);
                for p in a[1..].chunks(2) {
                    let Some((x, g)) = self.pick(&p[1], env)? else { return Ok(None) };
                    inner = bind(&inner, p[0].as_name().unwrap(), x);
                    gs.push(g);
                }
                let g = and(gs);
                Ok(Some((self.under(&g, |e| e.eval(&a[0], &inner))?, g)))
            }
            Some(("FUN_SET", [d, r])) => {
                let d = self.eval(d, env)?;
                let (mut ps, mut gs) = (vec![], vec![]);
                for (k, g) in self.elems(d)? {
                    match self.pick(r, env)? {
                        Some((v, h)) => {
                            gs.push(or([not(&g), h]));
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                Ok(Some((self.function(ps)?, and(gs))))
            }
            Some(("INT_RANGE", [a, b])) => {
                let (lo, hi) = (self.integer(a, env)?, self.integer(b, env)?);
                let i = self.fresh_int("int", Known::Between(lo.clone(), hi.clone()));
                let g = and([self.compare("LE", &lo, &i), self.compare("LE", &i, &hi)]);
                Ok(Some((self.add(V::I(i)), g)))
            }
            Some(("SET_TIMES", ss)) => {
                let (mut xs, mut gs) = (vec![], vec![]);
                for s in ss {
                    let Some((x, g)) = self.pick(s, env)? else { return Ok(None) };
                    xs.push(x);
                    gs.push(g);
                }
                Ok(Some((self.add(V::Tup(xs)), and(gs))))
            }
            Some(("RECORD_SET", a)) => {
                let (mut xs, mut gs) = (vec![], vec![]);
                for p in a.chunks(2) {
                    let Some((x, g)) = self.pick(&p[1], env)? else { return Ok(None) };
                    xs.push((literal_name(&p[0])?.into(), x));
                    gs.push(g);
                }
                Ok(Some((self.record(xs), and(gs))))
            }
            Some((o @ ("SET_MINUS" | "SET_INTERSECT"), [a, b])) if is_lazy(set) => {
                // Both orders are right, but the elements of an infinite set have no limits.
                let (a, b) = if o == "SET_INTERSECT" && is_endless(a) { (b, a) } else { (a, b) };
                let Some((x, g)) = self.pick(a, env)? else { return Ok(None) };
                let m = self.under(&g, |e| e.member_of(x, b, env))?;
                Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))
            }
            Some(("SET_FILTER", [v, s, p])) => {
                let Some((x, g)) = self.pick(s, env)? else { return Ok(None) };
                let p = self.under(&g, |e| e.holds(p, &bind(env, v.as_name().unwrap(), x), false, false))?;
                Ok(Some((x, and([g, p]))))
            }
            _ => {
                let s = self.eval(set, env)?;
                self.pick_from(s)
            }
        }
    }
}

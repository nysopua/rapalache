//! Functions, sequences, records and variants.

use super::*;

impl Engine {
    /// Is `i` a position in a sequence of `n` elements? Positions start at 0 here.
    pub(super) fn below(&self, i: usize, n: &Int) -> Bool {
        self.compare("LT", &Int::from_u64(i as u64), n)
    }

    pub(super) fn tag(&mut self, s: &str) -> Int {
        let id = self.string(s);
        let V::S(i) = self.cell(id) else { unreachable!() };
        i.clone()
    }

    pub(super) fn has_tag(&mut self, tag: &Int, s: &str) -> Bool {
        eq_int(tag, &self.tag(s))
    }

    /// Changes the guards so that of equal cells, only the first one that is there counts.
    pub(super) fn once(&mut self, cells: Vec<(Id, Bool)>) -> Res<Vec<(Id, Bool)>> {
        let ids: HashSet<Id> = cells.iter().map(|c| c.0).collect();
        if ids.len() == cells.len() && ids.iter().all(|i| self.plain[*i as usize]) {
            return Ok(cells);
        }
        let mut r: Vec<(Id, Bool)> = vec![];
        for (x, g) in cells {
            let mut c = vec![g];
            for (y, h) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&and([h.clone(), q])));
            }
            r.push((x, and(c)));
        }
        Ok(r)
    }

    /// A function from its possible pairs. If an argument comes twice, the first pair counts.
    pub(super) fn function(&mut self, pairs: Vec<(Id, Id, Bool)>) -> Res<Id> {
        let vs: Vec<Id> = pairs.iter().map(|p| p.1).collect();
        let ks = self.once(pairs.into_iter().map(|(k, _, g)| (k, g)).collect())?;
        let r = ks.into_iter().zip(vs).map(|((k, g), v)| (k, v, g)).filter(|p| p.2.as_bool() != Some(false)).collect();
        Ok(self.add(V::Fun(r)))
    }

    /// `SetAsFun(S)` for a set of pairs. If several pairs have the same argument, the solver chooses one.
    pub(super) fn set_as_fun(&mut self, set: Id) -> Res<Id> {
        if let Some((r, open)) = self.as_fun.get(&set).cloned() {
            self.guess(open);
            return Ok(r);
        }
        let mut pairs = vec![];
        for (p, g) in self.elems(set)? {
            match self.cell(p) {
                V::Tup(x) if x.len() == 2 => pairs.push((x[0], x[1], g)),
                _ => return input("SetAsFun needs a set of pairs"),
            }
        }
        let mut open = vec![];
        for (i, (k, v, g)) in pairs.iter().enumerate() {
            for (l, w, h) in &pairs[..i] {
                let same = self.equal(*k, *l)?;
                if same.as_bool() == Some(false) {
                    // The values may be such that they cannot be compared.
                    continue;
                }
                let other = not(&self.equal(*v, *w)?);
                if other.as_bool() != Some(false) {
                    open.push(and([g.clone(), h.clone(), same, other]));
                }
            }
        }
        let r = if !open.is_empty() {
            // The pair with the lowest rank wins. If ranks are equal, it is the first of them.
            let rank: Vec<Int> = pairs.iter().map(|_| Int::fresh_const("rank")).collect();
            let mut out = vec![];
            for (i, (k, v, g)) in pairs.iter().enumerate() {
                let mut c = vec![g.clone()];
                for (j, (l, _, h)) in pairs.iter().enumerate().filter(|x| x.0 != i) {
                    let q = self.equal(*k, *l)?;
                    let before = if j < i { rank[j].le(&rank[i]) } else { rank[j].lt(&rank[i]) };
                    c.push(not(&and([h.clone(), q, before])));
                }
                out.push((*k, *v, and(c)));
            }
            self.add(V::Fun(out))
        } else {
            self.function(pairs)?
        };
        let open = or(open);
        self.as_fun.insert(set, (r, open.clone()));
        self.guess(open);
        Ok(r)
    }

    /// `f[x]` for a function or a sequence. Outside of the domain, nothing is known about the result.
    pub(super) fn apply(&mut self, f: Id, x: Id, ty: &Ty) -> Res<Id> {
        let result = match self.cell(f) {
            V::Fun(ps) => ps.first().map(|p| p.1),
            V::Seq(xs, _) => xs.first().copied(),
            _ => None,
        };
        let plain = result.is_some_and(|r| self.is_plain_type(r));
        let key = (f, x, (!plain).then(|| ty.clone()));
        if let Some((r, v, cut)) = self.apps.get(&key).cloned() {
            self.cut.extend(cut);
            self.note(v);
            return Ok(r);
        }
        let (mut gs, mut cs) = (vec![], vec![]);
        match (self.cell(f).clone(), self.cell(x).clone()) {
            (V::Fun(ps), _) => {
                for (k, v, g) in ps {
                    let q = self.equal(x, k)?;
                    if q.as_bool() != Some(false) {
                        gs.push(and([g, q]));
                        cs.push(v);
                    }
                }
            }
            (V::Seq(xs, n), V::I(i)) => {
                for (j, x) in xs.into_iter().enumerate() {
                    gs.push(and([eq_int(&i, &Int::from_u64(j as u64 + 1)), self.below(j, &n)]));
                    cs.push(x);
                }
            }
            _ => return input(format!("{} is applied to {}", self.kind(f), self.kind(x))),
        }
        let (none, mut cut) = (not(&or(gs.iter().cloned())), vec![]);
        let (r, mut v) = self.watch(|e| e.choose_known(gs, cs, ty))?;
        if !plain && !ty.is_known() {
            // The same f[x] can be there with its whole type, and then it has another value.
            cut.push(none.clone());
            v = or([v, none]);
        }
        self.cut.extend(cut.iter().cloned());
        self.apps.insert(key, (r, v.clone(), cut));
        self.note(v);
        Ok(r)
    }

    /// The cell whose guard holds, where at most one does. If none does, the result can be anything.
    pub(super) fn choose_known(&mut self, gs: Vec<Bool>, cs: Vec<Id>, ty: &Ty) -> Res<Id> {
        let (mut gs, mut cs): (Vec<_>, Vec<_>) =
            gs.into_iter().zip(cs).filter(|(g, _)| g.as_bool() != Some(false)).unzip();
        if let Some(i) = gs.iter().position(|g| g.as_bool() == Some(true)) {
            return Ok(cs[i]);
        }
        if cs.is_empty() {
            return self.unspecified(None, ty, t(true));
        }
        let none = not(&or(gs.iter().cloned()));
        cs.push(self.unspecified(self.largest(&cs), ty, none.clone())?);
        gs.push(none);
        self.merge(&gs, &cs)
    }

    /// The sequence of these states, each as a record with these fields.
    pub fn history(&mut self, states: &[&State], fields: &[Rc<str>]) -> Id {
        let record = |s: &&State| V::Rec(fields.iter().map(|f| (f.clone(), s[f])).collect());
        let records: Vec<V> = states.iter().map(record).collect();
        let xs: Vec<Id> = records.into_iter().map(|r| self.add(r)).collect();
        let n = Int::from_u64(xs.len() as u64);
        self.add(V::Seq(xs, n))
    }

    pub(super) fn sequence(&mut self, s: Id) -> Res<(Vec<Id>, Int)> {
        match self.cell(s) {
            V::Seq(xs, n) => Ok((xs.clone(), n.clone())),
            _ => input(format!("{} is used as a sequence", self.kind(s))),
        }
    }

    /// A sequence of the first `n` of the elements.
    pub(super) fn add_seq(&mut self, mut xs: Vec<Id>, n: Int) -> Id {
        if let Some(n) = literal(&n) {
            xs.truncate(n as usize);
        }
        self.add(V::Seq(xs, n))
    }

    pub(super) fn either(&mut self, c: &Bool, a: Id, b: Id) -> Res<Id> {
        match c.as_bool() {
            Some(x) => Ok(if x { a } else { b }),
            None => self.merge(&[c.clone(), not(c)], &[a, b]),
        }
    }

    pub(super) fn append(&mut self, s: Id, x: Id) -> Res<Id> {
        let (mut xs, n) = self.sequence(s)?;
        for (i, y) in xs.iter_mut().enumerate() {
            let end = eq_int(&n, &Int::from_u64(i as u64));
            *y = self.either(&end, x, *y)?;
        }
        xs.push(x);
        let n = self.arith("PLUS", &n, &Int::from_i64(1))?;
        Ok(self.add_seq(xs, n))
    }

    pub(super) fn concat(&mut self, a: Id, b: Id) -> Res<Id> {
        let ((xs, m), (ys, n)) = (self.sequence(a)?, self.sequence(b)?);
        let mut out = vec![];
        for p in 0..xs.len() + ys.len() {
            let (mut gs, mut cs) = (vec![], vec![]);
            if let Some(x) = xs.get(p) {
                gs.push(self.below(p, &m));
                cs.push(*x);
            }
            for (j, y) in ys.iter().enumerate().take(p + 1).filter(|(j, _)| p - j <= xs.len()) {
                gs.push(eq_int(&m, &Int::from_u64((p - j) as u64)));
                cs.push(*y);
            }
            out.push(self.pick_known(gs, cs)?);
        }
        let n = self.arith("PLUS", &m, &n)?;
        Ok(self.add_seq(out, n))
    }

    /// `merge` for a place that is not used if no guard holds.
    pub(super) fn pick_known(&mut self, gs: Vec<Bool>, cs: Vec<Id>) -> Res<Id> {
        let last = cs[cs.len() - 1];
        let (gs, cs): (Vec<_>, Vec<_>) = gs.into_iter().zip(cs).filter(|(g, _)| g.as_bool() != Some(false)).unzip();
        if let Some(i) = gs.iter().position(|g| g.as_bool() == Some(true)) {
            return Ok(cs[i]);
        }
        if cs.is_empty() { Ok(last) } else { self.merge(&gs, &cs) }
    }

    /// The elements from position `from + 1` to position `to`, as far as the sequence has them.
    pub(super) fn slice(&mut self, s: Id, from: &Int, to: &Int) -> Res<Id> {
        let (xs, n) = self.sequence(s)?;
        let zero = Int::from_i64(0);
        let from = ite_int(&self.compare("LT", from, &zero), &zero, from);
        let to = ite_int(&self.compare("LT", &n, to), &n, to);
        let len = self.arith("MINUS", &to, &from)?;
        let len = ite_int(&self.compare("LT", &len, &zero), &zero, &len);
        let mut out = vec![];
        for p in 0..xs.len() {
            let gs = (p..xs.len()).map(|q| eq_int(&from, &Int::from_u64((q - p) as u64))).collect();
            out.push(self.pick_known(gs, xs[p..].to_vec())?);
        }
        Ok(self.add_seq(out, len))
    }

    pub(super) fn record(&mut self, mut fields: Vec<(Rc<str>, Id)>) -> Id {
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        self.add(V::Rec(fields))
    }

    pub(super) fn variant(&self, v: Id) -> Res<(Int, Vec<(Rc<str>, Id)>)> {
        match self.cell(v) {
            V::Variant(i, xs) => Ok((i.clone(), xs.clone())),
            _ => input(format!("{} is used as a variant", self.kind(v))),
        }
    }

    /// `f[i]` for a tuple or a record.
    pub(super) fn part(&mut self, f: Id, i: &E) -> Res<Id> {
        match self.cell(f) {
            V::Tup(xs) => match &i.k {
                K::Int(n) => match n.parse::<usize>().ok().and_then(|n| xs.get(n.wrapping_sub(1))) {
                    Some(x) => Ok(*x),
                    None => input(format!("a tuple has no element {n}")),
                },
                _ => unsupported("an index into a tuple that is not a constant"),
            },
            V::Rec(fs) => {
                let k = literal_name(i)?;
                match fs.iter().find(|x| *x.0 == *k) {
                    Some(x) => Ok(x.1),
                    None => input(format!("a record has no field {k}")),
                }
            }
            _ => unreachable!("the callers check that it is a tuple or a record"),
        }
    }

    /// Is `k` in the domain of a function or a sequence?
    pub(super) fn has_place(&mut self, f: Id, k: Id) -> Res<Bool> {
        match (self.cell(f).clone(), self.cell(k).clone()) {
            (V::Fun(ps), _) => {
                let own = self.add_set(ps.into_iter().map(|p| (p.0, p.2)));
                self.member(k, own)
            }
            (V::Seq(_, n), V::I(i)) => {
                Ok(and([self.compare("GE", &i, &Int::from_i64(1)), self.compare("LE", &i, &n)]))
            }
            _ => input(format!("{} has no such place", self.kind(f))),
        }
    }

    /// `[f EXCEPT ![path] = v]`
    pub(super) fn update(&mut self, f: Id, path: &[E], v: Id, env: &Env) -> Res<Id> {
        let Some((i, rest)) = path.split_first() else { return Ok(v) };
        match self.cell(f).clone() {
            V::Fun(mut ps) => {
                let k = self.eval(i, env)?;
                for (l, w, _) in &mut ps {
                    let q = self.equal(k, *l)?;
                    if q.as_bool() != Some(false) {
                        let new = self.update(*w, rest, v, env)?;
                        *w = self.either(&q, new, *w)?;
                    }
                }
                return Ok(self.add(V::Fun(ps)));
            }
            V::Seq(mut xs, n) => {
                let k = self.integer(i, env)?;
                for (j, x) in xs.iter_mut().enumerate() {
                    let q = eq_int(&k, &Int::from_u64(j as u64 + 1));
                    if q.as_bool() != Some(false) {
                        let new = self.update(*x, rest, v, env)?;
                        *x = self.either(&q, new, *x)?;
                    }
                }
                return Ok(self.add(V::Seq(xs, n)));
            }
            V::Tup(_) | V::Rec(_) => (),
            _ => return input(format!("EXCEPT for {}", self.kind(f))),
        }
        let old = self.part(f, i)?;
        let new = self.update(old, rest, v, env)?;
        let cell = match self.cell(f).clone() {
            V::Tup(mut xs) => {
                let K::Int(n) = &i.k else { unreachable!() };
                xs[n.parse::<usize>().unwrap() - 1] = new;
                V::Tup(xs)
            }
            V::Rec(mut fs) => {
                let k = literal_name(i)?;
                fs.iter_mut().find(|x| *x.0 == *k).unwrap().1 = new;
                V::Rec(fs)
            }
            _ => unreachable!("only tuples and records come here"),
        };
        Ok(self.add(cell))
    }
}

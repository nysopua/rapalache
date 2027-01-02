//! A choice between several values, and one value made of them.

use super::*;

impl Engine {
    /// `n` formulas, exactly one of which holds in each model. Which one is up to the solver.
    pub fn oracle(&mut self, n: usize) -> Vec<Bool> {
        let mut r = vec![];
        let mut before = vec![];
        for _ in 1..n {
            let p = Bool::fresh_const("pick");
            r.push(and(before.iter().cloned().chain([p.clone()])));
            // Keep one formula for "none so far", so that the size of all of them together stays linear.
            before = vec![and(before.into_iter().chain([not(&p)]))];
        }
        r.push(and(before));
        r
    }

    /// The cell whose guard holds. If no guard holds, the result is some value of the same shape.
    /// This is CherryPick in Apalache.
    pub fn merge(&mut self, guards: &[Bool], cells: &[Id]) -> Res<Id> {
        let mut gs: Vec<Bool> = vec![];
        let mut cs: Vec<Id> = vec![];
        for (g, c) in guards.iter().zip(cells) {
            match cs.iter().position(|x| x == c) {
                Some(i) => gs[i] = or([gs[i].clone(), g.clone()]),
                None => {
                    gs.push(g.clone());
                    cs.push(*c);
                }
            }
        }
        if cs.len() == 1 {
            return Ok(cs[0]);
        }
        let vs: Vec<V> = cs.iter().map(|c| self.cell(*c).clone()).collect();
        let mixed = |e: &Engine| {
            unsupported(format!("a choice between {} and {}", e.kind(cs[0]), e.kind(*cs.last().unwrap())))
        };
        match &vs[0] {
            V::B(_) => {
                let mut r = None;
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let V::B(b) = v else { return mixed(self) };
                    r = Some(r.map_or(b.clone(), |r| ite_bool(g, b, &r)));
                }
                Ok(self.add(V::B(r.unwrap())))
            }
            V::I(_) | V::S(_) => {
                let is_int = matches!(vs[0], V::I(_));
                let mut r = None;
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let i = match v {
                        V::I(i) if is_int => i,
                        V::S(i) if !is_int => i,
                        _ => return mixed(self),
                    };
                    r = Some(r.map_or(i.clone(), |r| ite_int(g, i, &r)));
                }
                let r = r.unwrap();
                Ok(self.add(if is_int { V::I(r) } else { V::S(r) }))
            }
            V::Tup(first) => {
                let mut parts = vec![];
                for i in 0..first.len() {
                    let mut col = vec![];
                    for v in &vs {
                        match v {
                            V::Tup(x) if x.len() == first.len() => col.push(x[i]),
                            _ => return mixed(self),
                        }
                    }
                    parts.push(self.merge(&gs, &col)?);
                }
                Ok(self.add(V::Tup(parts)))
            }
            V::Rec(first) => {
                let mut parts = vec![];
                for (i, (name, _)) in first.iter().enumerate() {
                    let mut col = vec![];
                    for v in &vs {
                        match v {
                            V::Rec(x) if x.len() == first.len() && x[i].0 == *name => col.push(x[i].1),
                            V::Rec(_) => return unsupported("a choice between records with different fields"),
                            _ => return mixed(self),
                        }
                    }
                    parts.push((name.clone(), self.merge(&gs, &col)?));
                }
                Ok(self.add(V::Rec(parts)))
            }
            V::Seq(..) => {
                let mut seqs = vec![];
                for c in &cs {
                    seqs.push(self.sequence(*c)?);
                }
                let mut out = vec![];
                for i in 0..seqs.iter().map(|s| s.0.len()).max().unwrap() {
                    let has: Vec<_> = gs.iter().zip(&seqs).filter(|(_, s)| i < s.0.len()).collect();
                    let g2: Vec<Bool> = has.iter().map(|x| x.0.clone()).collect();
                    let c2: Vec<Id> = has.iter().map(|x| x.1 .0[i]).collect();
                    out.push(self.merge(&g2, &c2)?);
                }
                let mut n = seqs.last().unwrap().1.clone();
                for (g, s) in gs.iter().zip(&seqs).rev().skip(1) {
                    n = ite_int(g, &s.1, &n);
                }
                Ok(self.add_seq(out, n))
            }
            V::Variant(..) => {
                let mut tag: Option<Int> = None;
                let mut opts: Vec<(Rc<str>, Vec<Bool>, Vec<Id>)> = vec![];
                for (g, v) in gs.iter().zip(&vs).rev() {
                    let V::Variant(i, xs) = v else { return mixed(self) };
                    tag = Some(tag.map_or(i.clone(), |r| ite_int(g, i, &r)));
                    for (n, x) in xs {
                        let at = opts.iter().position(|o| o.0 == *n).unwrap_or_else(|| {
                            opts.push((n.clone(), vec![], vec![]));
                            opts.len() - 1
                        });
                        opts[at].1.push(g.clone());
                        opts[at].2.push(*x);
                    }
                }
                opts.sort_by(|a, b| a.0.cmp(&b.0));
                let mut out = vec![];
                for (n, g2, c2) in opts {
                    out.push((n, self.merge(&g2, &c2)?));
                }
                Ok(self.add(V::Variant(tag.unwrap(), out)))
            }
            V::Fun(_) => {
                let mut funs = vec![];
                for v in &vs {
                    let V::Fun(ps) = v else { return mixed(self) };
                    funs.push(ps.clone());
                }
                let mut count: HashMap<Id, usize> = HashMap::new();
                for p in funs.iter().flatten() {
                    *count.entry(p.0).or_default() += 1;
                }
                // As for sets below: arguments of several functions stay, the others share new cells.
                let mut slots: Vec<(Vec<Bool>, Vec<Id>, Vec<Id>, Vec<Bool>)> = vec![];
                let mut at: HashMap<Id, usize> = HashMap::new();
                let mut rest = vec![];
                for (g, ps) in gs.iter().zip(&funs) {
                    let mut own = vec![];
                    for (k, v, m) in ps {
                        if count[k] == 1 {
                            own.push((*k, *v, m.clone()));
                            continue;
                        }
                        let i = *at.entry(*k).or_insert_with(|| {
                            slots.push(Default::default());
                            slots.len() - 1
                        });
                        let s = &mut slots[i];
                        s.0.push(g.clone());
                        s.1.push(*k);
                        s.2.push(*v);
                        s.3.push(and([g.clone(), m.clone()]));
                    }
                    rest.push(own);
                }
                for i in 0..rest.iter().map(Vec::len).max().unwrap_or(0) {
                    let mut s: (Vec<Bool>, Vec<Id>, Vec<Id>, Vec<Bool>) = Default::default();
                    for (g, own) in gs.iter().zip(&rest) {
                        if let Some((k, v, m)) = own.get(i) {
                            s.0.push(g.clone());
                            s.1.push(*k);
                            s.2.push(*v);
                            s.3.push(and([g.clone(), m.clone()]));
                        }
                    }
                    slots.push(s);
                }
                let mut out = vec![];
                for (g2, ks, xs, ms) in slots {
                    let m = or(ms);
                    if m.as_bool() != Some(false) {
                        out.push((self.merge(&g2, &ks)?, self.merge(&g2, &xs)?, m));
                    }
                }
                Ok(self.add(V::Fun(out)))
            }
            _ => {
                // `settle` leaves these sets as they are, since they have many elements, or infinitely many.
                if vs.iter().any(|v| !matches!(v, V::Set(_))) {
                    let cs = cs.iter().map(|c| self.settle(*c)).collect::<Res<Vec<_>>>()?;
                    if cs.iter().any(|c| !matches!(self.cell(*c), V::Set(_))) {
                        return Ok(self.add(V::Any(cs.into_iter().zip(gs).collect())));
                    }
                    return self.merge(&gs, &cs);
                }
                let mut sets = vec![];
                for c in &cs {
                    sets.push(self.elems(*c)?);
                }
                // A cell that is in several sets stays as it is.
                let mut count: HashMap<Id, usize> = HashMap::new();
                for (e, _) in sets.iter().flatten() {
                    *count.entry(*e).or_default() += 1;
                }
                let mut out = vec![];
                let mut rest: Vec<Vec<(Id, Bool)>> = vec![];
                for (g, s) in gs.iter().zip(&sets) {
                    let mut own = vec![];
                    for (e, m) in s {
                        let m = and([g.clone(), m.clone()]);
                        if count[e] > 1 { out.push((*e, m)) } else { own.push((*e, m)) }
                    }
                    rest.push(own);
                }
                // Of the others, the i-th cells of all sets share one new cell, since only one set is taken.
                for i in 0..rest.iter().map(Vec::len).max().unwrap_or(0) {
                    let (mut g2, mut c2, mut m2) = (vec![], vec![], vec![]);
                    for (g, own) in gs.iter().zip(&rest) {
                        if let Some((e, m)) = own.get(i) {
                            g2.push(g.clone());
                            c2.push(*e);
                            m2.push(m.clone());
                        }
                    }
                    out.push((self.merge(&g2, &c2)?, or(m2)));
                }
                Ok(self.add_set(out))
            }
        }
    }

    /// Of cells of one type, one with the most possible elements.
    pub(super) fn largest(&self, cells: &[Id]) -> Option<Id> {
        cells.iter().copied().max_by_key(|c| match self.cell(*c) {
            V::Set(x) => x.len(),
            V::Fun(x) => x.len(),
            V::Seq(x, _) => x.len(),
            _ => 0,
        })
    }

    /// Do the cells say all about the type of the value?
    pub(super) fn is_plain_type(&self, id: Id) -> bool {
        match self.cell(id) {
            V::B(_) | V::I(_) | V::S(_) => true,
            V::Tup(xs) => xs.iter().all(|x| self.is_plain_type(*x)),
            V::Rec(xs) => xs.iter().all(|x| self.is_plain_type(x.1)),
            _ => false,
        }
    }

    /// Is there a set, a function or a sequence in the value? Then a cell cannot stand for all values of the type.
    pub(super) fn has_elements(&self, id: Id) -> bool {
        match self.cell(id) {
            V::B(_) | V::I(_) | V::S(_) => false,
            V::Tup(xs) => xs.iter().any(|x| self.has_elements(*x)),
            V::Rec(xs) => xs.iter().any(|x| self.has_elements(x.1)),
            V::Variant(_, xs) => xs.iter().any(|x| self.has_elements(x.1)),
            _ => true,
        }
    }
}

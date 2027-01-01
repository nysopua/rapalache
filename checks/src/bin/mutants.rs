//! Puts mistakes into a copy of the code, one at a time, and checks that the tests or the random specs notice each.
//!
//! Add a mutant here for each new kind of rule. `--only=WORD` tries only the mutants with this word in their name,
//! and `--part=2/8` the second of 8 parts, for several machines.
//! `--random` leaves out the tests. Then it shows which mistakes the random specs would find without a test for each.
//! `--quint=path/to/quint` also uses the random specs in Quint.
//! Other arguments are passed on to cargo, such as `--features gh-release`.

use std::path::{Path, PathBuf};
use std::process::{exit, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Mutant {
    name: &'static str,
    /// In `src`
    file: &'static str,
    /// Its first occurrence is replaced.
    old: &'static str,
    new: &'static str,
}

#[rustfmt::skip]
const MUTANTS: &[Mutant] = &[
    Mutant {
        name: "set equality in one direction",
        file: "engine",
        old: "and([x, self.subset(b, a)?])",
        new: "x",
    },
    Mutant {
        name: "absent cells hide equal ones",
        file: "engine",
        old: r#"for (y, h) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&and([h.clone(), q])));"#,
        new: r#"for (y, _) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&q));"#,
    },
    Mutant {
        name: "a merged set forgets its guards",
        file: "engine",
        old: "m2.push(m.clone());",
        new: "m2.push(t(true)); let _ = m;",
    },
    Mutant {
        name: "a merged set repeats its first cell",
        file: "engine",
        old: "Some((e, m)) = own.get(i)",
        new: "Some((e, m)) = own.first()",
    },
    Mutant {
        name: "a witness for FORALL",
        file: "engine",
        old: r#"if (o == "EXISTS3") != neg && witness {"#,
        new: "if witness {",
    },
    Mutant {
        name: "a witness in the condition of IF",
        file: "engine",
        old: r#"let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.holds"#,
        new: r#"let c = self.holds(c, env, false, true)?;
                match c.as_bool() {
                    Some(true) => return self.holds"#,
    },
    Mutant {
        name: "CASE ignores the order of its arms",
        file: "engine",
        old: "before = and([before, not(&g)]);",
        new: "",
    },
    Mutant {
        name: "a wrong remainder",
        file: "engine",
        old: r#""MOD" => a.modulo(b)"#,
        new: r#""MOD" => a.rem(b)"#,
    },
    Mutant {
        name: "invariants are checked only at the start",
        file: "checker",
        old: "old.get(v) == next.get(v)",
        new: "{ let _ = (v, next); true }",
    },
    Mutant {
        name: "the next state forgets the condition",
        file: "checker",
        old: "and([o.clone(), x.cond.clone()])",
        new: "o.clone()",
    },
    Mutant {
        name: "function equality in one direction",
        file: "engine",
        old: "c.push(or([not(h)].into_iter().chain(b)));",
        new: "let _ = (h, b);",
    },
    Mutant {
        name: "function equality ignores the values",
        file: "engine",
        old: "d.push(and([h.clone(), q.clone(), r]));",
        new: "{ let _ = r; d.push(and([h.clone(), q.clone()])); }",
    },
    Mutant {
        name: "put keeps the old value",
        file: "engine",
        old: "let g = and([g, not(&q)]);",
        new: "let _ = q;",
    },
    Mutant {
        name: "put replaces nothing",
        file: "engine",
        old: "let mut out = vec![(k, v, t(true))];",
        new: r#"let mut out = vec![];
                let _ = v;"#,
    },
    Mutant {
        name: "EXCEPT changes all values",
        file: "engine",
        old: "*w = self.either(&q, new, *w)?;",
        new: "{ let _ = q; *w = new; }",
    },
    Mutant {
        name: "EXCEPT of a sequence counts from 0",
        file: "engine",
        old: "let q = eq_int(&k, &Int::from_u64(j as u64 + 1));",
        new: "let q = eq_int(&k, &Int::from_u64(j as u64));",
    },
    Mutant {
        name: "a merged function forgets its guards",
        file: "engine",
        old: r#"s.3.push(and([g.clone(), m.clone()]));
                    }
                    rest"#,
        new: r#"s.3.push(g.clone());
                    }
                    rest"#,
    },
    Mutant {
        name: "sequences are equal without the same length",
        file: "engine",
        old: "let mut c = vec![eq_int(&m, &n)];",
        new: "let mut c = vec![t(true)];",
    },
    Mutant {
        name: "append always writes at the end",
        file: "engine",
        old: "*y = self.either(&end, x, *y)?;",
        new: "let _ = (end, y);",
    },
    Mutant {
        name: "concatenation is off by one",
        file: "engine",
        old: "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64)));",
        new: "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64 + 1)));",
    },
    Mutant {
        name: "a slice can have a negative length",
        file: "engine",
        old: r#"let len = ite_int(&self.compare("LT", &len, &zero), &zero, &len);"#,
        new: "",
    },
    Mutant {
        name: "a fold goes on after the end",
        file: "engine",
        old: "(x, self.below(i, &n))).collect();",
        new: "{ let _ = (i, &n); (x, t(true)) }).collect();",
    },
    Mutant {
        name: "a fold over a set counts equal elements twice",
        file: "engine",
        old: "steps = self.once(es)?;",
        new: "steps = es;",
    },
    Mutant {
        name: "variants are equal without the same value",
        file: "engine",
        old: "c.push(or([not(&is), q]));",
        new: "let _ = q;",
    },
    Mutant {
        name: "VariantFilter takes all",
        file: "engine",
        old: "es.push((x.1, and([g, self.has_tag(&i, n)])));",
        new: "{ let _ = i; es.push((x.1, g)); }",
    },
    Mutant {
        name: "a chosen function has values of absent elements",
        file: "engine",
        old: r#"gs.push(or([not(&g), h]));
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                Ok(Some"#,
        new: r#"let _ = h;
                            ps.push((k, v, g));
                        }
                        None => gs.push(not(&g)),
                    }
                }
                Ok(Some"#,
    },
    Mutant {
        name: "a CHOOSE from nothing has a fixed value",
        file: "engine",
        old: "return self.unspecified(None, &e.ty, t(true));",
        new: "return self.default(&e.ty);",
    },
    Mutant {
        name: "an unknown variant has only the tags of its example",
        file: "engine",
        old: "for (tag, t) in ts.iter() {",
        new: "for (tag, t) in ts.iter().filter(|t| xs.iter().any(|x| *x.0 == *t.0)) {",
    },
    Mutant {
        name: "the wrong tag gives the value of another cell",
        file: "engine",
        old: "self.choose_known(vec![is], vec![x.1], &e.ty)?",
        new: "{ let _ = is; x.1 }",
    },
    Mutant {
        name: "an empty range removes the state",
        file: "engine",
        old: "Ok(Some((self.add(V::I(i)), g)))",
        new: "{ self.side.push(g.clone()); Ok(Some((self.add(V::I(i)), g))) }",
    },
    Mutant {
        name: "an implication forgets one case",
        file: "trans",
        old: "alternatives(vec![not(&a[0]), and(a.clone())])",
        new: "alternatives(vec![a[1].clone()])",
    },
    Mutant {
        name: "a..b has all numbers that are possible",
        file: "engine",
        old: r#"r.push((self.add(V::I(i)), g));"#,
        new: r#"r.push((self.add(V::I(i)), t(true)));"#,
    },
    Mutant {
        name: "the limits of a choice are those of its first case",
        file: "engine",
        old: r#"(a.0.zip(b.0).map(|(x, y)| x.min(y)), a.1.zip(b.1).map(|(x, y)| x.max(y)))"#,
        new: r#"{ let _ = b; a }"#,
    },
    Mutant {
        name: "the limits of a difference have the wrong sign",
        file: "engine",
        old: r#"reduce(|a, b| plus(a, minus(b)))"#,
        new: r#"reduce(plus)"#,
    },
    Mutant {
        name: "the limits of a product use the wrong ends",
        file: "engine",
        old: r#"match [f(a, b), f(a, d), f(c, b), f(c, d)]"#,
        new: r#"match [f(a, b), f(c, d)]"#,
    },
    Mutant {
        name: "the limits of a remainder are too small",
        file: "engine",
        old: r#"n.checked_abs().map(|n| n - 1)"#,
        new: r#"n.checked_abs().map(|n| n - 2)"#,
    },
    Mutant {
        name: "an element of a..b has only the first limit",
        file: "engine",
        old: r#"(Some(a), Some(b)) => Some((a.0, b.1)),"#,
        new: r#"(Some(a), Some(_)) => Some(a),"#,
    },
    Mutant {
        name: "MkSeq always has all places",
        file: "engine",
        old: r#"let n = ite_int(&self.compare("LT", &all, &n), &all, &n);"#,
        new: r#"let n = { let _ = n; all };"#,
    },
    Mutant {
        name: "a value without limits is not noted",
        file: "engine",
        old: r#"        if self.has_elements(r) {
            self.note(when);"#,
        new: "        if self.has_elements(r) {",
    },
    Mutant {
        name: "only the first use of f[x] is noted",
        file: "engine",
        old: r#"        if let Some((r, v, cut)) = self.apps.get(&key).cloned() {
            self.cut.extend(cut);
            self.note(v);"#,
        new: r#"        if let Some((r, _, cut)) = self.apps.get(&key).cloned() {
            self.cut.extend(cut);"#,
    },
    Mutant {
        name: "only the first use of a LET is noted",
        file: "engine",
        old: r#"                        let (id, v) = cache.get().unwrap().clone();
                        self.note(v);"#,
        new: r#"                        let (id, _) = cache.get().unwrap().clone();"#,
    },
    Mutant {
        name: "a vague part is ignored if another part is open",
        file: "engine",
        old: r#"or([if conj { b.clone() } else { not(b) }, v.clone()])"#,
        new: r#"and([if conj { b.clone() } else { not(b) }, not(v)])"#,
    },
    Mutant {
        name: "a disjunction is vague like a conjunction",
        file: "engine",
        old: r#"or([if conj { b.clone() } else { not(b) }, v.clone()])"#,
        new: r#"{ let _ = conj; or([b.clone(), v.clone()]) }"#,
    },
    Mutant {
        name: "a range with an end that has no limits is empty",
        file: "engine",
        old: r#"            self.note(some);
"#,
        new: r#""#,
    },
    Mutant {
        name: "an unknown set has no other elements than its example",
        file: "engine",
        old: r#"es.into_iter().map(|e| e.0).chain(self.pool(t)).collect()"#,
        new: r#"es.into_iter().map(|e| e.0).collect()"#,
    },
    Mutant {
        name: "a violation counts even if a range is cut off",
        file: "checker",
        old: r#"let whole: Vec<Bool> = cut.iter().map(not).collect();"#,
        new: r#"let whole: Vec<Bool> = cut.iter().map(|_| Bool::from_bool(true)).collect();"#,
    },
    Mutant {
        name: "f[x] is the same for all types",
        file: "engine",
        old: r#"let key = (f, x, (!plain).then(|| ty.clone()));"#,
        new: r#"let key = (f, x, None);"#,
    },
    Mutant {
        name: "a deadlock is certain even if the states are vague",
        file: "checker",
        old: r#"Ok(Outcome::Deadlock(_)) | Err(_) => self.vague_states.take(),"#,
        new: r#"Ok(Outcome::Deadlock(_)) | Err(_) => None,"#,
    },
    Mutant {
        name: "a condition on a vague next value is certain",
        file: "engine",
        old: "if let Some(v) = self.vague_next.get(n).cloned() {",
        new: "if let Some(v) = None {",
    },
    Mutant {
        name: "a next value from a vague set is certain",
        file: "checker",
        old: "&bind_vague(env, x, c, vague)",
        new: "&bind(env, x, c)",
    },
    Mutant {
        name: "all cases of --cinit share the definitions",
        file: "prep",
        old: r#"K::Op(o, a) if &**o == "constant" => self.prime_names(&a[0], names),"#,
        new: "",
    },
    Mutant {
        name: "vague states are forgotten",
        file: "checker",
        old: r#"self.vague_states.take().or(self.vague_inv.take())"#,
        new: r#"self.vague_inv.take()"#,
    },
    Mutant {
        name: "f[x] has another value for each way to write its type",
        file: "engine",
        old: r#"if !plain && !ty.is_known() {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "only the first use of f[x] with an unknown type is uncertain",
        file: "engine",
        old: r#"self.cut.extend(cut);
            self.note(v);"#,
        new: r#"let _ = cut;
            self.note(v);"#,
    },
    Mutant {
        name: "a range that does not matter hides violations",
        file: "checker",
        old: r#"found = self.ask(&and([bad.clone(), exact]), Some(next));"#,
        new: r#"let _ = exact;"#,
    },
    Mutant {
        name: "the state where a loop starts does not come again",
        file: "temporal",
        old: r#"            inside = or([inside.clone(), l.clone()]);
            inside.clone()"#,
        new: r#"            let before = inside.clone();
            inside = or([inside.clone(), l.clone()]);
            before"#,
    },
    Mutant {
        name: "a loop only counts its last state",
        file: "temporal",
        old: "let again = or(x.iter().map(|x| and([inside.next().unwrap(), x.clone()])).collect::<Vec<_>>());",
        new: "let _ = &mut inside; let again = Bool::from_bool(false);",
    },
    Mutant {
        name: "always is true if it was so far",
        file: "temporal",
        old: "N::Always(_) => vec![Bool::from_bool(false); last + 1],",
        new: "N::Always(n) => until_end(n.before(last, w), Bool::from_bool(true), |a, b| and([a, b])),",
    },
    Mutant {
        name: "a step after the last state violates the property",
        file: "temporal",
        old: "chain(step.then(|| Bool::from_bool(false))).collect(),",
        new: "chain(step.then(|| Bool::from_bool(true))).collect(),",
    },
    Mutant {
        name: "a missing step after the last state counts as decided without a loop",
        file: "temporal",
        old: "chain(step.then(|| b(later))).collect(),",
        new: "chain(step.then(|| b(false))).collect(),",
    },
    Mutant {
        name: "a missing step after the last state leaves each always open",
        file: "temporal",
        old: "chain(step.then(|| b(later))).collect(),",
        new: "chain(step.then(|| b(true))).collect(),",
    },
    Mutant {
        name: "a condition about a step is allowed everywhere",
        file: "temporal",
        old: "if has_prime(&body) {",
        new: "if false {",
    },
    Mutant {
        name: "mustChange is allowed inside of always",
        file: "temporal",
        old: "always(part(x, KEEP_OR)?)",
        new: "always(part(x, if bracket(x, MUST_CHANGE).is_some() { MUST_CHANGE } else { KEEP_OR })?)",
    },
    Mutant {
        name: "orKeep is allowed inside of eventually",
        file: "temporal",
        old: "eventually(part(x, MUST_CHANGE)?)",
        new: "eventually(part(x, if bracket(x, KEEP_OR).is_some() { KEEP_OR } else { MUST_CHANGE })?)",
    },
    Mutant {
        name: "an orKeep or mustChange inside of another one is not known",
        file: "prep",
        old: "without_brackets(&self.go(&a[0], env)?)",
        new: "self.go(&a[0], env)?",
    },
    Mutant {
        name: "orKeep is the same as mustChange",
        file: "prep",
        old: "let e = if &**o == KEEP_OR {",
        new: "let e = if false {",
    },
    Mutant {
        name: "a loop is not used if eventually is inside of eventually",
        file: "temporal",
        old: "self.needs_loop() || self.negation.has(false, &|n, inside| inside && matches!(n, N::Eventually(_)))",
        new: "self.needs_loop()",
    },
    Mutant {
        name: "leads to is about the first state only",
        file: "temporal",
        old: "always(one(go(x, true)?, eventually(go(y, false)?)))",
        new: "one(go(x, true)?, eventually(go(y, false)?))",
    },
    Mutant {
        name: "a temporal quantifier ignores which elements are in the set",
        file: "temporal",
        old: "N::And(vec![N::Fixed(g), body])",
        new: "{ let _ = g; body }",
    },
    Mutant {
        name: "a violation of a temporal property counts even if a range is cut off",
        file: "temporal",
        old: "or([whole, not(&vague)])",
        new: "{ let _ = whole; Bool::from_bool(true) }",
    },
    Mutant {
        name: "a temporal property is never vague",
        file: "temporal",
        old: "maybe: or([holds, vague])",
        new: "maybe: holds",
    },
    Mutant {
        name: "a loop between different states",
        file: "checker",
        old: "same.push(or([not(l), q]));",
        new: "let _ = (l, q);",
    },
    Mutant {
        name: "a temporal quantifier goes over a set that is not specified",
        file: "temporal",
        old: "if vague.as_bool() != Some(false) || e.cut.len() > cuts {",
        new: "let _ = (vague, cuts); if false {",
    },
    Mutant {
        name: "different temporal formulas are equal",
        file: "temporal",
        old: "let differ = (o == \"NE\") != neg;\n            let pair",
        new: "let differ = neg;\n            let pair",
    },
    Mutant {
        name: "an IF with temporal branches needs its condition",
        file: "temporal",
        old: "F::And(vec![go(x, false)?, go(y, false)?]),",
        new: "",
    },
    Mutant {
        name: "only the last temporal property counts",
        file: "checker",
        old: "for p in &mut props {",
        new: "for p in props.iter_mut().rev().take(1) {",
    },
    Mutant {
        name: "a violation of a temporal property counts even if a step needs a range that is cut off",
        file: "checker",
        old: "let whole = and(self.e.cut.iter().map(not));",
        new: "let whole = Bool::from_bool(true);",
    },
    Mutant {
        name: "ENABLED is only refused where its value is needed",
        file: "prep",
        old: "\"ENABLED\" => unsupported",
        new: "\"ENABLED!\" => unsupported",
    },
    Mutant {
        name: "no word about a missing loop",
        file: "checker",
        old: "Query::No => return Ok(self.find_open(&props)?.unwrap_or(Outcome::NoError)),",
        new: "Query::No => (),",
    },
    Mutant {
        name: "no word about a missing loop if all executions end",
        file: "checker",
        old: "return Ok(self.find_open(&props)?.unwrap_or(Outcome::TooShort(step - 1)));",
        new: "return Ok(Outcome::TooShort(step - 1));",
    },
    Mutant {
        name: "an eventually is taken as decided without a loop",
        file: "temporal",
        old: "N::Always(n) => until_end(n.pending(last, true), b(true), |a, b| and([a, b])),",
        new: "N::Always(n) => until_end(n.pending(last, true), b(false), |a, b| and([a, b])),",
    },
    Mutant {
        name: "an execution that ends before the others is forgotten",
        file: "checker",
        old: "if !ends && !r.way_back {",
        new: "if false {",
    },
    Mutant {
        name: "an execution that ends before the others is forgotten if a step has an assert",
        file: "checker",
        old: "if !ends && !r.way_back {",
        new: "if !ends && !r.way_back && !next.iter().any(T::has_assert) {",
    },
    Mutant {
        name: "a step is possible even if there is no next value to choose",
        file: "trans",
        old: "if nonempty(s) && !mentions(",
        new: "if !mentions(",
    },
    Mutant {
        name: "a union has an element even if all its parts are empty",
        file: "trans",
        old: "\"SET_UNION2\" => a.iter().any(nonempty),",
        new: "\"SET_UNION2\" => true,",
    },
    Mutant {
        name: "there is a function even if it has no value to take",
        file: "trans",
        old: "\"FUN_SET\" => nonempty(&a[1]),",
        new: "\"FUN_SET\" => true,",
    },
    Mutant {
        name: "{} has an element",
        file: "trans",
        old: "\"SET_ENUM\" => !a.is_empty(),",
        new: "\"SET_ENUM\" => true,",
    },
    Mutant {
        name: "a..b has an element even if b is less than a",
        file: "trans",
        old: "(Ok(a), Ok(b)) if a <= b)",
        new: "(Ok(a), Ok(b)) if a - 9 <= b)",
    },
    Mutant {
        name: "a step is possible whatever its conditions say",
        file: "trans",
        old: "T::Cond(e) => and(vec![name_next(e), then(&[])]),",
        new: "T::Cond(_) => then(&[]),",
    },
    Mutant {
        name: "only the first transition counts for whether a step is possible",
        file: "trans",
        old: "ts.iter().map(|t| possible_then(&[t])).collect()",
        new: "ts.iter().take(1).map(|t| possible_then(&[t])).collect()",
    },
    Mutant {
        name: "the value from a large set does not matter for whether a step is possible",
        file: "trans",
        old: "if nonempty(s) && !mentions(&body, &HashSet::from([x.clone()])) {",
        new: "if nonempty(s) {",
    },
    Mutant {
        name: "an execution counts as ended although it may go on",
        file: "checker",
        old: "self.ask(&and([open, end]), None)",
        new: "{ let _ = end; self.ask(&open, None) }",
    },
    Mutant {
        name: "only the first property counts without a loop",
        file: "checker",
        old: "for p in props.iter().filter(|p| p.needs_loop()) {",
        new: "for p in props.iter().filter(|p| p.needs_loop()).take(1) {",
    },
    Mutant {
        name: "an always inside of an eventually counts as shown",
        file: "temporal",
        old: "N::Eventually(n) if later && !n.constant() => vec![b(true); last + 1],",
        new: "N::Eventually(n) if later && false => { let _ = n; vec![b(true); last + 1] }",
    },
    Mutant {
        name: "a condition without variables is not known to stay false",
        file: "temporal",
        old: "N::Always(n) if n.constant() => n.before(last, w),",
        new: "N::Always(n) if n.constant() && false => n.before(last, w),",
    },
    Mutant {
        name: "quint does not hear of the temporal properties",
        file: "modules",
        old: "if !opt.temporal.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "only the first module counts",
        file: "main",
        old: "codes.contains(c)",
        new: "codes.first() == Some(c)",
    },
    Mutant {
        name: "stop after a module without an error",
        file: "modules",
        old: "if stop {",
        new: "if stop || true {",
    },
    Mutant {
        name: "leave out a module that has no such invariant",
        file: "modules",
        old: r#"e.contains(&format!("[QNT404] Name '{x}' not found"))"#,
        new: r#"e.contains("[QNT404] Name") && !x.is_empty()"#,
    },
    Mutant {
        name: "check the modules of other files",
        file: "modules",
        old: "&& real(source) == real(file)",
        new: "",
    },
    Mutant {
        name: "a constant hides another mistake",
        file: "modules",
        old: "if used.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "a module of another file with the name of this one",
        file: "modules",
        old: "(None, [only]) => Some(only.clone()),",
        new: "(None, [_]) => Some(stem.into()),",
    },
    Mutant {
        name: "an observation is an invariant",
        file: "checker",
        old: r#"e = op(Ty::Bool, "NOT", vec![e]);"#,
        new: "",
    },
    Mutant {
        name: "a deadlock in the search for an observation",
        file: "checker",
        old: "if !self.opt.deadlock || observe {",
        new: "if !self.opt.deadlock {",
    },
    Mutant {
        name: "an observation without a first state",
        file: "checker",
        old: "return if self.opt.deadlock || observe {",
        new: "return if self.opt.deadlock && !observe {",
    },
    Mutant {
        name: "the name of another observation",
        file: "checker",
        old: "Outcome::Observed(*t, i)",
        new: "Outcome::Observed(*t, i * 0)",
    },
    Mutant {
        name: "an observation has to be in all modules",
        file: "main",
        old: "&[0, 255, 75, 124, NOT_REACHED]",
        new: "&[NOT_REACHED, 255, 75, 124, 0]",
    },
    Mutant {
        name: "a module without the observation is a mistake",
        file: "modules",
        old: "if let Some(x) = no_observation(&e) {",
        new: "if let Some(x) = no_observation(&e).filter(|_| false) {",
    },
    Mutant {
        name: "an observation with a value that is not specified",
        file: "checker",
        old: "check_once(m, opt, false, true, false)",
        new: "check_once(m, opt, false, false, false)",
    },
    Mutant {
        name: "an observation after a step that is not specified",
        file: "checker",
        old: r#"// So the states never depend on such a value.
                cond = and([cond, not(&std::mem::replace(&mut vague, Bool::from_bool(false)))]);"#,
        new: "vague = Bool::from_bool(false);",
    },
    Mutant {
        name: "no guess for a CHOOSE with several candidates, for an observation",
        file: "engine",
        old: "self.guess(or(others));",
        new: "let _ = others;",
    },
    Mutant {
        name: "no guess for a CASE without an arm that fits, for an observation",
        file: "engine",
        old: "self.guess(not(&or(gs)));",
        new: "",
    },
    Mutant {
        name: "no guess for a CASE with arms that overlap, for an observation",
        file: "engine",
        old: "self.guess(and([g.clone(), or(gs[..i].iter().cloned())]));",
        new: "let _ = (i, g);",
    },
    Mutant {
        name: "no guess for an action CASE with arms that overlap, for an observation",
        file: "trans",
        old: "and(vec![p[0].clone(), one_arm(a), p[1].clone()])",
        new: "and(p.to_vec())",
    },
    Mutant {
        name: "the main module has only some of the observations",
        file: "modules",
        old: "if found || opt.observe.is_empty() {",
        new: "if true {",
    },
    Mutant {
        name: "an observation is not looked for where another one is missing",
        file: "modules",
        old: "if !no.is_empty() && !yes.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "an observation that no module has is not reached",
        file: "main",
        old: "if worst == NOT_REACHED && !nowhere.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "an inductive invariant need not hold at the start",
        file: "checker",
        old: r#"Outcome::Violation(t, _) => return Ok(Outcome::Violation(t, "the inductive invariant does not hold at the start".into())),"#,
        new: "Outcome::Violation(..) => (),",
    },
    Mutant {
        name: "an inductive invariant without a first state",
        file: "checker",
        old: "length: 0, deadlock: true,",
        new: "length: 0,",
    },
    Mutant {
        name: "only the first step has to keep the inductive invariant",
        file: "checker",
        old: "Options { init: name.to_string(), ..base }",
        new: "base",
    },
    Mutant {
        name: "no step has to keep the inductive invariant",
        file: "checker",
        old: "length: 1, ..start.clone()",
        new: "length: 0, ..start.clone()",
    },
    Mutant {
        name: "an inductive invariant with primes",
        file: "checker",
        old: r#"if has_prime(&body) {
        return input"#,
        new: r#"if false {
        return input"#,
    },
    Mutant {
        name: "the inductive invariant need not imply the others",
        file: "checker",
        old: "if !opt.inv.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "action invariants do not follow from the inductive one",
        file: "checker",
        old: "length: action as usize",
        new: "length: { let _ = action; 0 }",
    },
    Mutant {
        name: "two choices from a set that TLA+ does not specify",
        file: "engine",
        old: "is_lazy(&e) && is_specified(&e)",
        new: "is_lazy(&e) && (is_specified(&e) || true)",
    },
    Mutant {
        name: "the inductive invariant instead of the others",
        file: "modules",
        old: "let (mut m, other) = (ir::read_module(json)?,",
        new: "let (mut m, other) = (ir::read_module(other)?,",
    },
    Mutant {
        name: "Quint: a place that is not there",
        file: "engine",
        old: "self.note(or([not(&inside), vague]));",
        new: "self.note(vague); let _ = inside;",
    },
    Mutant {
        name: "Quint: the tail of an empty list",
        file: "engine",
        old: "if o == TAIL { self.note(empty) } else { self.guess(empty) }",
        new: "self.guess(empty);",
    },
    Mutant {
        name: "Quint: a reversed slice",
        file: "engine",
        old: "self.note(or([reversed, outside]));",
        new: "self.note(outside); let _ = reversed;",
    },
    Mutant {
        name: "Quint: a slice outside of the list",
        file: "engine",
        old: "self.note(or([reversed, outside]));",
        new: "self.note(reversed); let _ = outside;",
    },
    Mutant {
        name: "Quint: a reversed range",
        file: "engine",
        old: "self.note(not(&fine));",
        new: "let _ = fine;",
    },
    Mutant {
        name: "Quint: an assert inside of a value",
        file: "engine",
        old: "if !self.trust {\n                    self.note(not(&b));",
        new: "if false {\n                    self.note(not(&b));",
    },
    Mutant {
        name: "Quint: an assert that an invariant does not depend on",
        file: "engine",
        old: "        self.note(f);\n",
        new: "        let _ = f;\n",
    },
    Mutant {
        name: "Quint: an assert that a temporal property does not depend on",
        file: "temporal",
        old: "e.judge(body, env, neg)",
        new: "e.holds(body, env, neg, true)",
    },
    Mutant {
        name: "Quint: an assert is only a condition",
        file: "checker",
        old: ".failed.push(and([f, whole]));",
        new: ".failed.push(Bool::from_bool(false)); let _ = (f, whole);",
    },
    Mutant {
        name: "Quint: an assert after a part that decides the result",
        file: "engine",
        old: "all.push(and([before.clone(), f]));",
        new: "all.push(f);",
    },
    Mutant {
        name: "Quint: an assert after a condition that is false",
        file: "checker",
        old: "m.only_if(before, &r);",
        new: "let _ = (m, before);",
    },
    Mutant {
        name: "Quint: an assert for an element that is not in the set",
        file: "checker",
        old: "m.only_if(before, &[g.clone()]);",
        new: "let _ = (m, before);",
    },
    Mutant {
        name: "Quint: an assert for no element",
        file: "engine",
        old: "all.push(and([g, f]));",
        new: "all.push(f); let _ = g;",
    },
    Mutant {
        name: "Quint: an assert that fails during the search for an observation",
        file: "checker",
        old: r#"self.vague_states.get_or_insert(format!("step {step}, where {ASSERT_FAILS}"));"#,
        new: "",
    },
    Mutant {
        name: "Quint: two variables with one name only in the main module",
        file: "linked",
        old: "vec![main]);",
        new: "vec![main]); self.declarations(main).iter().for_each(|d| drop(d[\"protoName\"].as_str().map(|m| seen.insert(m))));",
    },
    Mutant {
        name: "Quint: a constant in the context of its module",
        file: "linked",
        old: "(&v[1], *parent)",
        new: "(&v[1], c)",
    },
    Mutant {
        name: "Quint: an ASSUME that is not supported",
        file: "modules",
        old: "if unknown.is_some() =>",
        new: "if false && unknown.is_some() =>",
    },
    Mutant {
        name: "Quint: a constant without a value somewhere else",
        file: "linked",
        old: "Err(Stop::Open(own)) if own == c => (),",
        new: "Err(Stop::Open(_)) => (),",
    },
    Mutant {
        name: "Quint: / and % only as in Apalache",
        file: "checker",
        old: "others.contains(&x.0)",
        new: "others.contains(&x.0) && false",
    },
    Mutant {
        name: "Quint: / and % without rounding to 0",
        file: "engine",
        old: "self.other_rounding.insert(Rounding::ToZero);",
        new: "",
    },
    Mutant {
        name: "Quint: / and % without rounding down",
        file: "engine",
        old: "if possible(&b_neg) && (!quotient",
        new: "if false && (!quotient",
    },
    Mutant {
        name: "Quint, folded: a division that Apalache computes first rounds like others",
        file: "engine",
        old: "                self.note(differ.clone());\n",
        new: "",
    },
    Mutant {
        name: "Quint, folded: a violation by a rest that only Apalache has",
        file: "engine",
        old: "if possible(&both) {",
        new: "if false {",
    },
    Mutant {
        name: "Quint, folded: a quotient of the same keeps its variable",
        file: "engine",
        old: "(QUOTIENT, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i != 0),",
        new: "(QUOTIENT, [x, _]) => steady(x),",
    },
    Mutant {
        name: "Quint, folded: a product with 0 keeps its variable",
        file: "engine",
        old: "(Some(i), _) => i != 0 && steady(y)",
        new: "(Some(_), _) => steady(y)",
    },
    Mutant {
        name: "Quint, folded: a product with 0 on the right keeps its variable",
        file: "engine",
        old: "(_, Some(i)) => i != 0 && steady(x)",
        new: "(_, Some(_)) => steady(x)",
    },
    Mutant {
        name: "Quint, folded: a difference of the same keeps its variable",
        file: "engine",
        old: "if i != j) || are_apart(f, g, env, consts)",
        new: "if i == j) || are_apart(f, g, env, consts)",
    },
    Mutant {
        name: "Quint, folded: a sum of numbers has a variable",
        file: "engine",
        old: "[x, y]) => steady(x) || steady(y)",
        new: "[_, _]) => true",
    },
    Mutant {
        name: "Quint, folded: a constant is a variable",
        file: "engine",
        old: "(!consts.contains_key(n)).then(|| n.clone())",
        new: "Some(n.clone())",
    },
    Mutant {
        name: "Quint, folded: the element of a quantifier is a variable",
        file: "engine",
        old: "Some(Slot::Cell(..)) => None,\n            None",
        new: "Some(Slot::Cell(..)) => Some(n.clone()),\n            None",
    },
    Mutant {
        name: "Quint, folded: one branch of IF is enough for a variable",
        file: "engine",
        old: "[_, x, y]) => steady(x) && steady(y)",
        new: "[_, x, y]) => steady(x) || steady(y)",
    },
    Mutant {
        name: "Quint: % with a negative divisor in TLC",
        file: "engine",
        old: "self.note(b_neg.clone());",
        new: "",
    },
    Mutant {
        name: "Quint: an observation for one way to round",
        file: "checker",
        old: "(Ok(Outcome::Observed(_, i)), Outcome::Observed(_, j)) if i == *j => (),",
        new: "(Ok(_), Outcome::Observed(..)) => (),",
    },
    Mutant {
        name: "Quint: a deadlock for one way to round",
        file: "checker",
        old: "(Ok(r @ (Outcome::Deadlock(_) | Outcome::Unknown(_))), _) => {",
        new: "(Ok(Outcome::Deadlock(_)), _) => (), (Ok(r @ (Outcome::Deadlock(_) | Outcome::Unknown(_))), _) => {",
    },
    Mutant {
        name: "Quint: an ASSUME for one way to round",
        file: "checker",
        old: "(Err(Error::Input(e)), _) => return input(format!(\"{e}\\nThis",
        new: "(Err(Error::Input(_)), _) => (), (Err(Error::Input(e)), _) => return input(format!(\"{e}\\nThis",
    },
    Mutant {
        name: "Quint: nondet for a parameter that is a condition",
        file: "quint",
        old: "self.has(x, names) && self.is_step(o, i, names)",
        new: "true",
    },
    Mutant {
        name: "Quint: orKeep of any value",
        file: "prep",
        old: "} else if self.module.quint {",
        new: "} else if false {",
    },
    Mutant {
        name: "Quint: orKeep of a set of variables",
        file: "prep",
        old: "&**o == \"SET_ENUM\" && a.len() == 1",
        new: "&**o == \"SET_ENUM\" && !a.is_empty()",
    },
    Mutant {
        name: "Quint: nondet in a definition that is a value",
        file: "quint",
        old: "_ => self.value(&d[\"expr\"], &self.top),",
        new: "_ => Ok(()),",
    },
    Mutant {
        name: "Quint: nondet in a local value",
        file: "quint",
        old: "else { self.value(&d[\"expr\"], names)? };\n                self.check",
        new: ";\n                self.check",
    },
    Mutant {
        name: "Quint: an action with a nondet as a value",
        file: "quint",
        old: "Some(\"name\") => names.steps.contains(j[\"name\"].as_str().unwrap_or(\"\")),",
        new: "",
    },
    Mutant {
        name: "Quint: an action with parameters and a nondet as a value",
        file: "quint",
        old: "names.steps.contains(j[\"opcode\"].as_str().unwrap_or(\"\")) || ",
        new: "",
    },
    Mutant {
        name: "Quint: nondet in a condition of an action",
        file: "quint",
        old: "(\"app\", \"ite\" | \"matchVariant\") => {\n                self.value(&args(j)[0], names)?;",
        new: "(\"app\", \"ite\" | \"matchVariant\") => {",
    },
    Mutant {
        name: "Quint: nondet inside of another operator in an action",
        file: "quint",
        old: "else { self.value(x, names)? };\n                }",
        new: "\n                }",
    },
    Mutant {
        name: "Quint: nondet in a temporal property",
        file: "quint",
        old: "Some(\"temporal\") => self.property(&d[\"expr\"], &Names::default()),",
        new: "Some(\"temporal\") => Ok(()),",
    },
    Mutant {
        name: "Quint: nondet for a parameter of a local action that is a condition",
        file: "quint",
        old: "self.check(&d[\"expr\"][\"expr\"], &names).is_ok()",
        new: "self.defs.get(action).is_none() || self.check(&d[\"expr\"][\"expr\"], &names).is_ok()",
    },
    Mutant {
        name: "Quint: another observation for each way to round",
        file: "checker",
        old: "if i == *j => (),",
        new: "if i == *j || true => (),",
    },
    Mutant {
        name: "Quint: a local action of another definition",
        file: "quint",
        old: "Some(None) => return false,",
        new: "Some(None) => return true,",
    },
    Mutant {
        name: "Quint: any in the order of its parts",
        file: "engine",
        old: "return Ok(or([first, b]));\n            }\n            K::Op(o, a) => (&**o, &a[..]),",
        new: "return Ok(or([first, b]));\n            }\n            K::Op(o, a) => (if &**o == ANY { \"OR\" } else { &**o }, &a[..]),",
    },
    Mutant {
        name: "Quint: an assert in a value before a condition that is false",
        file: "checker",
        old: "self.note(&or(m.vague), true,",
        new: "self.note(&Bool::from_bool(false), true,",
    },
    Mutant {
        name: "Quint: an assert in an inductive invariant at the start",
        file: "checker",
        old: "self.e.trust = step == 0 && self.opt.inductive.as_ref() == Some(&self.opt.init);",
        new: "self.e.trust = false;",
    },
    Mutant {
        name: "Quint: a variable that the instance has through another module",
        file: "linked",
        old: "todo.extend(self.declarations(m).iter()",
        new: "todo.extend(self.declarations(m).iter().filter(|_| m == module)",
    },
    Mutant {
        name: "Quint: an assert that only fails for elements that are missing",
        file: "checker",
        old: ".failed.push(and([f, whole]));",
        new: ".failed.push(f); let _ = whole;",
    },
    Mutant {
        name: "Quint: a constant with an assert in an inductive invariant",
        file: "checker",
        old: "self.e.forget_constants();",
        new: "",
    },
    Mutant {
        name: "Quint: an assert in a next value",
        file: "checker",
        old: r#"self.mistake(|e| e.fails(x, env))?;
                let (c, vague) = self.part(|e| e.eval(x"#,
        new: r#"let (c, vague) = self.part(|e| e.eval(x"#,
    },
    Mutant {
        name: "Quint: an assert in the set of a next value",
        file: "checker",
        old: r#"self.mistake(|e| e.fails(s, env))?;
                let (c, vague) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                self.e.next"#,
        new: r#"let (c, vague) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                self.e.next"#,
    },
    Mutant {
        name: "Quint: an assert in the set of a nondet",
        file: "checker",
        old: r#"self.mistake(|e| e.fails(s, env))?;
                let (c, vague) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                if"#,
        new: r#"let (c, vague) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                if"#,
    },
    Mutant {
        name: "Quint: an assert in a part of a value",
        file: "engine",
        old: r#"_ => Ok(or(a.iter().map(|x| self.fails(x, env)).collect::<Res<Vec<_>>>()?)),
        }
    }

    /// `fails`"#,
        new: r#"_ => Ok(t(false)),
        }
    }

    /// `fails`"#,
    },
    Mutant {
        name: "Quint: an assert in a definition of an action",
        file: "engine",
        old: "let _ = known.set(self.fails(d, env)?);",
        new: "let _ = (d, env); let _ = known.set(t(false));",
    },
    Mutant {
        name: "Quint: an assert in a constant",
        file: "engine",
        old: r#"("constant", [x]) => self.fails(x, &None),"#,
        new: r#"("constant", [_]) => Ok(t(false)),"#,
    },
    Mutant {
        name: "Quint: an assert in the body of a set",
        file: "engine",
        old: r#"("SET_MAP" | "FUN_CTOR", [p, sets @ ..]) => self"#,
        new: r#"("SET_MAP" | "FUN_CTOR", [p, sets @ ..]) if false => self"#,
    },
    Mutant {
        name: "Quint: an assert in a part of if",
        file: "engine",
        old: r#"Ok(or([f, and([g.clone(), x]), and([not(&g), y])]))"#,
        new: r#"{ let _ = (g, x, y); Ok(f) }"#,
    },
    Mutant {
        name: "Quint: an assert in both parts of if",
        file: "engine",
        old: r#"Ok(or([f, and([g.clone(), x]), and([not(&g), y])]))"#,
        new: r#"{ let _ = g; Ok(or([f, x, y])) }"#,
    },
    Mutant {
        name: "Quint: an assert for another case of match",
        file: "engine",
        old: r#"all.push(and([before.clone(), g.clone(), f]));"#,
        new: r#"all.push(and([before.clone(), f]));"#,
    },
    Mutant {
        name: "Quint: an assert in an argument",
        file: "prep",
        old: "let first = self.may_assert(&a);",
        new: "let first = false && self.may_assert(&a);",
    },
    Mutant {
        name: "Quint: an assert in the value of a match",
        file: "prep",
        old: "let first = d.name.starts_with(MATCHED) && self.may_assert(&v);",
        new: "let first = false;",
    },
    Mutant {
        name: "Quint: an assert in the value of a match of actions",
        file: "checker",
        old: "self.mistake(|e| e.fails_first(ds, &env))?;",
        new: "",
    },
    Mutant {
        name: "Quint: an observation after an assert that fails",
        file: "checker",
        old: "cond = and([cond, not(&failed)]);",
        new: "",
    },
    Mutant {
        name: "Quint: an assert inside of a fold",
        file: "engine",
        old: r#"if self.may_assert(body) {
                    return unsupported("an assert ins"#,
        new: r#"if false {
                    return unsupported("an assert ins"#,
    },
    Mutant {
        name: "Quint: a variable that a module passes on with export",
        file: "linked",
        old: r#"self.variables(str_of(d, "protoName"), "export")"#,
        new: r#"self.variables(str_of(d, "protoName"), "none")"#,
    },
    Mutant {
        name: "Quint: a variable that is imported by its name",
        file: "linked",
        old: r#"all.into_iter().filter(|x| x.0 == one).collect(),"#,
        new: r#"{ let _ = one; Variables::new() }"#,
    },
    Mutant {
        name: "an operator keeps its type variables",
        file: "prep",
        old: "d.instance(ty).unwrap_or_else(|| d.clone())",
        new: "{ let _ = ty; d.clone() }",
    },
    Mutant {
        name: "a constant is the same for all types",
        file: "prep",
        old: "self.constant.insert((d.name.clone(), d.ty.clone()), e.clone())",
        new: "self.constant.insert((d.name.clone(), d.ty.clone()), e.clone()); self.constant.insert((d.name.clone(), Ty::Oper(vec![], Rc::new(Ty::Str))), e.clone())",
    },
    Mutant {
        name: "only the first parameter gives the type",
        file: "ir",
        old: "a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.matches(b, at)) && r.matches(s, at)",
        new: "a.len() == b.len() && a.iter().zip(b).take(1).all(|(a, b)| a.matches(b, at)) && (s.is_known() || r.matches(s, at))",
    },
    Mutant {
        name: "Gen can be inside of any expression",
        file: "prep",
        old: r#"self.named_gen(&e)?;"#,
        new: r#""#,
    },
    Mutant {
        name: "an argument with Gen has one value",
        file: "prep",
        old: r#"if has_gen(&a) {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "a Boolean LET with Gen has one value",
        file: "prep",
        old: r#"v.ty == Ty::Bool && has_gen(&v)"#,
        new: r#"false"#,
    },
    Mutant {
        name: "Gen can be in the condition of IF",
        file: "prep",
        old: r#"[c, x, y]) if !has_gen(c)"#,
        new: r#"[_, x, y])"#,
    },
    Mutant {
        name: "Gen can be inside of a LET definition",
        file: "prep",
        old: r#"!has_gen(&d.body) || is_gen(&d.body)"#,
        new: r#"true"#,
    },
    Mutant {
        name: "a key of Gen has two values",
        file: "engine",
        old: r#"ps.push((k, v, and(c)));"#,
        new: r#"ps.push((k, v, c[0].clone()));"#,
    },
    Mutant {
        name: "Gen gives no empty sequence",
        file: "engine",
        old: r#"self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));"#,
        new: r#"self.side.push(and([len.ge(Int::from_i64(1)), len.le(&all)]));"#,
    },
    Mutant {
        name: "Gen gives only full sets",
        file: "engine",
        old: r#"(0..n).map(|_| Ok((self.generate(t, n)?, Bool::fresh_const("gen")))).collect::<Res<Vec<_>>>()?"#,
        new: r#"(0..n).map(|_| Ok((self.generate(t, n)?, crate::engine::t(true)))).collect::<Res<Vec<_>>>()?"#,
    },
    Mutant {
        name: "a sequence of Gen has any length",
        file: "engine",
        old: r#"self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));"#,
        new: r#"self.side.push(len.ge(Int::from_i64(0)));"#,
    },
    Mutant {
        name: "a variant of Gen has any tag",
        file: "engine",
        old: r#"self.side.push(or(is));"#,
        new: r#"let _ = is;"#,
    },
    Mutant {
        name: "a history without the last state",
        file: "checker",
        old: r#"let states: Vec<&State> = self.path.iter().chain([next]).collect();"#,
        new: r#"let states: Vec<&State> = self.path.iter().chain((step == 0).then_some(next)).collect();"#,
    },
    Mutant {
        name: "a history from the end to the start",
        file: "checker",
        old: r#"let states: Vec<&State> = self.path.iter().chain([next]).collect();"#,
        new: r#"let states: Vec<&State> = [next].into_iter().chain(self.path.iter().rev()).collect();"#,
    },
    Mutant {
        name: "a trace invariant is only checked at the start",
        file: "checker",
        old: r#"inv.trace.is_none() && inv.vars"#,
        new: r#"inv.vars"#,
    },
    Mutant {
        name: "a trace invariant can have records of other types",
        file: "checker",
        old: r#"types.get(*v).is_none_or(|u| u == t)"#,
        new: r#"{ let _ = (types, t); true }"#,
    },
    Mutant {
        name: "a trace invariant reads the variables of the last state",
        file: "prep",
        old: r#"has_prime(&body) || self.mentions_state(&body)"#,
        new: r#"has_prime(&body)"#,
    },
    Mutant {
        name: "a configuration file with a v of [][Next]_v that is too small",
        file: "config",
        old: r#"!same.contains(*x)"#,
        new: r#"false && !same.contains(*x)"#,
    },
    Mutant {
        name: "the fairness in a configuration file is ignored",
        file: "config",
        old: r#"fair = true;"#,
        new: r#"fair = false;"#,
    },
    Mutant {
        name: "a definition of the configuration file is ignored",
        file: "config",
        old: r#"m.defs[i] = Rc::new(Def { body: e, recursive: false, ..(*m.defs[i]).clone() });"#,
        new: r#"let _ = (e, i);"#,
    },
    Mutant {
        name: "the constants of the configuration file are ignored",
        file: "config",
        old: r#"values.extend(definitions);"#,
        new: r#"values = definitions;"#,
    },
    Mutant {
        name: "a configuration file replaces CInit",
        file: "config",
        old: r#"values.insert(0, d.body.clone());"#,
        new: r#""#,
    },
    Mutant {
        name: "the deadlock of the configuration file is turned around",
        file: "config",
        old: r#"r.deadlock.replace(w == "TRUE")"#,
        new: r#"r.deadlock.replace(w != "TRUE")"#,
    },
    Mutant {
        name: "the invariants of the configuration file are ignored",
        file: "main",
        old: r#"opt.inv = c.inv;"#,
        new: r#"let _ = c.inv;"#,
    },
    Mutant {
        name: "the properties of the configuration file are ignored",
        file: "main",
        old: r#"opt.temporal = c.temporal;"#,
        new: r#"let _ = c.temporal;"#,
    },
    Mutant {
        name: "only the first invariant of the configuration file",
        file: "config",
        old: r#""INVARIANT" | "INVARIANTS" => r.inv.extend(p.names(&key)?),"#,
        new: r#""INVARIANT" | "INVARIANTS" => r.inv.extend(p.names(&key)?.into_iter().take(1)),"#,
    },
    Mutant {
        name: "several violations, then no error",
        file: "checker",
        old: r#"if !r.found.is_empty() {"#,
        new: r#"if !r.found.is_empty() && !matches!(result, Ok(Outcome::NoError | Outcome::TooShort(_))) {"#,
    },
    Mutant {
        name: "the same violation is found again",
        file: "checker",
        old: r#"Ok(and(seen.into_iter().map(|x| not(&and(x)))))"#,
        new: r#"let _ = seen; Ok(and([]))"#,
    },
    Mutant {
        name: "two violations differ only if all states differ",
        file: "checker",
        old: r#"Ok(and(seen.into_iter().map(|x| not(&and(x)))))"#,
        new: r#"Ok(and(seen.into_iter().map(|x| not(&or(x)))))"#,
    },
    Mutant {
        name: "several violations: a smaller set is the same",
        file: "engine",
        old: r#"and(known.into_iter().chain(there))"#,
        new: r#"{ let _ = there; and(known) }"#,
    },
    Mutant {
        name: "several violations: a larger set is the same",
        file: "engine",
        old: r#"and(known.into_iter().chain(there))"#,
        new: r#"{ let _ = known; and(there) }"#,
    },
    Mutant {
        name: "several violations: functions with the same domain are the same",
        file: "engine",
        old: r#"Ok(and([self.is(k, &v.0)?, self.is(x, &v.1)?]))"#,
        new: r#"{ self.is(x, &v.1)?; self.is(k, &v.0) }"#,
    },
    Mutant {
        name: "several violations: the start of a sequence is the same",
        file: "engine",
        old: r#"and([n.eq(Int::from_u64(vs.len() as u64))].into_iter().chain(all(xs, vs)?))"#,
        new: r#"{ let _ = n; and(all(xs, vs)?) }"#,
    },
    Mutant {
        name: "several violations: the tag of a variant does not matter",
        file: "engine",
        old: r#"Some(x) => and([i.eq(text(tag)?), self.is(x.1, v)?]),"#,
        new: r#"Some(x) => self.is(x.1, v)?,"#,
    },
    Mutant {
        name: "one violation too many",
        file: "checker",
        old: r#"self.found.len() + 1 < self.opt.max_error"#,
        new: r#"self.found.len() < self.opt.max_error"#,
    },
    Mutant {
        name: "several violations: the view can have any value",
        file: "checker",
        old: r#"or(cut.into_iter().chain([vague]))"#,
        new: r#"{ let _ = (cut, vague); Bool::from_bool(false) }"#,
    },
    Mutant {
        name: "simulate always takes the first transition",
        file: "checker",
        old: r#"r.shuffle(&mut ts);"#,
        new: r#"let _ = r;"#,
    },
    Mutant {
        name: "each run of a simulation is the same",
        file: "checker",
        old: r#"Random(seeds.next())"#,
        new: r#"Random({ let _ = seeds.next(); s.seed })"#,
    },
    Mutant {
        name: "simulate looks at all transitions",
        file: "checker",
        old: r#"            if one {
                break;
            }
"#,
        new: r#""#,
    },
    Mutant {
        name: "a simulation that cannot be checked says no error",
        file: "checker",
        old: r#"(Err(Error::Unsupported(e)), _) => worst = unsupported(e),"#,
        new: r#"(Err(Error::Unsupported(_)), _) => (),"#,
    },
    Mutant {
        name: "simulate misses a deadlock after a transition that was left out",
        file: "checker",
        old: r#"if on.is_empty() && self.skipped {"#,
        new: r#"if on.is_empty() && self.left_out {"#,
    },
    Mutant {
        name: "a simulation in which Z3 gives up at once says no error",
        file: "checker",
        old: r#"nothing == s.runs && skipped > 0"#,
        new: r#"nothing == s.runs && skipped > s.runs"#,
    },
    Mutant {
        name: "a difference with an infinite set is a choice from all of it",
        file: "engine",
        old: r#"Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))"#,
        new: r#"Ok(Some((x, if o == "SET_MINUS" { g } else { and([g, m]) })))"#,
    },
    Mutant {
        name: "an intersection with an infinite set is a choice from the other one",
        file: "engine",
        old: r#"Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))"#,
        new: r#"Ok(Some((x, if o == "SET_MINUS" { and([g, not(&m)]) } else { g })))"#,
    },
    Mutant {
        name: "x \\in A \\ B only looks at A",
        file: "engine",
        old: r#"return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));"#,
        new: r#"return Ok(if o == "SET_MINUS" { m } else { and([m, n]) });"#,
    },
    Mutant {
        name: "x \\in A \\intersect B only looks at B",
        file: "engine",
        old: r#"return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));"#,
        new: r#"return Ok(if o == "SET_MINUS" { and([m, not(&n)]) } else { n });"#,
    },
    Mutant {
        name: "x \\in A \\ B forgets that B has no certain value",
        file: "engine",
        old: "let n = self.under(&m, |e| e.member_of(x, b, env))?;",
        new: "let n = self.watch(|e| e.member_of(x, b, env))?.0;",
    },
    Mutant {
        name: "a view takes values from before, without what is not specified about them",
        file: "engine",
        old: "let known = (std::mem::take(&mut self.constants), std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));",
        new: "let known = (self.constants.clone(), self.apps.clone(), self.as_fun.clone());",
    },
    Mutant {
        name: "the invariants of a file of options are dropped",
        file: "settings",
        old: r#"all.extend(names(k, v)?.iter().map(|n| format!("--{k}={n}")));"#,
        new: r#"_ = names(k, v)?;"#,
    },
    Mutant {
        name: "a file of options replaces the command line",
        file: "main",
        old: r#"all.retain(|a| !args.iter().any(|b| key(a) == key(b)) && !(observe && ["--inv", "--temporal"].contains(&key(a))));"#,
        new: r#"let args: Vec<String> = args.into_iter().filter(|b| !all.iter().any(|a| key(a) == key(b))).collect();"#,
    },
    Mutant {
        name: "a filter for transitions is ignored",
        file: "settings",
        old: r#""search.transitionFilter" | "search.invariantFilter" => {"#,
        new: r#""search.transitionFilter" | "search.invariantFilter" if v.is_empty() => {"#,
    },
    Mutant {
        name: "a key that is there twice in a file of options",
        file: "settings",
        old: r#"if all.iter().any(|x| x.0 == k) {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "the file of options in this directory is not read",
        file: "main",
        old: r#"file.or_else(settings::default_file)"#,
        new: r#"file"#,
    },
    Mutant {
        name: "the elements of a set without those of an infinite one",
        file: "engine",
        old: "None => self.under(&g, |e| e.member_of(c, y, env))?,",
        new: r#"None => t(o != "SET_MINUS"),"#,
    },
    Mutant {
        name: "a configuration file of TLC replaces --no-deadlock=false",
        file: "main",
        old: "if !before.deadlock {",
        new: "if !before.deadlock || c.deadlock == Some(false) {",
    },
    Mutant {
        name: "an empty list in a file of options says nothing",
        file: "settings",
        old: "if json(v)? == J::Array(vec![]) {",
        new: "if false {",
    },
    Mutant {
        name: "the second file of options is dropped",
        file: "main",
        old: r#"key(a) == "--config-file").count() > 1"#,
        new: r#"key(a) == "--config-file").count() > 2"#,
    },
];

const FAST: [&str; 5] = ["--release", "--config", "profile.release.debug=0", "--config", "profile.release.opt-level=1"];

fn copy(from: &Path, to: &Path) {
    if from.is_dir() {
        std::fs::create_dir_all(to).unwrap();
        for f in std::fs::read_dir(from).unwrap() {
            let f = f.unwrap();
            copy(&f.path(), &to.join(f.file_name()));
        }
    } else {
        std::fs::copy(from, to).unwrap_or_else(|e| panic!("{}: {e}", from.display()));
    }
}

fn succeeds(c: &mut Command) -> bool {
    c.output().unwrap_or_else(|e| panic!("{c:?}: {e}")).status.success()
}

struct Checks {
    fuzz: PathBuf,
    /// Options of cargo
    options: Vec<String>,
    random: bool,
    quint: Option<String>,
    /// For the output of Quint, which is the same for each mutant
    files: PathBuf,
}

/// What the tests and the random specs say about the code in `dir`.
fn checks_say(dir: &Path, c: &Checks) -> &'static str {
    let cargo = |what: &str| {
        succeeds(Command::new("cargo").arg(what).args(FAST).args(&c.options).current_dir(dir).env_remove("CARGO_TARGET_DIR"))
    };
    let fuzz = |count: u32, more: &[String]| {
        succeeds(Command::new(&c.fuzz).args(["--seed=50000", "--jobs=2", &format!("--count={count}")]).args(more).current_dir(dir))
    };
    let in_quint = || {
        let Some(quint) = &c.quint else { return true };
        let files = format!("--files={}", c.files.display());
        // The output of Quint for the first ones is there already after the first mutant.
        fuzz(100, &[format!("--quint={quint}"), files.clone()]) && fuzz(120, &[format!("--modules={quint}"), files])
    };
    if !cargo("build") {
        "OUTDATED, does not compile"
    } else if !c.random && !cargo("test") {
        "noticed by the tests"
    } else if !fuzz(1500, &[]) {
        "noticed by random specs"
    } else if !in_quint() {
        "noticed by random Quint"
    } else {
        "MISSED"
    }
}

/// Tries a mutant in `dir`, which has a copy of the code.
fn try_one(m: &Mutant, dir: &Path, c: &Checks) -> &'static str {
    let file = dir.join(format!("src/{}.rs", m.file));
    let code = std::fs::read_to_string(&file).unwrap();
    if !code.contains(m.old) {
        return "OUTDATED, no such code";
    }
    std::fs::write(&file, code.replacen(m.old, m.new, 1)).unwrap();
    let r = checks_say(dir, c);
    std::fs::write(&file, code).unwrap();
    r
}

/// `--part=2/8`: every 8th mutant from the second one. All parts together have each mutant once.
fn part(args: &[String]) -> (usize, usize) {
    let numbers = |a: &String| {
        let (i, n) = a["--part=".len()..].split_once('/')?;
        Some((i.parse().ok()?, n.parse().ok()?)).filter(|(i, n)| (1..=*n).contains(i))
    };
    match args {
        [] => (1, 1),
        [a] if let Some(x) = numbers(a) => x,
        _ => {
            eprintln!("--part needs the number of the part and how many there are, such as --part=2/8");
            exit(2)
        }
    }
}

fn main() {
    let (only, options): (Vec<String>, Vec<String>) = std::env::args().skip(1).partition(|a| a.starts_with("--only="));
    let (parts, mut options): (Vec<String>, Vec<String>) = options.into_iter().partition(|a| a.starts_with("--part="));
    let (part, of) = part(&parts);
    let random = options.iter().any(|a| a == "--random");
    let quint = options.iter().find_map(|a| a.strip_prefix("--quint=")).map(String::from);
    options.retain(|a| a != "--random" && !a.starts_with("--quint="));
    let chosen: Vec<&Mutant> =
        MUTANTS.iter().filter(|m| only.iter().all(|o| m.name.contains(&o["--only=".len()..]))).skip(part - 1).step_by(of).collect();
    if chosen.is_empty() {
        eprintln!("no mutant has this word in its name");
        exit(2);
    }
    // The random specs come from the program next to this one, which has no mistakes in it.
    let fuzz = std::env::current_exe().unwrap().with_file_name("fuzz");
    assert!(fuzz.is_file(), "build all of the package first: cargo build --release -p checks");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let checks = Checks { fuzz, options, random, quint, files: root.join("target/quint-random") };
    let tmp = std::env::temp_dir().join(format!("rapalache-mutants-{}", std::process::id()));
    let jobs = (std::thread::available_parallelism().map_or(2, |n| n.get()) / 2).clamp(1, chosen.len());
    let (next, missed) = (AtomicUsize::new(0), AtomicUsize::new(0));
    std::thread::scope(|s| {
        for job in 0..jobs {
            let dir = tmp.join(job.to_string());
            let (root, chosen, checks, next, missed) = (&root, &chosen, &checks, &next, &missed);
            s.spawn(move || {
                std::fs::create_dir_all(&dir).unwrap();
                for x in ["Cargo.toml", "Cargo.lock", "src", "tests", "checks"] {
                    copy(&root.join(x), &dir.join(x));
                }
                // Otherwise a check that fails for another reason would look like a mistake that it notices.
                let clean = checks_say(&dir, checks);
                assert!(clean == "MISSED", "the code without a mistake: {clean}");
                while let Some(m) = chosen.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let r = try_one(m, &dir, checks);
                    println!("{r:28}{}", m.name);
                    if !r.starts_with("noticed") {
                        missed.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(tmp);
    let missed = missed.into_inner();
    println!("{} mutants, {missed} not noticed", chosen.len());
    exit((missed > 0) as i32);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Trying all mutants takes long, so this says at once which ones a change of the code left behind.
    #[test]
    fn mutants_fit_the_code() {
        let code = |file: &str| std::fs::read_to_string(format!("{}/../src/{file}.rs", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let outdated: Vec<&str> = MUTANTS.iter().filter(|m| !code(m.file).contains(m.old)).map(|m| m.name).collect();
        assert!(outdated.is_empty(), "no such code: {outdated:?}");
    }
}

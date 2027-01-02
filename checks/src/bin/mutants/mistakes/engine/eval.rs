//! Mistakes in `src/engine/eval.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "CASE ignores the order of its arms",
        old: "before = and([before, not(&g)]);",
        new: "",
    },
    Mutant {
        name: "put keeps the old value",
        old: "let g = and([g, not(&q)]);",
        new: "let _ = q;",
    },
    Mutant {
        name: "put replaces nothing",
        old: "let mut out = vec![(k, v, t(true))];",
        new: r#"let mut out = vec![];
                let _ = v;"#,
    },
    Mutant {
        name: "a fold goes on after the end",
        old: "(x, self.below(i, &n))).collect();",
        new: "{ let _ = (i, &n); (x, t(true)) }).collect();",
    },
    Mutant {
        name: "a fold over a set counts equal elements twice",
        old: "steps = self.once(es)?;",
        new: "steps = es;",
    },
    Mutant {
        name: "VariantFilter takes all",
        old: "es.push((x.1, and([g, self.has_tag(&i, n)])));",
        new: "{ let _ = i; es.push((x.1, g)); }",
    },
    Mutant {
        name: "a CHOOSE from nothing has a fixed value",
        old: "return self.unspecified(None, &e.ty, t(true));",
        new: "return self.default(&e.ty);",
    },
    Mutant {
        name: "the wrong tag gives the value of another cell",
        old: "self.choose_known(vec![is], vec![x.1], &e.ty)?",
        new: "{ let _ = is; x.1 }",
    },
    Mutant {
        name: "MkSeq always has all places",
        old: r#"let n = ite_int(&self.compare("LT", &all, &n), &all, &n);"#,
        new: r#"let n = { let _ = n; all };"#,
    },
    Mutant {
        name: "only the first use of a LET is noted",
        old: r#"                        let (id, v) = cache.get().unwrap().clone();
                        self.note(v);"#,
        new: r#"                        let (id, _) = cache.get().unwrap().clone();"#,
    },
    Mutant {
        name: "a condition on a vague next value is certain",
        old: "if let Some(v) = self.vague_next.get(n).cloned() {",
        new: "if let Some(v) = None {",
    },
    Mutant {
        name: "no guess for a CHOOSE with several candidates, for an observation",
        old: "self.guess(or(others));",
        new: "let _ = others;",
    },
    Mutant {
        name: "Quint: a place that is not there",
        old: "self.note(or([not(&inside), vague]));",
        new: "self.note(vague); let _ = inside;",
    },
    Mutant {
        name: "Quint: the tail of an empty list",
        old: "if o == TAIL { self.note(empty) } else { self.guess(empty) }",
        new: "self.guess(empty);",
    },
    Mutant {
        name: "Quint: a reversed slice",
        old: "self.note(or([reversed, outside]));",
        new: "self.note(outside); let _ = reversed;",
    },
    Mutant {
        name: "Quint: a slice outside of the list",
        old: "self.note(or([reversed, outside]));",
        new: "self.note(reversed); let _ = outside;",
    },
    Mutant {
        name: "Quint: a reversed range",
        old: "self.note(not(&fine));",
        new: "let _ = fine;",
    },
    Mutant {
        name: "the elements of a set without those of an infinite one",
        old: "None => self.under(&g, |e| e.member_of(c, y, env))?,",
        new: r#"None => t(o != "SET_MINUS"),"#,
    },
];

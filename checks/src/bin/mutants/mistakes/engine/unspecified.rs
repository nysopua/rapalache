//! Mistakes in `src/engine/unspecified.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "an unknown variant has only the tags of its example",
        old: "for (tag, t) in ts.iter() {",
        new: "for (tag, t) in ts.iter().filter(|t| xs.iter().any(|x| *x.0 == *t.0)) {",
    },
    Mutant {
        name: "a value without limits is not noted",
        old: r#"        if self.has_elements(r) {
            self.note(Doubt::missing(when));"#,
        new: "        if self.has_elements(r) {",
    },
    Mutant {
        name: "an unknown set has no other elements than its example",
        old: r#"es.into_iter().map(|e| e.0).chain(self.pool(t)).collect()"#,
        new: r#"es.into_iter().map(|e| e.0).collect()"#,
    },
    Mutant {
        name: "no guess for a CASE without an arm that fits, for an observation",
        old: "self.guess(not(&or(gs)));",
        new: "",
    },
    Mutant {
        name: "no guess for a CASE with arms that overlap, for an observation",
        old: "self.guess(and([g.clone(), or(gs[..i].iter().cloned())]));",
        new: "let _ = (i, g);",
    },
    Mutant {
        name: "a key of Gen has two values",
        old: r#"ps.push((k, v, and(c)));"#,
        new: r#"ps.push((k, v, c[0].clone()));"#,
    },
    Mutant {
        name: "Gen gives no empty sequence",
        old: r#"self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));"#,
        new: r#"self.side.push(and([len.ge(Int::from_i64(1)), len.le(&all)]));"#,
    },
    Mutant {
        name: "Gen gives only full sets",
        old: r#"(0..n).map(|_| Ok((self.generate(t, n)?, Bool::fresh_const("gen")))).collect::<Res<Vec<_>>>()?"#,
        new: r#"(0..n).map(|_| Ok((self.generate(t, n)?, crate::engine::t(true)))).collect::<Res<Vec<_>>>()?"#,
    },
    Mutant {
        name: "a sequence of Gen has any length",
        old: r#"self.side.push(and([len.ge(Int::from_i64(0)), len.le(&all)]));"#,
        new: r#"self.side.push(len.ge(Int::from_i64(0)));"#,
    },
    Mutant {
        name: "a variant of Gen has any tag",
        old: r#"self.side.push(or(is));"#,
        new: r#"let _ = is;"#,
    },
];

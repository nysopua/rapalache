//! Mistakes in `src/engine/equality.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "set equality in one direction",
        old: "and([x, self.subset(b, a)?])",
        new: "x",
    },
    Mutant {
        name: "function equality in one direction",
        old: "c.push(or([not(h)].into_iter().chain(b)));",
        new: "let _ = (h, b);",
    },
    Mutant {
        name: "function equality ignores the values",
        old: "d.push(and([h.clone(), q.clone(), r]));",
        new: "{ let _ = r; d.push(and([h.clone(), q.clone()])); }",
    },
    Mutant {
        name: "sequences are equal without the same length",
        old: "let mut c = vec![eq_int(&m, &n)];",
        new: "let mut c = vec![t(true)];",
    },
    Mutant {
        name: "variants are equal without the same value",
        old: "c.push(or([not(&is), q]));",
        new: "let _ = q;",
    },
    Mutant {
        name: "several violations: a smaller set is the same",
        old: r#"and(known.into_iter().chain(there))"#,
        new: r#"{ let _ = there; and(known) }"#,
    },
    Mutant {
        name: "several violations: a larger set is the same",
        old: r#"and(known.into_iter().chain(there))"#,
        new: r#"{ let _ = known; and(there) }"#,
    },
    Mutant {
        name: "several violations: functions with the same domain are the same",
        old: r#"Ok(and([self.is(k, &v.0)?, self.is(x, &v.1)?]))"#,
        new: r#"{ self.is(x, &v.1)?; self.is(k, &v.0) }"#,
    },
    Mutant {
        name: "several violations: the start of a sequence is the same",
        old: r#"and([n.eq(Int::from_u64(vs.len() as u64))].into_iter().chain(all(xs, vs)?))"#,
        new: r#"{ let _ = n; and(all(xs, vs)?) }"#,
    },
    Mutant {
        name: "several violations: the tag of a variant does not matter",
        old: r#"Some(x) => and([i.eq(text(tag)?), self.is(x.1, v)?]),"#,
        new: r#"Some(x) => self.is(x.1, v)?,"#,
    },
];

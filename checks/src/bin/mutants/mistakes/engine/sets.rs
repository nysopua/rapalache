//! Mistakes in `src/engine/sets.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a chosen function has values of absent elements",
        old: "gs.push(or([not(&g), h]));",
        new: "let _ = h;",
    },
    Mutant {
        name: "an empty range removes the state",
        old: "(self.add(V::I(i)), g)\n            }\n            V::Vague",
        new: "self.side.push(g.clone());\n                (self.add(V::I(i)), g)\n            }\n            V::Vague",
    },
    Mutant {
        name: "two choices from a set that TLA+ does not specify",
        old: "if guessed || !r.doubt().is_none() {",
        new: "if false {",
    },
    Mutant {
        name: "a CHOOSE in a set with a name is the same each time",
        old: "if guessed || !r",
        new: r#"let _ = guessed;
        if !r"#,
    },
    Mutant {
        name: "each set with a name can be used again",
        old: "Ok(if self.is_steady_set(s) { s } else",
        new: "Ok(if true { s } else",
    },
    Mutant {
        name: "a difference with an infinite set is a choice from all of it",
        old: "(x, and([g, if minus { not(&m) } else { m }]))",
        new: "(x, if minus { g } else { and([g, m]) })",
    },
    Mutant {
        name: "an intersection with an infinite set is a choice from the other one",
        old: "(x, and([g, if minus { not(&m) } else { m }]))",
        new: "(x, if minus { and([g, not(&m)]) } else { g })",
    },
    Mutant {
        name: "x \\in A \\ B only looks at A",
        old: "and([m, if matches!(self.cell(set), V::Minus(..)) { not(&n) } else { n }])",
        new: "if matches!(self.cell(set), V::Minus(..)) { m } else { and([m, n]) }",
    },
    Mutant {
        name: "x \\in A \\intersect B only looks at B",
        old: "and([m, if matches!(self.cell(set), V::Minus(..)) { not(&n) } else { n }])",
        new: "if matches!(self.cell(set), V::Minus(..)) { and([m, not(&n)]) } else { n }",
    },
    Mutant {
        name: "a set that TLA+ does not specify is finite",
        old: "V::Vague(..) => None,",
        new: "V::Vague(s) => self.is_finite(*s.peek()),",
    },
    Mutant {
        name: "the elements of a set without those of an infinite one",
        old: "es.push((c, and([g, not(&m)])));",
        new: "let _ = m;\n                    es.push((c, g));",
    },
    Mutant {
        name: "a set forgets that it has no certain value",
        old: "{ *known.peek() } else { self.add(V::Vague(known)) }",
        new: "{ *known.peek() } else { *known.peek() }",
    },
    Mutant {
        name: "x \\in { y \\in S: P } only looks at P",
        old: "let p = self.under(&m, |e| e.test(&p, x))?;\n                and([m, p])",
        new: "self.under(&m, |e| e.test(&p, x))?",
    },
    Mutant {
        name: "a choice from { y \\in S: P } forgets P",
        old: "let p = self.under(&g, |e| e.test(&p, x))?;\n                (x, and([g, p]))",
        new: "self.under(&g, |e| e.test(&p, x))?;\n                (x, g)",
    },
    Mutant {
        name: "a set with a name is about the state where it is used",
        old: "if self.cur == *cur && self.next == *next && self.vague_next == *vague_next {",
        new: "if true || (self.cur == *cur && self.next == *next && self.vague_next == *vague_next) {",
    },
    Mutant {
        name: "a choice from one of several sets forgets which one",
        old: "gs.push(and([g, h]));\n                    }",
        new: "gs.push(h);\n                    }",
    },
    Mutant {
        name: "x is in each of several sets",
        old: "let m = and([g, m]);\n                    if m",
        new: "if m",
    },
    Mutant {
        name: "[S -> T] is not a part of [S -> U] if S is empty",
        old: "return Ok(or([none, all]));",
        new: "let _ = none;\n                return Ok(all);",
    },
    Mutant {
        name: "a set that is not finite is infinite",
        old: "V::Where(s, _) => self.is_finite(*s).filter(|f| *f),",
        new: "V::Where(s, _) => self.is_finite(*s),",
    },
    Mutant {
        name: "the elements of a large set say once what is not certain",
        old: "self.listed.insert(set, known.clone());",
        new: "self.listed.insert(set, Vague::new(known.peek().clone(), Doubt::none()));",
    },
];

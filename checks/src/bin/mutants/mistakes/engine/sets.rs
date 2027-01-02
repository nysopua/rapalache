//! Mistakes in `src/engine/sets.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a chosen function has values of absent elements",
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
        name: "an empty range removes the state",
        old: "Ok(Some((self.add(V::I(i)), g)))",
        new: "{ self.side.push(g.clone()); Ok(Some((self.add(V::I(i)), g))) }",
    },
    Mutant {
        name: "two choices from a set that TLA+ does not specify",
        old: "is_lazy(&e) && is_specified(&e)",
        new: "is_lazy(&e) && (is_specified(&e) || true)",
    },
    Mutant {
        name: "a difference with an infinite set is a choice from all of it",
        old: r#"Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))"#,
        new: r#"Ok(Some((x, if o == "SET_MINUS" { g } else { and([g, m]) })))"#,
    },
    Mutant {
        name: "an intersection with an infinite set is a choice from the other one",
        old: r#"Ok(Some((x, and([g, if o == "SET_MINUS" { not(&m) } else { m }]))))"#,
        new: r#"Ok(Some((x, if o == "SET_MINUS" { and([g, not(&m)]) } else { g })))"#,
    },
    Mutant {
        name: "x \\in A \\ B only looks at A",
        old: r#"return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));"#,
        new: r#"return Ok(if o == "SET_MINUS" { m } else { and([m, n]) });"#,
    },
    Mutant {
        name: "x \\in A \\intersect B only looks at B",
        old: r#"return Ok(and([m, if o == "SET_MINUS" { not(&n) } else { n }]));"#,
        new: r#"return Ok(if o == "SET_MINUS" { and([m, not(&n)]) } else { n });"#,
    },
    Mutant {
        name: "x \\in A \\ B forgets that B has no certain value",
        old: "let n = self.under(&m, |e| e.member_of(x, b, env))?;",
        new: "let n = self.watch(|e| e.member_of(x, b, env))?.0;",
    },
];

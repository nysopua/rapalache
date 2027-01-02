//! Mistakes in `src/engine/holds.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a witness for FORALL",
        old: r#"if (o == "EXISTS3") != neg && witness {"#,
        new: "if witness {",
    },
    Mutant {
        name: "a witness in the condition of IF",
        old: r#"let c = self.holds(c, env, false, false)?;
                match c.as_bool() {
                    Some(true) => return self.holds"#,
        new: r#"let c = self.holds(c, env, false, true)?;
                match c.as_bool() {
                    Some(true) => return self.holds"#,
    },
    Mutant {
        name: "Quint: an assert inside of a value",
        old: r#"if !self.trust {
                    self.note(Doubt"#,
        new: r#"if false {
                    self.note(Doubt"#,
    },
    Mutant {
        name: "Quint: an assert after a part that decides the result",
        old: "all.push(and([before.clone(), f]));",
        new: "all.push(f);",
    },
    Mutant {
        name: "Quint: a condition with Gen decides with only one value of it",
        old: "if has_gen(e) { unsupported(",
        new: "if false { unsupported(",
    },
    Mutant {
        name: "Quint: an assert for no element",
        old: "all.push(and([g, f]));",
        new: "all.push(f); let _ = g;",
    },
    Mutant {
        name: "Quint: any in the order of its parts",
        old: "return Ok(or([first, b]));\n            }\n            K::Op(o, a) => (&**o, &a[..]),",
        new: "return Ok(or([first, b]));\n            }\n            K::Op(o, a) => (if &**o == ANY { \"OR\" } else { &**o }, &a[..]),",
    },
    Mutant {
        name: "Quint: an assert in a part of a value",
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
        old: "let _ = known.set(self.watch(|e| e.fails(d, env))?);",
        new: "let _ = (d, env); let _ = known.set(Vague::new(t(false), Doubt::none()));",
    },
    Mutant {
        name: "Quint: an assert in a constant",
        old: r#"("constant", [x]) => self.fails(x, &None),"#,
        new: r#"("constant", [_]) => Ok(t(false)),"#,
    },
    Mutant {
        name: "Quint: an assert in the body of a set",
        old: r#"("SET_MAP" | "FUN_CTOR", [p, sets @ ..]) => self"#,
        new: r#"("SET_MAP" | "FUN_CTOR", [p, sets @ ..]) if false => self"#,
    },
    Mutant {
        name: "Quint: an assert in a part of if",
        old: r#"Ok(or([f, and([g.clone(), x]), and([not(&g), y])]))"#,
        new: r#"{ let _ = (g, x, y); Ok(f) }"#,
    },
    Mutant {
        name: "Quint: an assert in both parts of if",
        old: r#"Ok(or([f, and([g.clone(), x]), and([not(&g), y])]))"#,
        new: r#"{ let _ = g; Ok(or([f, x, y])) }"#,
    },
    Mutant {
        name: "Quint: an assert for another case of match",
        old: r#"all.push(and([before.clone(), g.clone(), f]));"#,
        new: r#"all.push(and([before.clone(), f]));"#,
    },
    Mutant {
        name: "Quint: an assert inside of a fold",
        old: r#"if self.may_assert(body) {
                    return unsupported("an assert ins"#,
        new: r#"if false {
                    return unsupported("an assert ins"#,
    },
];

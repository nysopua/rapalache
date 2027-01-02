//! Mistakes in `src/engine/holds.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a part with a doubt ends the search for one that decides the result without it",
        old: "let decided = b.as_bool() == Some(!conj) && v.is_none();",
        new: "let decided = b.as_bool() == Some(!conj);",
    },
    Mutant {
        name: "a witness for FORALL",
        old: r#"if exists && witness {"#,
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
        old: r#"if !self.settings.trust {
                    self.note(Doubt"#,
        new: r#"if false {
                    self.note(Doubt"#,
    },
    Mutant {
        name: "Quint: an assert after a part that decides the result",
        old: "all.push(Vague::and(vec![before.clone(), f]));",
        new: "all.push(f);",
    },
    Mutant {
        name: "Quint: a condition with Gen decides with only one value of it",
        old: "if has_gen(e) { unsupported(",
        new: "if false { unsupported(",
    },
    Mutant {
        name: "Quint: an assert for an element that is missing",
        old: "all.push(Vague::new(t(false), doubt));",
        new: "let _ = doubt;",
    },
    Mutant {
        name: "Quint: an assert for no element",
        old: "all.push(Vague::and(vec![Vague::sure(g), f]));",
        new: "all.push(f); let _ = g;",
    },
    Mutant {
        name: "Quint: any in the order of its parts",
        old: "return Ok(Vague::or(vec![self.fails_first(ds, &env)?, self.fails(b, &env)?]));\n            }\n            K::Op(o, a) => (*o, &a[..]),",
        new: "return Ok(Vague::or(vec![self.fails_first(ds, &env)?, self.fails(b, &env)?]));\n            }\n            K::Op(o, a) => (if *o == Op::Any { Op::Or } else { *o }, &a[..]),",
    },
    Mutant {
        name: "Quint: an assert in a part of a value",
        old: r#"_ => self.fails_any(a, env),"#,
        new: r#"_ => Ok(never()),"#,
    },
    Mutant {
        name: "Quint: an assert in a definition of an action",
        old: "let _ = known.set(self.fails(d, env)?);",
        new: "let _ = (d, env); let _ = known.set(never());",
    },
    Mutant {
        name: "Quint: an assert in a constant",
        old: r#"K::Constant(x) => return self.fails(x, &None),"#,
        new: r#"K::Constant(_) => return Ok(never()),"#,
    },
    Mutant {
        name: "Quint: an assert in the body of a set",
        old: r#"K::Build(_, p, over) => return self.fails_for(&over.iter().map(|(x, s)| (x, s)).collect::<Vec<_>>(), p, env)"#,
        new: r#"K::Build(_, _, over) => return self.fails_any(over.iter().map(|x| &x.1), env)"#,
    },
    Mutant {
        name: "Quint: an assert in a part of if",
        old: r#"Ok(Vague::or(vec![f, Vague::and(vec![yes, x]), Vague::and(vec![no, y])]))"#,
        new: r#"{ let _ = (yes, no, x, y); Ok(f) }"#,
    },
    Mutant {
        name: "Quint: an assert in both parts of if",
        old: r#"Ok(Vague::or(vec![f, Vague::and(vec![yes, x]), Vague::and(vec![no, y])]))"#,
        new: r#"{ let _ = (yes, no); Ok(Vague::or(vec![f, x, y])) }"#,
    },
    Mutant {
        name: "Quint: an assert for another case of match",
        old: "now.extend([guard.clone(), self.fails(&p[1], env)?]);",
        new: "now.push(self.fails(&p[1], env)?);",
    },
    Mutant {
        name: "Quint: an assert inside of a fold",
        old: r#"if self.may_assert(body) {
            return unsupported("an assert ins"#,
        new: r#"if false {
            return unsupported("an assert ins"#,
    },
];

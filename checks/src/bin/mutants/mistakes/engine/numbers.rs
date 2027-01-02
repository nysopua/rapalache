//! Mistakes in `src/engine/numbers.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a wrong remainder",
        old: r#"Arith::Mod => a.modulo(b)"#,
        new: r#"Arith::Mod => a.rem(b)"#,
    },
    Mutant {
        name: "a..b has all numbers that are possible",
        old: r#"r.push((self.add(V::I(i)), g));"#,
        new: r#"r.push((self.add(V::I(i)), t(true)));"#,
    },
    Mutant {
        name: "the limits of a choice are those of its first case",
        old: r#"(a.0.zip(b.0).map(|(x, y)| x.min(y)), a.1.zip(b.1).map(|(x, y)| x.max(y)))"#,
        new: r#"{ let _ = b; a }"#,
    },
    Mutant {
        name: "the limits of a difference have the wrong sign",
        old: r#"reduce(|a, b| plus(a, minus(b)))"#,
        new: r#"reduce(plus)"#,
    },
    Mutant {
        name: "the limits of a product use the wrong ends",
        old: r#"match [f(a, b), f(a, d), f(c, b), f(c, d)]"#,
        new: r#"match [f(a, b), f(c, d)]"#,
    },
    Mutant {
        name: "the limits of a remainder are too small",
        old: r#"n.checked_abs().map(|n| n - 1)"#,
        new: r#"n.checked_abs().map(|n| n - 2)"#,
    },
    Mutant {
        name: "an element of a..b has only the first limit",
        old: r#"(Some(a), Some(b)) => Some((a.0, b.1)),"#,
        new: r#"(Some(a), Some(_)) => Some(a),"#,
    },
    Mutant {
        name: "a range with an end that has no limits is empty",
        old: r#"            self.note(Doubt::unreal(some));
"#,
        new: "",
    },
    Mutant {
        name: "a power with a negative exponent is 1",
        old: "Ok(ite_int(&unspecified, &any, &r))",
        new: "Ok(ite_int(&unspecified, &Int::from_i64(1), &r))",
    },
    Mutant {
        name: "0^0 is 1",
        old: "let none = if not_zero {",
        new: "let none = if not_zero || true {",
    },
    Mutant {
        name: "a power that TLA+ does not specify is another value each time",
        old: "let any = FuncDecl::new(\"power\", &[&Sort::int(), &Sort::int()], &Sort::int()).apply(&[a, b]).as_int().expect(\"an integer\");",
        new: "let any = Int::fresh_const(\"power\");",
    },
    Mutant {
        name: "a power forgets the exponents that were left out",
        old: r#"            self.note(Doubt::unreal(other));
"#,
        new: r#"            let _ = other;
"#,
    },
    Mutant {
        name: "the cases of a power start at 0",
        old: "if k >= first {\n                cases.push((eq_int(b, &Int::from_i128(k)), power.clone()));",
        new: "if k >= first {\n                cases.push((eq_int(b, &Int::from_i128(k - first)), power.clone()));",
    },
];

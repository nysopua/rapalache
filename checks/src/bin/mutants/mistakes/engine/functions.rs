//! Mistakes in `src/engine/functions.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "absent cells hide equal ones",
        old: r#"for (y, h) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&and([h.clone(), q])));"#,
        new: r#"for (y, _) in &r {
                let q = self.equal(x, *y)?;
                c.push(not(&q));"#,
    },
    Mutant {
        name: "EXCEPT changes all values",
        old: "*w = self.either(&q, new, *w)?;",
        new: "{ let _ = q; *w = new; }",
    },
    Mutant {
        name: "EXCEPT of a sequence counts from 0",
        old: "let q = eq_int(&k, &Int::from_u64(j as u64 + 1));",
        new: "let q = eq_int(&k, &Int::from_u64(j as u64));",
    },
    Mutant {
        name: "append always writes at the end",
        old: "*y = self.either(&end, x, *y)?;",
        new: "let _ = (end, y);",
    },
    Mutant {
        name: "concatenation is off by one",
        old: "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64)));",
        new: "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64 + 1)));",
    },
    Mutant {
        name: "a slice can have a negative length",
        old: r#"let len = ite_int(&self.compare(Compare::Lt, &len, &zero), &zero, &len);"#,
        new: "",
    },
    Mutant {
        name: "only the first use of f[x] is noted",
        old: r#"            return Ok(self.take(r));
        }
        let (mut gs"#,
        new: r#"            return Ok(*r.peek());
        }
        let (mut gs"#,
    },
    Mutant {
        name: "f[x] is the same for all types",
        old: r#"let key = (f, x, (!plain).then(|| ty.clone()));"#,
        new: r#"let key = (f, x, None);"#,
    },
    Mutant {
        name: "f[x] has another value for each way to write its type",
        old: r#"if !plain && !ty.is_known() {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "only the first use of f[x] with an unknown type is uncertain",
        old: "doubt = doubt.or(Doubt::unreal(none));",
        new: "doubt = doubt.or(Doubt::missing(none));",
    },
    Mutant {
        name: "SetAsFun of the same set is another function each time",
        old: "self.results.as_fun.insert(set, (r, open.clone()));",
        new: "",
    },
];

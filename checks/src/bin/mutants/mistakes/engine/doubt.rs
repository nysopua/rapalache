//! Mistakes in `src/engine/doubt.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a range that does not matter hides violations",
        old: "unreal: and([c.clone(), self.unreal.clone()])",
        new: "unreal: self.unreal.clone()",
    },
    Mutant {
        name: "a value that is only used under a condition has no doubt",
        old: "missing: and([c.clone(), self.missing.clone()])",
        new: "missing: { let _ = c; t(false) }",
    },
    Mutant {
        name: "a vague part is ignored if another part is open",
        old: "or([if conj { b.clone() } else { not(b) }, doubt(d).clone()])",
        new: "and([if conj { b.clone() } else { not(b) }, not(doubt(d))])",
    },
    Mutant {
        name: "a disjunction is vague like a conjunction",
        old: "or([if conj { b.clone() } else { not(b) }, doubt(d).clone()])",
        new: "{ let _ = conj; or([b.clone(), doubt(d).clone()]) }",
    },
    Mutant {
        name: "a part that is not real can be a reason for a violation",
        old: "unreal: join(Doubt::is_unreal) }",
        new: "unreal: t(false) }",
    },
    Mutant {
        name: "a value from before has no doubt",
        old: "        self.note(v.doubt);\n",
        new: "",
    },
    Mutant {
        name: "a value from before is always possible",
        old: "        self.note(v.doubt);\n",
        new: "        self.note(Doubt::missing(v.doubt.missing));\n",
    },
    Mutant {
        name: "a view takes values from before, without what is not specified about them",
        old: "let (apps, as_fun) = (std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));",
        new: "let (apps, as_fun) = (self.apps.clone(), self.as_fun.clone());",
    },
];

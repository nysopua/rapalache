//! Mistakes in `src/engine/results.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a view takes values from before, without what is not specified about them",
        old: "let results = std::mem::take(&mut self.results);",
        new: "let results = std::mem::take(&mut self.results);\n        (self.results.apps, self.results.as_fun) = (results.apps.clone(), results.as_fun.clone());",
    },
];

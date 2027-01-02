//! One file for each in `src`, so that two changes of different files do not meet here. Add a mistake for each new kind of rule.

mod checker;
mod config;
mod engine;
mod ir;
mod linked;
mod main;
mod modules;
mod prep;
mod quint;
mod settings;
mod temporal;
mod trans;

pub struct Mutant {
    pub name: &'static str,
    /// Its first occurrence is replaced.
    pub old: &'static str,
    pub new: &'static str,
}

/// The mistakes of each file in `src`
const ALL: &[(&str, &[Mutant])] = &[
    ("checker", checker::ALL),
    ("config", config::ALL),
    ("engine/choices", engine::choices::ALL),
    ("engine/division", engine::division::ALL),
    ("engine/equality", engine::equality::ALL),
    ("engine/eval", engine::eval::ALL),
    ("engine/functions", engine::functions::ALL),
    ("engine/holds", engine::holds::ALL),
    ("engine/mod", engine::core::ALL),
    ("engine/numbers", engine::numbers::ALL),
    ("engine/sets", engine::sets::ALL),
    ("engine/doubt", engine::doubt::ALL),
    ("engine/results", engine::results::ALL),
    ("engine/unspecified", engine::unspecified::ALL),
    ("ir", ir::ALL),
    ("linked", linked::ALL),
    ("main", main::ALL),
    ("modules", modules::ALL),
    ("prep", prep::ALL),
    ("quint", quint::ALL),
    ("settings", settings::ALL),
    ("temporal", temporal::ALL),
    ("trans", trans::ALL),
];

/// All mistakes, each with its file
pub fn all() -> impl Iterator<Item = (&'static str, &'static Mutant)> {
    ALL.iter().flat_map(|(file, all)| all.iter().map(move |m| (*file, m)))
}

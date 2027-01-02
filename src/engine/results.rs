//! What was computed before.
//!
//! Two of these tables are a part of the meaning: `f[x]` and `SetAsFun(S)` can have a choice of the solver in them, and both have to be
//! the same value each time. The others only save time. They keep a shared part of an expression from being computed once for each way
//! that leads to it, which is exponential in the depth.

use super::*;

/// The doubts in here depend on `Settings::strict` and `Settings::trust`.
#[derive(Default)]
pub(super) struct Results {
    /// Results of `f[x]`, by the cells of `f` and `x`.
    /// The type is in the key if the cells do not say all about it: `<<>>` and `Variant("A", 1)` can have several types.
    pub apps: HashMap<(Id, Id, Option<Ty>), Vague<Id>>,
    /// Results of `SetAsFun(S)`, with the condition under which TLA+ leaves the choice open
    pub as_fun: HashMap<Id, (Id, Bool)>,
    pub eqs: HashMap<(Id, Id), Vague<Bool>>,
    /// Definitions that are the same in all states, by their address. The expression is kept, so the address stays its own.
    pub constants: HashMap<*const Ex, (E, Vague<Id>)>,
    /// The elements of sets that were written in another way
    pub listed: HashMap<Id, Vague<Id>>,
}

impl Engine {
    /// For a change of `Settings::trust`, since what was vague about a constant depends on it.
    pub fn forget_constants(&mut self) {
        self.results.constants.clear();
        self.results.listed.clear();
    }

    /// `watch` with `strict`, so that it also notes numbers that TLA+ does not specify. It computes everything again, because what
    /// is known from before does not say this.
    pub fn watch_strictly<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<Vague<T>> {
        let results = std::mem::take(&mut self.results);
        let (strict, guessed) = (std::mem::replace(&mut self.settings.strict, true), self.seen.guessed);
        let r = self.watch(f);
        (self.settings.strict, self.seen.guessed, self.results) = (strict, guessed, results);
        r
    }
}

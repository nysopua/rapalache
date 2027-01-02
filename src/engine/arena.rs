//! The values, each with a number. Equal ones have the same number, so a value stays the same wherever it is used.

use super::*;

#[derive(Default)]
pub struct Arena {
    cells: Vec<V>,
    /// Is the cell a literal, or a tuple of literals? Then it differs from all other cells of this kind.
    plain: Vec<bool>,
    ids: HashMap<V, Id>,
    strings: Vec<String>,
    numbers: HashMap<String, usize>,
}

impl Arena {
    pub fn cell(&self, id: Id) -> &V {
        &self.cells[id as usize]
    }

    pub(super) fn is_plain(&self, id: Id) -> bool {
        self.plain[id as usize]
    }

    pub(super) fn add(&mut self, v: V) -> Id {
        if let Some(id) = self.ids.get(&v) {
            return *id;
        }
        let id = self.cells.len() as Id;
        let plain = match &v {
            V::B(b) => b.as_bool().is_some(),
            V::I(i) | V::S(i) => i.kind() == AstKind::Numeral,
            V::Tup(xs) => xs.iter().all(|x| self.is_plain(*x)),
            _ => false,
        };
        self.plain.push(plain);
        self.cells.push(v.clone());
        self.ids.insert(v, id);
        id
    }

    /// The number that stands for a string in the solver
    pub(super) fn number_of(&mut self, s: &str) -> usize {
        if let Some(n) = self.numbers.get(s) {
            return *n;
        }
        self.strings.push(s.to_string());
        self.numbers.insert(s.to_string(), self.strings.len() - 1);
        self.strings.len() - 1
    }

    /// The string for a number of the solver, if it is one of the spec
    pub fn text(&self, number: usize) -> Option<&str> {
        self.strings.get(number).map(|s| &**s)
    }

    pub(super) fn known_number_of(&self, s: &str) -> Option<usize> {
        self.numbers.get(s).copied()
    }
}

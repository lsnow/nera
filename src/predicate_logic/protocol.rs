//! Erased one-index representation, private even for public contracts. A product describes the
//! resources at one ABI boundary, not a new trusted transition.
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Protocol<T, F, I, S> {
    pub name: String,
    pub states: [String; 2],
    pub fragment: String,
    pub owner: T,
    pub field: F,
    pub words: [u64; 2],
    pub origin: S,
    pub operations: Vec<Operation<I, S>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation<I, S> {
    pub function: I,
    pub requires: Vec<Atom>,
    pub ensures: Vec<Atom>,
    pub origin: S,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Position {
    Parameter(usize),
    Result,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Original,
    Empty,
    Registered,
    Fragment,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Atom {
    pub role: Role,
    pub position: Position,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Carrier {
    Owner,
    Loan,
    Word,
    Bool,
}

impl<T, F, I: Ord, S> Protocol<T, F, I, S> {
    pub(crate) fn has_factory(&self) -> bool {
        self.operations.iter().any(|op| op.requires.is_empty())
    }
    // In the one-index fragment all abstract preconditions are reachable
    // from a real fresh original, and every state can return to that original.
    pub(crate) fn complete(&self) -> bool {
        use Role::*;
        let any = |r| self.operations.iter().any(|op| op.at(r).is_some());
        self.has_factory()
            && any(Original)
            && any(Registered)
            && self.operations.iter().any(|op| op.produces(Registered))
            && self
                .operations
                .iter()
                .any(|op| op.at(Empty).is_some() && op.produces(Original))
    }
    pub(crate) fn well_formed(&self) -> bool {
        let names = [&self.name, &self.states[0], &self.states[1], &self.fragment];
        let mut unique = BTreeSet::new();
        let mut functions = BTreeSet::new();
        names
            .iter()
            .all(|s| !s.is_empty() && s.as_str() != "owns" && unique.insert(*s))
            && self.words[0] != self.words[1]
            && !self.operations.is_empty()
            && self
                .operations
                .iter()
                .all(|op| functions.insert(&op.function))
    }
}
impl<I, S> Operation<I, S> {
    pub(crate) fn at(&self, role: Role) -> Option<usize> {
        self.requires.iter().find_map(|a| match a.position {
            Position::Parameter(n) if a.role == role => Some(n),
            _ => None,
        })
    }
    pub(crate) fn produces(&self, role: Role) -> bool {
        self.ensures.iter().any(|a| a.role == role)
    }
    /// No user-defined rules: differences must be expressible as a single
    /// seal, extract, insert, remove or rebinding. The body is checked later.
    pub(crate) fn typed(&self, parameters: &[Carrier], result: Carrier) -> bool {
        use Carrier::*;
        use Position::*;
        use Role::*;
        let mut used = BTreeSet::new();
        for atom in &self.requires {
            let Parameter(n) = atom.position else {
                return false;
            };
            if !used.insert(n) {
                return false;
            }
            let expected = match atom.role {
                Original => Owner,
                Empty if self.produces(Original) => Owner,
                Empty | Registered => Loan,
                Fragment => Word,
            };
            if parameters.get(n) != Some(&expected) {
                return false;
            }
        }
        if parameters
            .iter()
            .enumerate()
            .any(|(i, t)| *t != Bool && !used.contains(&i))
        {
            return false;
        }
        let has = |r, p| {
            self.ensures.contains(&Atom {
                role: r,
                position: p,
            })
        };
        match (self.requires.len(), self.ensures.len(), result) {
            (0, 1, Owner) => parameters.is_empty() && has(Original, Result),
            (1, 1, Owner) => {
                self.at(Original).is_some() && has(Empty, Result)
                    || self.at(Empty).is_some() && has(Original, Result)
            }
            (1, 1, Word) => self.at(Fragment).is_some() && has(Fragment, Result),
            (1, 2, Word) => {
                self.at(Empty)
                    .is_some_and(|n| has(Registered, Parameter(n)))
                    && has(Fragment, Result)
            }
            (2, 1, Word) => {
                self.at(Registered)
                    .is_some_and(|n| has(Empty, Parameter(n)))
                    && self.at(Fragment).is_some()
            }
            _ => false,
        }
    }
}

//! Small pure models. Proofs and their instantiations neither contain nor
//! produce resource tokens. A limit failure is never a logical conclusion.
use super::{BTreeMap, BTreeSet, LogicBudget, LogicError as E, MAX_EXPRESSION_NODES};
pub mod maps;
pub mod sequence;
#[cfg(test)]
mod tests;
pub mod tree;

/// A bounded representation of a mathematical natural, not a machine word.
/// Ordering and `max` use mathematical order. No saturating or modular laws.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Nat(pub u128);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Add,
    Sub,
    Max,
}

impl Nat {
    pub fn word(self) -> Result<u64, E> {
        u64::try_from(self.0).map_err(|_| E::Overflow)
    }

    pub fn apply(self, op: Operation, rhs: Self, b: &mut LogicBudget) -> Result<Self, E> {
        b.charge(1)?;
        match op {
            Operation::Add => self.0.checked_add(rhs.0).map(Self).ok_or(E::Overflow),
            Operation::Sub => self.0.checked_sub(rhs.0).map(Self).ok_or(E::Unproved),
            Operation::Max => Ok(self.max(rhs)),
        }
    }
}

/// Check all three bindings, not just whether the final answer fits. This
/// does not add a subtraction or max instruction to the runtime profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordEquation {
    pub left: Nat,
    pub op: Operation,
    pub right: Nat,
    pub result: Nat,
}
impl WordEquation {
    pub fn check(self, observed: [u64; 3], b: &mut LogicBudget) -> Result<(), E> {
        b.charge(3)?;
        let result = self.left.apply(self.op, self.right, b)?;
        let actual = [self.left.word()?, self.right.word()?, result.word()?];
        if self.result != result || actual != observed {
            return Err(E::Unproved);
        }
        Ok(())
    }
}

//! Ordered, separating substitution. Coordinates are declaration ordinals,
//! never byte offsets, allocation sites or permissions. The application must
//! supply actual identities from the same world on both sides.
pub(crate) mod cover;
pub(crate) mod slots;
pub(crate) mod spine;
pub(crate) mod word;
use super::LogicBudget;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    /// One input (parameter, leaf) per result leaf in declaration order.
    pub sources: Vec<(usize, usize)>,
}

impl Equation {
    /// Substitute a bounded constructor frontier. No heap or authority is
    /// produced; callers still have to prove the actual destinations.
    pub(crate) fn instantiate<T: Copy>(&self, inputs: &[&[T]]) -> Option<Vec<T>> {
        self.sources
            .iter()
            .map(|&(i, j)| inputs.get(i)?.get(j).copied())
            .collect()
    }

    /// Instantiate a permutation lemma on distinct originals. Repeated
    /// binder occurrences cannot pay twice, even for equal-valued leaves.
    pub(crate) fn check<T: Ord>(
        &self,
        inputs: &[&[T]],
        output: &[T],
        b: &mut LogicBudget,
    ) -> Option<()> {
        self.verify(inputs, output, b).ok()?
    }

    pub(crate) fn verify<T: Ord>(
        &self,
        inputs: &[&[T]],
        output: &[T],
        b: &mut LogicBudget,
    ) -> Result<Option<()>, super::LogicError> {
        b.charge(1 + inputs.len() + self.sources.len() + output.len())?;
        for group in inputs {
            b.charge(group.len())?;
        }
        Ok(self.matches(inputs, output))
    }

    fn matches<T: Ord>(&self, inputs: &[&[T]], output: &[T]) -> Option<()> {
        let mut unused = BTreeSet::new();
        for group in inputs {
            if group.is_empty() || !group.iter().all(|x| unused.insert(x)) {
                return None;
            }
        }
        if output.is_empty() || self.sources.len() != output.len() || unused.len() != output.len() {
            return None;
        }
        for (&(i, j), dest) in self.sources.iter().zip(output) {
            let source = inputs.get(i)?.get(j)?;
            if source != dest || !unused.remove(source) {
                return None;
            }
        }
        unused.is_empty().then_some(())
    }
}

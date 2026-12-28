//! Ordered, separating substitution. Coordinates are declaration ordinals,
//! never byte offsets, allocation sites or permissions. The application must
//! supply actual identities from the same world on both sides.
use super::LogicBudget;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    /// One input (parameter, leaf) per result leaf in declaration order.
    pub sources: Vec<(usize, usize)>,
}

impl Equation {
    /// Instantiate a permutation lemma on distinct originals. Repeated
    /// binder occurrences cannot pay twice, even for equal-valued leaves.
    pub(crate) fn check<T: Ord>(
        &self,
        inputs: &[&[T]],
        output: &[T],
        b: &mut LogicBudget,
    ) -> Option<()> {
        b.charge(1 + inputs.len() + self.sources.len() + output.len())
            .ok()?;
        let mut unused = BTreeSet::new();
        for group in inputs {
            b.charge(group.len()).ok()?;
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

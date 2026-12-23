//! Exact sealed-package transport across acyclic branches. No constructor is
//! inferred from a join and no lost identity is replaced by an empty package.
use super::*;

impl ResourceState {
    pub(in crate::verifier::resource) fn check_inductive_join(
        &self,
        other: &Self,
        widen: bool,
    ) -> Result<(), ResourceJoinError> {
        if self.predicates.inductive != other.predicates.inductive
            || self.predicates.sealed_inductive != other.predicates.sealed_inductive
            || (widen && !self.predicates.inductive.is_empty())
        {
            return Err(ResourceJoinError::PredicateStateMismatch);
        }
        self.check_joined_inductive()?;
        other.check_joined_inductive()
    }

    /// Recheck against the actual joined heap and SSA values, not a cached
    /// pre-join certificate. A changed carrier or weakened authority must fail.
    pub(in crate::verifier::resource) fn check_joined_inductive(
        &self,
    ) -> Result<(), ResourceJoinError> {
        let mismatch = || ResourceJoinError::PredicateStateMismatch;
        let mut budget = LogicBudget::default();
        let mut reached = BTreeSet::new();
        for instance in self.predicates.inductive.values() {
            closed::check_ledger(self, instance, &mut budget).map_err(|_| mismatch())?;
            let mut current = instance;
            while let Some(step) = current.construction.step() {
                budget.charge(1).map_err(|_| mismatch())?;
                if !reached.insert(step.tail) {
                    return Err(mismatch());
                }
                current = self
                    .predicates
                    .sealed_inductive
                    .get(&step.tail)
                    .ok_or_else(mismatch)?;
            }
        }
        if reached.len() != self.predicates.sealed_inductive.len() {
            return Err(mismatch());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

//! Publication boundary for checked resource transitions. A candidate is local
//! to one input, never a token that can be applied to a different state. Rules,
//! evidence replay and logical budgets belong to the adapter, not this module.
use super::*;

/// The last fallible step (including the commit charge) belongs in `build`.
/// Also used by read-only projections, never to install them as real state.
pub(super) fn publish<T, E>(
    target: &mut T,
    build: impl FnOnce(&T) -> Result<T, E>,
) -> Result<(), E> {
    let checked = build(target)?;
    *target = checked;
    Ok(())
}

impl ResourceState {
    /// For adapters which already construct a complete successor. Do not clone
    /// the state again. Errors (including late audit failures) publish nothing.
    pub(in crate::verifier) fn try_replace<E>(
        &mut self,
        build: impl FnOnce(&Self) -> Result<Self, E>,
    ) -> Result<(), E> {
        publish(self, build)
    }

    /// Shared clone site for in-place updates and package rewrites only.
    pub(super) fn transition_candidate(&self) -> Self {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::candidate();
        self.clone()
    }

    /// For in-place adapters. Heap, loans, both predicate partitions, scratch
    /// values and identity counters are staged together. Diagnostics and work
    /// budgets deliberately remain outside this rollback boundary.
    pub(in crate::verifier) fn try_update<E>(
        &mut self,
        apply: impl FnOnce(&mut Self) -> Result<(), E>,
    ) -> Result<(), E> {
        self.try_replace(|input| {
            let mut candidate = input.transition_candidate();
            apply(&mut candidate)?;
            Ok(candidate)
        })
    }
}

/// Visible holder frame shared by identity-preserving moves and replacing
/// rewrites. The adapter must authenticate the selected instances separately.
/// This check neither opens a package nor grants access to its representation.
pub(super) fn check_holder_frame(
    ledger: &PredicateLedger,
    sources: &[PredicateHolder],
    destinations: &[PredicateHolder],
) -> Result<(), PredicateError> {
    for (i, source) in sources.iter().enumerate() {
        if sources[..i].contains(source) {
            return Err(PredicateError::InvalidBinding);
        }
        if ledger.finite.contains_key(source) && ledger.inductive.contains_key(source) {
            return Err(PredicateError::InvalidBinding);
        }
        if !ledger.contains(source) {
            return Err(PredicateError::MissingHolder);
        }
    }
    for (i, destination) in destinations.iter().enumerate() {
        if destinations[..i].contains(destination)
            || (ledger.contains(destination) && !sources.contains(destination))
        {
            return Err(PredicateError::HolderOccupied);
        }
    }
    if ledger.len() - sources.len() + destinations.len() > MAX_PREDICATE_INSTANCES {
        return Err(PredicateError::Budget);
    }
    Ok(())
}

impl PredicateLedger {
    /// Relabel the actual entry; never reconstruct it from a pointer or copy
    /// its cleanup duty. Each adapter checks its own same-holder policy first.
    pub(super) fn relocate(
        &mut self,
        source: PredicateHolder,
        destination: PredicateHolder,
    ) -> Result<(), PredicateError> {
        check_holder_frame(self, &[source], &[destination])?;
        if let Some(instance) = self.finite.remove(&source) {
            self.finite.insert(destination, instance);
        } else {
            let instance = self
                .inductive
                .remove(&source)
                .ok_or(PredicateError::MissingHolder)?;
            self.inductive.insert(destination, instance);
        }
        Ok(())
    }
}

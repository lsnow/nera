//! Checked, state-borrowing access to a closed package. Single-step consumers
//! use this boundary for tail lookup and relocation. Establishment audits concrete
//! construction records; this is not yet an unknown-length footprint.
//!
//! A view is neither a portable certificate nor new authority. It cannot outlive
//! its immutable input, and relocation rechecks the candidate's source and target
//! before changing either ledger entry.
use super::instance::snapshot_value;
use super::*;

enum Location {
    Visible(PredicateHolder),
    Sealed(InductiveInstanceId),
}

pub(super) struct ClosedPackage<'state> {
    instance: &'state InductiveInstance,
    // Keep the entire audited state borrowed, not just a detached record.
    _state: &'state ResourceState,
    location: Location,
}

/// Relocation is available only after checking the evaluated recursive actuals.
pub(super) struct MatchedTail<'state>(ClosedPackage<'state>);

impl<'state> ClosedPackage<'state> {
    pub(super) fn visible(
        state: &'state ResourceState,
        holder: PredicateHolder,
        expected: InductiveInstanceId,
        budget: &mut LogicBudget,
    ) -> Result<Self, InductiveCheckError> {
        let instance = state
            .predicates
            .inductive
            .get(&holder)
            .ok_or(InductiveCheckError::Resource(PredicateError::MissingHolder))?;
        if instance.id != expected {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        Self::establish(state, instance, Location::Visible(holder), budget)
    }

    pub(super) fn child(
        state: &'state ResourceState,
        parent: PredicateHolder,
        expected_parent: InductiveInstanceId,
        budget: &mut LogicBudget,
    ) -> Result<Self, InductiveCheckError> {
        let parent = state
            .predicates
            .inductive
            .get(&parent)
            .ok_or(InductiveCheckError::Resource(PredicateError::MissingHolder))?;
        if parent.id != expected_parent || parent.stale {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        if !parent.folded || parent.opening.is_some() {
            return Err(InductiveCheckError::Resource(PredicateError::OpenBoundary));
        }
        let id = parent
            .construction
            .step()
            .ok_or(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ))?
            .tail;
        let instance = state
            .predicates
            .sealed_inductive
            .get(&id)
            .ok_or(InductiveCheckError::Resource(PredicateError::MissingHolder))?;
        if instance.id != id {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        Self::establish(state, instance, Location::Sealed(id), budget)
    }

    fn establish(
        state: &'state ResourceState,
        instance: &'state InductiveInstance,
        location: Location,
        budget: &mut LogicBudget,
    ) -> Result<Self, InductiveCheckError> {
        instance
            .memory
            .validate()
            .map_err(|_| InductiveCheckError::Resource(PredicateError::InvalidDefinition))?;
        closed::check(state, instance, budget)?;
        Ok(Self {
            instance,
            _state: state,
            location,
        })
    }

    pub(super) fn matches(
        self,
        definition: &InductiveResourceDefinition,
        memory: &VirMemorySchema,
        arguments: Vec<ActualBranchValue>,
        budget: &mut LogicBudget,
    ) -> Result<MatchedTail<'state>, InductiveCheckError> {
        if self.instance.definition != *definition || self.instance.memory != *memory {
            return Err(InductiveCheckError::Resource(
                PredicateError::WrongDeclaration,
            ));
        }
        budget
            .charge(arguments.len())
            .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
        let arguments = arguments
            .into_iter()
            .map(|v| snapshot_value(v, budget))
            .collect::<Result<Vec<_>, _>>()?;
        if arguments != self.instance.arguments {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        Ok(MatchedTail(self))
    }
}

impl MatchedTail<'_> {
    /// Consume a visible tail into a parent's construction. A duplicate hidden
    /// identity is an error, never an overwrite of an existing responsibility.
    pub(super) fn seal(self, output: &mut ResourceState) -> Result<(), PredicateError> {
        let package = self.0;
        let Location::Visible(holder) = package.location else {
            return Err(PredicateError::InvalidBinding);
        };
        if output.predicates.inductive.get(&holder) != Some(package.instance) {
            return Err(PredicateError::InvalidBinding);
        }
        if output
            .predicates
            .sealed_inductive
            .contains_key(&package.instance.id)
        {
            return Err(PredicateError::AliasedAuthority);
        }
        let instance = output.predicates.inductive.remove(&holder).unwrap();
        output
            .predicates
            .sealed_inductive
            .insert(instance.id, instance);
        Ok(())
    }

    /// Expose only a child selected through its closed parent's identity edge.
    pub(super) fn expose(
        self,
        output: &mut ResourceState,
        holder: PredicateHolder,
    ) -> Result<(), PredicateError> {
        let package = self.0;
        let Location::Sealed(id) = package.location else {
            return Err(PredicateError::InvalidBinding);
        };
        if output.predicates.sealed_inductive.get(&id) != Some(package.instance) {
            return Err(PredicateError::InvalidBinding);
        }
        if output.predicates.contains(&holder) {
            return Err(PredicateError::HolderOccupied);
        }
        if output.predicates.len() >= MAX_PREDICATE_INSTANCES {
            return Err(PredicateError::Budget);
        }
        let instance = output.predicates.sealed_inductive.remove(&id).unwrap();
        output.predicates.inductive.insert(holder, instance);
        Ok(())
    }
}

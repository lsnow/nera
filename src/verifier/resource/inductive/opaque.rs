//! Guarded elimination of an opaque constructor. The empty branch grants no
//! endpoint authority; nonempty heads with complete field snapshots may be
//! temporarily written, then exactly restored. Other heads remain read-only.
//! An independent closed child may be tracked while this parent pins its actual
//! carrier; refold must recover it. No raw link becomes a child owner.
//! Refold requires unchanged heap/authority and restores the original opaque
//! representation, including its exact identity and pre-opening heap facts.
use super::instance::Construction;
use super::*;
mod consumption;
mod drain;
pub mod retirement;
pub(super) mod tail;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Opening {
    pub carrier: step::HeadCarrier,
    branch: BranchId,
    writable: bool,
    original: AbstractAllocation,
    exposed: AbstractAllocation,
    tail_holder: Option<PredicateHolder>,
    tail: Option<tail::Snapshot>,
    drain: Option<drain::Progress>,
}

#[cfg(test)]
mod tests;

fn read_permission(carrier: &step::HeadCarrier) -> AbstractPermission {
    AbstractPermission::new(
        carrier.permission.provenance(),
        carrier.permission.range(),
        AccessPermission::Read,
        FreeCapability::No,
    )
}

impl Opening {
    fn restored(&self, actual: &AbstractAllocation) -> bool {
        contents::restored(actual, &self.exposed, self.writable)
    }

    pub(super) fn permission(&self) -> AbstractPermission {
        if self.drain.is_some() {
            return self.carrier.permission;
        }
        match self.branch {
            BranchId::Base => self
                .carrier
                .permission
                .with_availability(PermissionAvailability::Consumed),
            BranchId::Step if self.writable => AbstractPermission::new(
                self.carrier.permission.provenance(),
                self.carrier.permission.range(),
                AccessPermission::Write,
                FreeCapability::No,
            ),
            BranchId::Step => read_permission(&self.carrier),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transfer(
    input: &ResourceState,
    parent: &InductiveInstance,
    holder: PredicateHolder,
    head: PredicateBinding,
    tail_holder: Option<PredicateHolder>,
    parameters: &[VirValue],
    unfold: bool,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    if !input.path_condition().is_reachable()
        || parent.stale
        || input.predicates.inductive.get(&holder) != Some(parent)
        || !parent.witnesses.is_empty()
        || parent
            .construction
            .carrier()
            .is_none_or(|c| c.binding != Some(head) || c.storage.is_some() || c.borrowing.is_some())
    {
        return Err(invalid());
    }
    parent.memory.validate().map_err(|_| invalid())?;
    let shape = parent
        .definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&parent.memory),
            budget,
        )
        .map_err(InductiveCheckError::Definition)?;
    if parameters
        .get(shape.root as usize)
        .is_none_or(|p| p.id != head.pointer)
    {
        return Err(invalid());
    }
    if unfold {
        let Construction::Opaque(carrier) = &parent.construction else {
            return Err(invalid());
        };
        closed::check(input, parent, budget)?;
        let actuals = parameters
            .iter()
            .zip(&parent.definition.body.parameters)
            .map(|(v, p)| actual(input, *v, p.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let branch = parent
            .definition
            .body
            .select_branch(
                &crate::vir::inductive_schema::Schema(&parent.memory),
                &actuals,
                &Observations {
                    retired_back_link: None,
                    state: input,
                    memory: &parent.memory,
                    shape: &shape,
                    head: None,
                },
                budget,
            )
            .map_err(InductiveCheckError::Branch)?;
        let original = input
            .allocation(carrier.allocation)
            .ok_or_else(invalid)?
            .clone();
        let mut exposed = original.clone();
        let whole = ByteRange::new(0, exposed.size_bytes()).map_err(|_| invalid())?;
        // Definition validation requires the nonempty branch to own and
        // initialize exactly this whole node. This is elimination of that held
        // branch, not an assumption made from a pointer or guard alone.
        if branch == BranchId::Step {
            exposed.mark_initialized(whole).map_err(|_| invalid())?;
            exposed.mark_valid(whole).map_err(|_| invalid())?;
        }
        let writable = branch == BranchId::Step
            && contents::capture(
                &mut exposed,
                &parent.memory,
                shape.pointee,
                carrier.allocation,
                input.next_predicate_scope,
                budget,
            )?;
        let mut opening = Opening {
            carrier: carrier.clone(),
            branch,
            writable,
            original,
            exposed,
            tail_holder,
            tail: None,
            drain: None,
        };
        let mut output = input.clone();
        let id = cleanup::InductiveOpeningId(output.next_predicate_scope);
        output.next_predicate_scope = output
            .next_predicate_scope
            .checked_add(1)
            .ok_or(InductiveCheckError::Resource(PredicateError::Budget))?;
        output
            .allocations
            .insert(carrier.allocation, opening.exposed.clone());
        *output.value_mut(head.permission).ok_or_else(invalid)? =
            AbstractValue::Permission(opening.permission());
        if let Some(tail_holder) = tail_holder {
            if tail_holder == holder || output.predicates.contains(&tail_holder) {
                return Err(InductiveCheckError::Resource(
                    PredicateError::HolderOccupied,
                ));
            }
            if writable
                && parent
                    .definition
                    .body
                    .step
                    .witnesses
                    .iter()
                    .all(|w| w.default.is_some())
            {
                opening.tail = Some(tail::expose(
                    &mut output,
                    parent,
                    tail_holder,
                    id,
                    &shape,
                    parameters,
                    budget,
                )?);
            }
        }
        let changed = output.predicates.inductive.get_mut(&holder).unwrap();
        changed.folded = false;
        changed.opening = Some(cleanup::Opening {
            id,
            source_action: None,
            tail: cleanup::TailReceipt::Pending,
        });
        changed.construction = Construction::OpaqueOpen(Box::new(opening));
        Ok(output)
    } else {
        let Construction::OpaqueOpen(opening) = &parent.construction else {
            return Err(invalid());
        };
        let carrier = &opening.carrier;
        if parent.folded
            || opening.drain.is_some()
            || tail_holder != opening.tail_holder
            || parent
                .opening
                .as_ref()
                .is_none_or(|o| o.tail != cleanup::TailReceipt::Pending)
            || !input
                .allocation(carrier.allocation)
                .is_some_and(|a| opening.restored(a))
            || input.value(head.pointer) != Some(&AbstractValue::Pointer(carrier.pointer))
            || input.value(head.permission)
                != Some(&AbstractValue::Permission(opening.permission()))
        {
            return Err(invalid());
        }
        let mut output = input.clone();
        if let Some(tail) = &opening.tail {
            tail::restore(input, parent, tail, budget)?;
            output.predicates.inductive.remove(&tail.holder);
        }
        output
            .allocations
            .insert(carrier.allocation, opening.original.clone());
        *output.value_mut(head.permission).ok_or_else(invalid)? = AbstractValue::Permission(
            carrier
                .permission
                .with_availability(PermissionAvailability::Consumed),
        );
        let changed = output.predicates.inductive.get_mut(&holder).unwrap();
        changed.folded = true;
        changed.opening = None;
        changed.construction = Construction::Opaque(carrier.clone());
        // Reaudit the complete reservation, including aliases and active loans.
        // The cloned candidate is discarded on failure; no partial restoration.
        closed::check(&output, &output.predicates.inductive[&holder], budget)?;
        Ok(output)
    }
}

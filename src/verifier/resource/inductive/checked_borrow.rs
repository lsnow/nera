//! Resource authorization for a local view of a child of an open opaque resource.
//! The child stays in the existing ledger, reserved until the ordinary loan
//! ends. The abstract allocation is a view of owned storage, never a new owner.
use super::instance::Construction;
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BorrowedTail {
    parent: InductiveInstanceId,
    opening: InductiveOpeningId,
    loan: crate::VirLoanId,
    allocation: AbstractAllocationId,
    original: AbstractAllocation,
    writable: bool,
    opened: Option<open::Opening>,
}

impl BorrowedTail {
    pub(super) fn allocation(&self) -> AbstractAllocationId {
        self.allocation
    }
}

/// Audit-only view of the reserved responsibility; never installed as an
/// additional ledger entry or used to manufacture a permission.
pub(super) fn reservation(
    parent: &InductiveInstance,
) -> Result<InductiveInstance, InductiveCheckError> {
    let Construction::BorrowedTail(view) = &parent.construction else {
        return Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding,
        ));
    };
    let mut reserved = parent.clone();
    reserved.folded = true;
    reserved.opening = None;
    reserved.construction = Construction::AnchoredTail {
        parent: view.parent,
        opening: view.opening,
    };
    Ok(reserved)
}

impl ResourceState {
    pub(in crate::verifier) fn prepare_checked_child_borrow(
        &self,
        memory: &VirMemorySchema,
        effect: crate::VirLoanEffect,
        access: crate::VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Result<(Self, AbstractPointer), InductiveCheckError> {
        let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
        if effect.parent.is_some() {
            return Err(invalid());
        }
        let Some(AbstractValue::Pointer(pointer)) = self.value(effect.source_pointer) else {
            return Err(invalid());
        };
        if !self.predicates.compositions.is_empty() {
            return self
                .begin_position_read(memory, effect, access, budget)
                .map_err(InductiveCheckError::Resource);
        }
        if matches!(
            pointer.address_origin,
            Some(AddressOrigin::SegmentCut { .. })
        ) {
            return self
                .prepare_cursor_view(memory, effect, access, *pointer, budget)
                .ok_or_else(invalid);
        }
        let mut selected = None;
        for (holder, child) in &self.predicates.inductive {
            budget
                .charge(1)
                .map_err(BranchError::Logic)
                .map_err(InductiveCheckError::Branch)?;
            let Construction::AnchoredTail { parent, opening } = child.construction else {
                continue;
            };
            let shape = child
                .definition
                .body
                .validate(&crate::vir::inductive_schema::Schema(memory), budget)
                .map_err(InductiveCheckError::Definition)?;
            if child.memory != *memory || shape.pointee != access {
                continue;
            }
            let actuals = child
                .arguments
                .iter()
                .map(|a| witness::value(a, budget))
                .collect::<Result<Vec<_>, _>>()?;
            let Some(BranchValue::Address { value: root, .. }) = actuals.get(shape.root as usize)
            else {
                return Err(invalid());
            };
            if self.observed_address_equality(*root, *pointer) != Some(true) {
                continue;
            }
            closed::check(self, child, budget)?;
            if child
                .definition
                .body
                .select_branch(
                    &crate::vir::inductive_schema::Schema(memory),
                    &actuals,
                    &Observations {
                        retired_back_link: None,
                        state: self,
                        memory,
                        shape: &shape,
                        head: None,
                    },
                    budget,
                )
                .map_err(InductiveCheckError::Branch)?
                != BranchId::Step
            {
                return Err(invalid());
            }
            let anchor = opaque::tail::anchor(self, child, budget)?;
            if anchor
                .binding
                .is_none_or(|b| b.permission != effect.source_permission)
            {
                return Err(invalid());
            }
            let AbstractAllocationId::External(parent_allocation) = anchor.allocation else {
                return Err(invalid());
            };
            if selected
                .replace((*holder, parent, opening, parent_allocation))
                .is_some()
            {
                return Err(invalid());
            }
        }
        let (holder, parent, opening, parent_allocation) = selected.ok_or_else(invalid)?;
        let shape = memory.object_shape(access).map_err(|_| invalid())?;
        if shape
            .resource_leaves()
            .iter()
            .any(|leaf| leaf.kind() != crate::VirPointerKind::Raw)
            || !shape.variants().is_empty()
            || effect.range.start_bytes != 0
            || effect.range.end_bytes < shape.size_bytes()
        {
            return Err(invalid());
        }
        let id = AbstractAllocationId::InductiveLoan {
            parent: parent_allocation,
            loan: effect.loan,
        };
        if self.allocations.contains_key(&id) {
            return Err(invalid());
        }
        let layout = memory.layout(access.layout).ok_or_else(invalid)?;
        let mut view = AbstractAllocation::new_local(layout.size_bytes, layout.alignment)
            .map_err(|_| invalid())?;
        let bytes = ByteRange::new(0, layout.size_bytes).map_err(|_| invalid())?;
        view.mark_initialized(bytes).map_err(|_| invalid())?;
        view.mark_valid(bytes).map_err(|_| invalid())?;
        let writable = effect.kind == crate::VirLoanKind::Mutable;
        if writable
            && !contents::capture(
                &mut view,
                memory,
                access,
                id,
                self.next_predicate_scope,
                budget,
            )?
        {
            return Err(invalid());
        }
        let pointer = AbstractPointer::new(
            AbstractProvenance::Known(id),
            U64Interval::exact(0),
            view.alignment(),
        )
        .with_memory_access(Some(access));
        let mut output = self.clone();
        if writable {
            output.next_predicate_scope = output
                .next_predicate_scope
                .checked_add(1)
                .ok_or(InductiveCheckError::Resource(PredicateError::Budget))?;
        }
        output
            .define_allocation(id, view.clone())
            .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
        let child = output
            .predicates
            .inductive
            .get_mut(&holder)
            .ok_or_else(invalid)?;
        child.folded = false;
        child.construction = Construction::BorrowedTail(Box::new(BorrowedTail {
            parent,
            opening,
            loan: effect.loan,
            allocation: id,
            original: view,
            writable,
            opened: None,
        }));
        Ok((output, pointer))
    }

    pub(in crate::verifier) fn finish_checked_child_borrow(
        &mut self,
        loan: crate::VirLoanId,
    ) -> Result<(), PredicateError> {
        if !self.predicates.compositions.is_empty() {
            return self.end_position_read(loan);
        }
        let mut matches = self
            .predicates
            .inductive
            .iter()
            .filter_map(|(holder, child)| {
                if let Construction::BorrowedTail(view) = &child.construction {
                    (view.loan == loan).then_some((*holder, view.clone()))
                } else {
                    None
                }
            });
        let Some((holder, view)) = matches.next() else {
            return self.finish_cursor_view(loan);
        };
        if view.opened.is_some()
            || matches.next().is_some()
            || self
                .loan(loan)
                .is_none_or(|l| l.activity() != LoanActivity::Ended || !l.authorities().is_empty())
            || self
                .allocation(view.allocation)
                .is_none_or(|actual| !contents::restored(actual, &view.original, view.writable))
        {
            return Err(PredicateError::Borrowed);
        }
        let mut output = self.clone();
        output.allocations.remove(&view.allocation);
        let child = output.predicates.inductive.get_mut(&holder).unwrap();
        child.folded = true;
        child.construction = Construction::AnchoredTail {
            parent: view.parent,
            opening: view.opening,
        };
        closed::check_transport(
            &output,
            &output.predicates.inductive[&holder],
            &mut LogicBudget::default(),
        )?;
        *self = output;
        Ok(())
    }
}

pub(super) mod open;

#[cfg(test)]
mod tests;

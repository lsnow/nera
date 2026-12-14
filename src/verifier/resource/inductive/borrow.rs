//! Local loans reserve the entire closed responsibility, not just its root.
//! The ordinary loan machinery owns lifetime/authority. This adapter keeps the
//! package sealed and permits only root-address observation until exact return.
use super::*;
use crate::{VirLoanEffect, VirLoanId, VirLoanKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ClosedBorrow {
    pub(super) effect: VirLoanEffect,
    pub(super) binding: PredicateBinding,
}

impl ResourceState {
    pub(in crate::verifier::resource) fn inductive_references_loan(&self, id: VirLoanId) -> bool {
        self.predicates
            .inductive
            .values()
            .chain(self.predicates.sealed_inductive.values())
            .any(|p| {
                p.construction.carrier().is_some_and(|h| {
                    h.permission.authority() == PermissionAuthority::Loan(id)
                        || h.borrowing.is_some_and(|b| b.effect.loan == id)
                })
            })
    }

    /// A formation view for the ordinary loan checks. The transfer consumer
    /// must seal both capabilities or discard this view on any failure.
    pub(in crate::verifier) fn prepare_inductive_borrow(
        &self,
        memory: &VirMemorySchema,
        effect: VirLoanEffect,
        access: VirMemoryAccess,
        size: u64,
    ) -> Option<(PredicateHolder, Self)> {
        if effect.kind != VirLoanKind::Mutable
            || effect.parent.is_some()
            || effect.range.start_bytes != 0
            || effect.range.end_bytes != size
        {
            return None;
        }
        let binding = PredicateBinding {
            pointer: effect.source_pointer,
            permission: effect.source_permission,
        };
        let (holder, parent) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .is_some_and(|h| h.binding == Some(binding))
        })?;
        let head = parent.construction.carrier()?;
        if &parent.memory != memory
            || head.pointer.memory_access() != Some(access)
            || head.permission.range() != AbstractByteRange::Exact(ByteRange::new(0, size).ok()?)
        {
            return None;
        }
        carrier::check_rebinding(self, *holder, parent, binding, &mut LogicBudget::default())
            .ok()?;
        let (holder, permission) = (*holder, head.permission);
        let mut formation = self.clone();
        formation
            .values
            .insert(binding.permission, AbstractValue::Permission(permission));
        Some((holder, formation))
    }

    pub(in crate::verifier) fn seal_inductive_borrow(
        &mut self,
        holder: PredicateHolder,
        effect: VirLoanEffect,
        binding: PredicateBinding,
    ) -> Result<(), PredicateError> {
        self.try_update(|next| {
            let head = next
                .predicates
                .inductive
                .get(&holder)
                .and_then(|p| p.construction.carrier())
                .ok_or(PredicateError::MissingHolder)?;
            let owner = head.binding.ok_or(PredicateError::MissingAuthority)?;
            if head.borrowing.is_some()
                || owner.pointer != effect.source_pointer
                || owner.permission != effect.source_permission
                || next.value(owner.permission) != Some(&AbstractValue::Permission(head.permission))
                || next.value(binding.permission)
                    != Some(&AbstractValue::Permission(loan_permission(
                        head,
                        effect.loan,
                    )))
            {
                return Err(PredicateError::MissingAuthority);
            }
            let consumed_owner = head
                .permission
                .with_availability(PermissionAvailability::Consumed);
            let consumed_loan = loan_permission(head, effect.loan)
                .with_availability(PermissionAvailability::Consumed);
            next.values
                .insert(owner.permission, AbstractValue::Permission(consumed_owner));
            next.values
                .insert(binding.permission, AbstractValue::Permission(consumed_loan));
            next.predicates
                .inductive
                .get_mut(&holder)
                .unwrap()
                .construction
                .carrier_mut()
                .unwrap()
                .borrowing = Some(ClosedBorrow { effect, binding });
            next.check_inductive_borrow(holder)?;
            Ok(())
        })
    }

    /// Recheck exact loan authority and the whole retained package in a
    /// disposable view. Removing the reservation here never grants runtime
    /// access, and the view is not returned to the instruction consumer.
    pub(super) fn check_inductive_borrow(
        &self,
        holder: PredicateHolder,
    ) -> Result<ClosedBorrow, PredicateError> {
        let parent = self
            .predicates
            .inductive
            .get(&holder)
            .ok_or(PredicateError::MissingHolder)?;
        let head = parent
            .construction
            .carrier()
            .ok_or(PredicateError::MissingAuthority)?;
        let borrowed = head.borrowing.ok_or(PredicateError::Borrowed)?;
        let loan = self
            .loan(borrowed.effect.loan)
            .ok_or(PredicateError::MissingAuthority)?;
        if borrowed.effect.kind != VirLoanKind::Mutable
            || borrowed.effect.parent.is_some()
            || head.binding
                != Some(PredicateBinding {
                    pointer: borrowed.effect.source_pointer,
                    permission: borrowed.effect.source_permission,
                })
            || ByteRange::new(
                borrowed.effect.range.start_bytes,
                borrowed.effect.range.end_bytes,
            )
            .ok()
            .map(AbstractByteRange::Exact)
                != Some(head.permission.range())
            || parent.memory.access(borrowed.effect.reference.ty) != Some(borrowed.effect.reference)
            || !matches!(parent.memory.kind(borrowed.effect.reference.ty),
                Some(VirMemoryTypeKind::Pointer { kind: crate::VirPointerKind::Reference,
                    mutability: crate::VirMutability::Mutable, pointee })
                    if head.pointer.memory_access().is_some_and(|access| access.ty == *pointee))
            || loan.activity() != LoanActivity::Active
            || loan.kind() != VirLoanKind::Mutable
            || loan.parent().is_some()
            || loan.region() != borrowed.effect.region
            || loan.provenance() != head.pointer.provenance()
            || loan.actual_range() != head.permission.range()
            || loan.authorities().len() != 1
            || !loan.has_value_authority(borrowed.binding.permission)
            || self.value(borrowed.binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
            || self.value(borrowed.binding.permission)
                != Some(&AbstractValue::Permission(
                    loan_permission(head, borrowed.effect.loan)
                        .with_availability(PermissionAvailability::Consumed),
                ))
            || self.loans.values().any(|l| {
                l.parent() == Some(borrowed.effect.loan)
                    && (l.activity() != LoanActivity::Ended || !l.authorities().is_empty())
            })
        {
            return Err(PredicateError::MissingAuthority);
        }
        let mut audit = self.clone();
        audit.loans.remove(&borrowed.effect.loan);
        audit
            .predicates
            .inductive
            .get_mut(&holder)
            .unwrap()
            .construction
            .carrier_mut()
            .unwrap()
            .borrowing = None;
        closed::check_transport(
            &audit,
            &audit.predicates.inductive[&holder],
            &mut LogicBudget::default(),
        )?;
        Ok(borrowed)
    }

    pub(in crate::verifier) fn inductive_borrow_address(
        &self,
        memory: &VirMemorySchema,
        access: VirMemoryAccess,
        binding: PredicateBinding,
    ) -> Option<AbstractPointer> {
        let (holder, parent) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .and_then(|h| h.borrowing)
                .is_some_and(|b| b.binding == binding)
        })?;
        let head = parent.construction.carrier()?;
        if &parent.memory != memory || head.pointer.memory_access() != Some(access) {
            return None;
        }
        self.check_inductive_borrow(*holder).ok()?;
        Some(head.pointer)
    }

    pub(in crate::verifier) fn end_inductive_borrow(
        &self,
        effect: VirLoanEffect,
    ) -> Option<Result<Self, PredicateError>> {
        let (&holder, _) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .and_then(|h| h.borrowing)
                .is_some_and(|b| {
                    b.effect.loan == effect.loan || b.binding.permission == effect.source_permission
                })
        })?;
        Some((|| {
            let borrowed = self.check_inductive_borrow(holder)?;
            if effect.loan != borrowed.effect.loan
                || effect.kind != borrowed.effect.kind
                || effect.region != borrowed.effect.region
                || effect.parent != borrowed.effect.parent
                || effect.range != borrowed.effect.range
                || effect.reference != borrowed.effect.reference
                || effect.source_pointer != borrowed.binding.pointer
                || effect.source_permission != borrowed.binding.permission
            {
                return Err(PredicateError::InvalidBinding);
            }
            let mut next = self.clone();
            let loan = next.loan_mut(effect.loan).unwrap();
            loan.remove_authority(borrowed.binding.permission);
            loan.set_activity(LoanActivity::Ended);
            next.predicates
                .inductive
                .get_mut(&holder)
                .unwrap()
                .construction
                .carrier_mut()
                .unwrap()
                .borrowing = None;
            closed::check_transport(
                &next,
                &next.predicates.inductive[&holder],
                &mut LogicBudget::default(),
            )?;
            Ok(next)
        })())
    }
}

pub(super) fn loan_permission(head: &step::HeadCarrier, loan: VirLoanId) -> AbstractPermission {
    AbstractPermission::new(
        head.pointer.provenance(),
        head.permission.range(),
        AccessPermission::Write,
        FreeCapability::No,
    )
    .with_authority(PermissionAuthority::Loan(loan))
}

#[cfg(test)]
mod tests;

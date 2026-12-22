//! A read-only cut in a sealed, finite, single-tail segment. The existential
//! prefix and suffix are a decomposition of ONE package, not two extra owners.
//! At entry the prefix is empty. At a non-end cut only the initialized suffix
//! head is observable. Loading its recursive field extends the prefix by one
//! constructor. Either exit forgets the cut, retaining the unchanged package.
use super::super::address_contents::StoredAddress;
use super::*;
use crate::predicate_logic::auxiliary::induction::segment_shape;
use crate::{VirBlockId, VirLoanId};

struct Segment<'a> {
    record: &'a InductiveInstance,
    head: &'a step::HeadCarrier,
    end: AbstractPointer,
    link: ByteRange,
    cell: VirMemoryAccess,
    access: VirMemoryAccess,
}

impl ResourceState {
    fn sealed_segment(&self, budget: &mut LogicBudget) -> Option<Segment<'_>> {
        if self.predicates.inductive.len() != 1 || !self.predicates.sealed_inductive.is_empty() {
            return None;
        }
        let record = self.predicates.inductive.values().next()?;
        let instance::Construction::Opaque(head) = &record.construction else {
            return None;
        };
        if head.storage.is_some() || head.borrowing.is_some() || head.binding.is_none() {
            return None;
        }
        closed::check(self, record, budget).ok()?;
        let definition = &record.definition.body;
        let segment = segment_shape(definition)?;
        let shape = definition
            .validate(
                &crate::vir::inductive_schema::Schema(&record.memory),
                budget,
            )
            .ok()?;
        let BranchValue::Address { value: end, .. } =
            witness::value(record.arguments.get(segment.end)?, budget).ok()?
        else {
            return None;
        };
        let (ty, link, cell) = Observations {
            retired_back_link: None,
            state: self,
            memory: &record.memory,
            shape: &shape,
            head: None,
        }
        .address_cell(segment.field)
        .ok()?;
        (ty == segment.ty && shape.pointee == ty).then_some(Segment {
            record,
            head,
            end,
            link,
            cell,
            access: ty,
        })
    }

    pub(in crate::verifier) fn segment_cut(
        &self,
        header: VirBlockId,
        loan: VirLoanId,
        cursor: VirValueId,
        stop: VirValueId,
    ) -> Option<AbstractPointer> {
        let segment = self.sealed_segment(&mut LogicBudget::default())?;
        let AbstractValue::Pointer(start) = self.value(cursor)? else {
            return None;
        };
        let AbstractValue::Pointer(end) = self.value(stop)? else {
            return None;
        };
        if segment.head.binding?.pointer == cursor
            || start.provenance() != segment.head.pointer.provenance()
            || start.offset_bytes() != U64Interval::exact(0)
            || self.observed_address_equality(*end, segment.end) != Some(true)
            || !self.loans.is_empty()
        {
            return None;
        }
        let origin = AddressOrigin::SegmentCut {
            header,
            instance: segment.record.id.0,
            loan,
            successor: false,
        };
        Some(
            StoredAddress::Symbolic(origin)
                .pointer()
                .with_memory_access(Some(segment.access)),
        )
    }

    pub(in crate::verifier) fn segment_advanced(
        &self,
        cursor: VirValueId,
        cut: AbstractPointer,
    ) -> bool {
        let Some(AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            successor: false,
        }) = cut.address_origin
        else {
            return false;
        };
        let Some(AbstractValue::Pointer(next)) = self.value(cursor) else {
            return false;
        };
        let Some(segment) = self.sealed_segment(&mut LogicBudget::default()) else {
            return false;
        };
        let AbstractAllocationId::External(parent) = segment.head.allocation else {
            return false;
        };
        let view = AbstractAllocationId::InductiveLoan { parent, loan };
        segment.record.id.0 == instance
            && self.allocation(view).is_none()
            && next.has_address_identity()
            && next.address_origin
                == Some(AddressOrigin::SegmentCut {
                    header,
                    instance,
                    loan,
                    successor: true,
                })
            && self.loan(loan).is_some_and(|l| {
                l.provenance() == AbstractProvenance::Known(view)
                    && l.activity() == LoanActivity::Ended
                    && l.authorities().is_empty()
            })
    }

    pub(super) fn prepare_cursor_view(
        &self,
        memory: &VirMemorySchema,
        effect: crate::VirLoanEffect,
        access: VirMemoryAccess,
        source: AbstractPointer,
        budget: &mut LogicBudget,
    ) -> Option<(Self, AbstractPointer)> {
        let AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            successor: false,
        } = source.address_origin?
        else {
            return None;
        };
        let segment = self.sealed_segment(budget)?;
        let AbstractAllocationId::External(parent) = segment.head.allocation else {
            return None;
        };
        let id = AbstractAllocationId::InductiveLoan { parent, loan };
        let layout = memory.layout(access.layout)?;
        if !source.has_address_identity()
            || segment.record.id.0 != instance
            || segment.head.binding?.permission != effect.source_permission
            || memory != &segment.record.memory
            || access != segment.access
            || loan != effect.loan
            || effect.parent.is_some()
            || effect.range.start_bytes != 0
            || effect.range.end_bytes < layout.size_bytes
            || self.allocation(id).is_some()
            || self.observed_address_equality(source, segment.end) != Some(false)
        {
            return None;
        }
        let next = AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            successor: true,
        };
        let view = segment.view(id, next, self.next_predicate_scope, budget)?;
        let pointer = AbstractPointer::new(
            AbstractProvenance::Known(id),
            U64Interval::exact(0),
            view.alignment(),
        )
        .with_memory_access(Some(access));
        let mut output = self.clone();
        output.next_predicate_scope = output.next_predicate_scope.checked_add(1)?;
        output.define_allocation(id, view).ok()?;
        Some((output, pointer))
    }
}

impl Segment<'_> {
    fn view(
        &self,
        id: AbstractAllocationId,
        next: AddressOrigin,
        epoch: u64,
        budget: &mut LogicBudget,
    ) -> Option<AbstractAllocation> {
        let memory = &self.record.memory;
        let access = self.access;
        let layout = memory.layout(access.layout)?;
        let mut view = AbstractAllocation::new_local(layout.size_bytes, layout.alignment).ok()?;
        let bytes = ByteRange::new(0, layout.size_bytes).ok()?;
        view.mark_initialized(bytes).ok()?;
        view.mark_valid(bytes).ok()?;
        // Restrict observations to the same flat scalar/raw profile used for
        // checked child views. Only the typed recursive cell names a new cut.
        if !contents::capture(&mut view, memory, access, id, epoch, budget).ok()? {
            return None;
        }
        view.record_address_content(
            self.link,
            self.cell,
            StoredAddress::Symbolic(next).pointer(),
        );
        if view.address_content(self.link, self.cell)?.address_origin != Some(next) {
            return None;
        }
        Some(view)
    }
}

impl ResourceState {
    pub(super) fn finish_cursor_view(&mut self, loan: VirLoanId) -> Result<(), PredicateError> {
        let Some(active) = self.loan(loan) else {
            if self.allocations.keys().any(
                |id| matches!(id,AbstractAllocationId::InductiveLoan{loan:site,..} if *site==loan),
            ) {
                return Err(PredicateError::Borrowed);
            }
            return Ok(());
        };
        let AbstractProvenance::Known(
            id @ AbstractAllocationId::InductiveLoan { parent, loan: site },
        ) = active.provenance()
        else {
            return Ok(());
        };
        let invalid = PredicateError::Borrowed;
        let mut budget = LogicBudget::default();
        let segment = self.sealed_segment(&mut budget).ok_or(invalid)?;
        let origin = self
            .allocation(id)
            .and_then(|a| a.address_content(segment.link, segment.cell))
            .and_then(|p| p.address_origin)
            .ok_or(invalid)?;
        let AddressOrigin::SegmentCut {
            instance,
            loan: reserved,
            successor: true,
            ..
        } = origin
        else {
            return Err(invalid);
        };
        // The single loan is the only capture in this induction step. Rebuild
        // the full entry snapshot before discarding the ephemeral allocation.
        let epoch = self.next_predicate_scope.checked_sub(1).ok_or(invalid)?;
        let original = segment
            .view(id, origin, epoch, &mut budget)
            .ok_or(invalid)?;
        if site != loan
            || active.activity() != LoanActivity::Ended
            || !active.authorities().is_empty()
            || segment.head.allocation != AbstractAllocationId::External(parent)
            || instance != segment.record.id.0
            || reserved != loan
            || self.allocation(id) != Some(&original)
        {
            return Err(invalid);
        }
        self.allocations.remove(&id);
        Ok(())
    }
}

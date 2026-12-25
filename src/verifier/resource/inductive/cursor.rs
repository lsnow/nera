//! A restoring cut in a sealed segment or a shared branching path. The existential
//! prefix and suffix are a decomposition of ONE package, not two extra owners.
//! A window extends only through a live, unchanged predecessor's recursive
//! field and a proved Step guard. Each view owes its full, original snapshot;
//! even a changed link must not select the snapshot used to close that view.
use super::super::address_contents::StoredAddress;
use super::*;
use crate::predicate_logic::auxiliary::induction::traversal_shape;
use crate::{VirBlockId, VirLoanId};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::verifier::resource) struct CursorReservation {
    header: VirBlockId,
    instance: u64,
    anchor: VirLoanId,
    site: VirLoanId,
    region: crate::VirBorrowRegionId,
    depth: u32,
    epoch: u64,
    kind: crate::VirLoanKind,
}

impl CursorReservation {
    fn matches(self, site: VirLoanId, loan: &AbstractLoan) -> bool {
        site == self.site
            && (self.depth == 0) == (site == self.anchor)
            && loan.parent().is_none()
            && loan.kind() == self.kind
            && loan.region() == self.region
    }

    fn coordinate(self, depth: u32) -> AddressOrigin {
        AddressOrigin::SegmentCut {
            header: self.header,
            instance: self.instance,
            loan: self.anchor,
            depth,
        }
    }
}

struct Segment<'a> {
    record: &'a InductiveInstance,
    head: &'a step::HeadCarrier,
    end: AbstractPointer,
    links: Vec<(u32, ByteRange, VirMemoryAccess)>,
    access: VirMemoryAccess,
    back: Option<BackLink>,
}

struct BackLink {
    range: ByteRange,
    cell: VirMemoryAccess,
    before: AbstractPointer,
    last: Option<AbstractPointer>,
}

impl ResourceState {
    // Effect projection only. With an empty prefix the leftmost view can be
    // the physical input head. Later views are strictly below that head.
    pub(in crate::verifier) fn possible_cursor_head(
        &self,
        pointer: AbstractPointer,
    ) -> Option<AbstractPointer> {
        let AbstractProvenance::Known(id @ AbstractAllocationId::InductiveLoan { parent, .. }) =
            pointer.provenance()
        else {
            return None;
        };
        let slot = self.allocation(id)?.cursor.as_deref()?;
        let record = self.predicates.inductive.values().next()?;
        let head = record.construction.carrier()?;
        (slot.depth == 0
            && slot.instance == record.id.0
            && head.allocation == AbstractAllocationId::External(parent))
        .then_some(head.pointer)
    }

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
        closed::check_ledger(self, record, budget).ok()?;
        let definition = &record.definition.body;
        let positions = definition
            .validate_positions(
                &crate::vir::inductive_schema::Schema(&record.memory),
                budget,
                false,
            )
            .ok()?;
        let shape = positions.first()?;
        // An arbitrary cut is either Base or Step. Every possible Step
        // preserves the same end, and supplies the *current* root as prior
        // at every strict child. No sibling or last-coordinate equality.
        let (end_slot, before_slot, back_field, last_slot) = if positions.len() == 1 {
            let segment = traversal_shape(definition)?;
            if segment.field != shape.child_field || segment.ty != shape.pointee {
                return None;
            }
            (
                segment.end,
                segment.before,
                segment.back_field,
                segment.last,
            )
        } else {
            use InductiveTerm::{Field, Parameter};
            let [relation] = definition.step.relations.as_slice() else {
                return None;
            };
            let field = match (&relation.left, &relation.right) {
                (Field { root: 0, field }, Parameter(2))
                | (Parameter(2), Field { root: 0, field })
                    if relation.equal =>
                {
                    *field
                }
                _ => return None,
            };
            if shape.root != 0
                || shape.endpoint != Parameter(1)
                || definition.parameters.len() != 3
                || definition
                    .parameters
                    .iter()
                    .any(|p| p.ty != LogicType::Address(shape.pointee))
                || positions.iter().any(|s| s.child_field == field)
                || !definition
                    .step
                    .children
                    .iter()
                    .all(|args| matches!(args.as_slice(), [_, Parameter(1), Parameter(0)]))
            {
                return None;
            }
            (1, Some(2), Some(field), None)
        };
        let BranchValue::Address { value: end, .. } =
            witness::value(record.arguments.get(end_slot)?, budget).ok()?
        else {
            return None;
        };
        let observations = Observations {
            retired_back_link: None,
            state: self,
            memory: &record.memory,
            shape,
            head: None,
        };
        let ty = shape.pointee;
        let mut links = Vec::new();
        for position in &positions {
            let (target, range, cell) = observations.address_cell(position.child_field).ok()?;
            if target != ty {
                return None;
            }
            links.push((position.child_field, range, cell));
        }
        let back = if let Some(before) = before_slot {
            let (pointee, range, cell) = observations.address_cell(back_field?).ok()?;
            let mut address =
                |index: usize| match witness::value(record.arguments.get(index)?, budget).ok()? {
                    BranchValue::Address { value, .. } => Some(value),
                    _ => None,
                };
            if pointee != ty {
                return None;
            }
            Some(BackLink {
                range,
                cell,
                before: address(before)?,
                last: match last_slot {
                    Some(index) => Some(address(index)?),
                    None => None,
                },
            })
        } else {
            None
        };
        Some(Segment {
            record,
            head,
            end,
            links,
            access: ty,
            back,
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
            depth: 0,
        };
        Some(
            StoredAddress::Symbolic(origin)
                .pointer()
                .with_memory_access(Some(segment.access)),
        )
    }

    // Establish the second coordinate only at the original segment start.
    // The step case is checked on every backedge, not by looking at names.
    pub(in crate::verifier) fn segment_prior(
        &self,
        cut: AbstractPointer,
        prior: VirValueId,
    ) -> Option<AbstractPointer> {
        let AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            depth: 0,
        } = cut.address_origin?
        else {
            return None;
        };
        let segment = self.sealed_segment(&mut LogicBudget::default())?;
        let AbstractValue::Pointer(actual) = self.value(prior)? else {
            return None;
        };
        if instance != segment.record.id.0
            || self.observed_address_equality(*actual, segment.back?.before) != Some(true)
        {
            return None;
        }
        Some(
            StoredAddress::Symbolic(AddressOrigin::SegmentPrior {
                header,
                instance,
                loan,
            })
            .pointer()
            .with_memory_access(Some(segment.access)),
        )
    }

    // At Step -> Base the child equation equates this cut to the frozen
    // last coordinate. A successor label alone is not a proof of Base.
    pub(in crate::verifier) fn cursor_last_matches(
        &self,
        cut: AbstractPointer,
        other: AbstractPointer,
    ) -> Option<bool> {
        let AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            depth,
        } = cut.address_origin?
        else {
            return None;
        };
        let segment = self.sealed_segment(&mut LogicBudget::default())?;
        let successor = StoredAddress::Symbolic(AddressOrigin::SegmentCut {
            header,
            instance,
            loan,
            depth: depth.checked_add(1)?,
        })
        .pointer();
        if !cut.has_address_identity()
            || instance != segment.record.id.0
            || self.observed_address_equality(successor, segment.end) != Some(true)
        {
            return None;
        }
        self.observed_address_equality(segment.back?.last?, other)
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
            depth: 0,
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
            && self.allocations.values().all(|a| a.cursor.is_none())
            && next.has_address_identity()
            && segment.links.iter().any(|&(field, _, _)| {
                next.address_origin == Some(segment.successor(header, instance, loan, 0, field))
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
            depth,
        } = source.address_origin?
        else {
            return None;
        };
        let segment = self.sealed_segment(budget)?;
        let AbstractAllocationId::External(parent) = segment.head.allocation else {
            return None;
        };
        let id = AbstractAllocationId::InductiveLoan {
            parent,
            loan: effect.loan,
        };
        let layout = memory.layout(access.layout)?;
        if !source.has_address_identity()
            || (segment.links.len() > 1
                && (depth != 0 || effect.kind != crate::VirLoanKind::Shared))
            || segment.record.id.0 != instance
            || segment.head.binding?.permission != effect.source_permission
            || memory != &segment.record.memory
            || access != segment.access
            || (depth == 0) != (loan == effect.loan)
            || effect.parent.is_some()
            || effect.range.start_bytes != 0
            || effect.range.end_bytes < layout.size_bytes
            || self.allocation(id).is_some()
            || self.observed_address_equality(source, segment.end) != Some(false)
        {
            return None;
        }
        let slot = CursorReservation {
            header,
            instance,
            anchor: loan,
            site: effect.loan,
            region: effect.region,
            depth,
            epoch: self.next_predicate_scope,
            kind: effect.kind,
        };
        segment.check_prefix(self, slot, budget)?;
        let view = segment.view(id, slot, budget)?;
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
    fn successor(
        &self,
        header: VirBlockId,
        instance: u64,
        loan: VirLoanId,
        depth: u32,
        field: u32,
    ) -> AddressOrigin {
        if self.links.len() > 1 {
            AddressOrigin::PositionChild {
                header,
                instance,
                loan,
                field,
            }
        } else {
            AddressOrigin::SegmentCut {
                header,
                instance,
                loan,
                depth: depth + 1,
            }
        }
    }

    // A window can only grow at its right edge. A second borrow of the same
    // depth, a gap, or a link modified before its child is reserved fails.
    // Distinctness follows by Step separation, never by comparing addresses.
    fn check_prefix(
        &self,
        state: &ResourceState,
        slot: CursorReservation,
        budget: &mut LogicBudget,
    ) -> Option<()> {
        let mut depths = BTreeSet::new();
        for (&id, allocation) in state.allocations() {
            budget.charge(1).ok()?;
            let Some(active) = allocation.cursor.as_deref() else {
                continue;
            };
            let AbstractAllocationId::InductiveLoan { parent, loan } = id else {
                return None;
            };
            let reserved = state.loan(loan)?;
            let AbstractLoanAuthority::Value(key) = *reserved.authorities().first()? else {
                return None;
            };
            let AbstractValue::Permission(permit) = state.value(key)? else {
                return None;
            };
            if self.head.allocation != AbstractAllocationId::External(parent)
                || active.coordinate(0) != slot.coordinate(0)
                || !active.matches(loan, reserved)
                || active.depth >= slot.depth
                || !depths.insert(active.depth)
                || active.epoch >= slot.epoch
                || reserved.provenance() != AbstractProvenance::Known(id)
                || reserved.activity() != LoanActivity::Active
                || reserved.authorities().len() != 1
                || permit.authority() != PermissionAuthority::Loan(loan)
                || permit.availability() != PermissionAvailability::Available
                || permit.provenance() != reserved.provenance()
                || allocation != &self.view(id, *active, budget)?
            {
                return None;
            }
        }
        (depths.len() == slot.depth as usize).then_some(())
    }

    fn view(
        &self,
        id: AbstractAllocationId,
        slot: CursorReservation,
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
        if !contents::capture(&mut view, memory, access, id, slot.epoch, budget).ok()? {
            return None;
        }
        view.cursor = Some(Box::new(slot));
        slot.depth.checked_add(1)?;
        if let Some(back) = &self.back {
            let prior = match slot.depth.checked_sub(1) {
                Some(previous) => slot.coordinate(previous),
                None => AddressOrigin::SegmentPrior {
                    header: slot.header,
                    instance: slot.instance,
                    loan: slot.anchor,
                },
            };
            view.record_address_content(
                back.range,
                back.cell,
                StoredAddress::Symbolic(prior).pointer(),
            );
            if view.address_content(back.range, back.cell)?.address_origin != Some(prior) {
                return None;
            }
        }
        for &(field, range, cell) in &self.links {
            let next = self.successor(slot.header, slot.instance, slot.anchor, slot.depth, field);
            view.record_address_content(range, cell, StoredAddress::Symbolic(next).pointer());
            if view.address_content(range, cell)?.address_origin != Some(next) {
                return None;
            }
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
        let actual = self.allocation(id).ok_or(invalid)?;
        let slot = *actual.cursor.as_deref().ok_or(invalid)?;
        let original = segment.view(id, slot, &mut budget).ok_or(invalid)?;
        if site != loan
            || active.activity() != LoanActivity::Ended
            || !active.authorities().is_empty()
            || segment.head.allocation != AbstractAllocationId::External(parent)
            || slot.instance != segment.record.id.0
            || slot.epoch >= self.next_predicate_scope
            || !slot.matches(loan, active)
            || !contents::restored(actual, &original, slot.kind == crate::VirLoanKind::Mutable)
        {
            return Err(invalid);
        }
        self.allocations.remove(&id);
        Ok(())
    }
}

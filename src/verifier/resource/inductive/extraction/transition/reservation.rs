//! The closed records removed from the ledger at the call, through Base.
//! They cannot be opened by holder or SSA while the result is pending.
//! Only the returned carrier has a usable SSA token, even on a miss.
use super::super::super::step::HeadCarrier;
use super::*;

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) struct Reservation {
    records: Vec<InductiveInstance>,
    delivery: Delivery,
}

impl Reservation {
    pub(super) fn new(records: Vec<InductiveInstance>, delivery: Delivery) -> Self {
        Self { records, delivery }
    }

    pub(super) fn envelope(&self) -> Option<Option<usize>> {
        self.delivery.envelope(self.records.len().checked_sub(1)?)
    }

    pub(super) fn memory(&self) -> Option<&VirMemorySchema> {
        Some(&self.records.first()?.memory)
    }

    pub(super) fn carriers(&self) -> Option<(&HeadCarrier, &HeadCarrier)> {
        let head = self.records.first()?.construction.step()?;
        let result = self
            .records
            .get(self.envelope()?.unwrap_or(0))?
            .construction
            .step()?;
        Some((&head.carrier, &result.carrier))
    }

    // Check the unique live carrier at this instruction, not just the pair
    // that the continuation is predicted to have after block projection.
    pub(super) fn live(&self, state: &ResourceState) -> Option<VirValueId> {
        let (_, returned) = self.carriers()?;
        let mut domain = BTreeSet::new();
        let (base, steps) = self.records.split_last()?;
        if base.branch() != Some(BranchId::Base) || !state.loans.is_empty() {
            return None;
        }
        let mut parent = None;
        for (node, next) in steps.iter().zip(&self.records[1..]) {
            let s = node.construction.step()?;
            if !node.folded
                || node.stale
                || s.attached_to != parent
                || s.binding.is_some() != parent.is_none()
                || s.tail != next.id
                || node.id.0 >= state.next_predicate_scope
                || s.permission.availability() != PermissionAvailability::Available
                || s.permission.provenance() != AbstractProvenance::Known(s.allocation)
                || !domain.insert(s.allocation)
            {
                return None;
            }
            parent = Some(node.id);
        }
        let mut found = None;
        for (&id, value) in state.values() {
            if let AbstractValue::Permission(token) = value
                && token.availability() != PermissionAvailability::Consumed
                && let AbstractProvenance::Known(a) = token.provenance()
                && domain.contains(&a)
            {
                if *token != returned.permission || found.is_some() {
                    return None;
                }
                found = Some(id);
            }
        }
        found
    }

    pub(in crate::verifier::resource::inductive::extraction) fn matches_call(
        &self,
        holder: PredicateHolder,
        before: &ResourceState,
        input: PredicateBinding,
        after: &ResourceState,
        answer: PredicateBinding,
        returned: usize,
    ) -> Option<()> {
        let (head, carrier) = self.carriers()?;
        let (root, rest) = self.records.split_first()?;
        let old = &before.predicates;
        let frame = &after.predicates;
        if old.extraction.is_some()
            || !before.loans.is_empty()
            || before.next_predicate_scope != after.next_predicate_scope
            || old.inductive.get(&holder)? != root
            || frame.inductive.contains_key(&holder)
            || frame.inductive.len() + 1 != old.inductive.len()
            || frame
                .inductive
                .iter()
                .any(|(h, n)| old.inductive.get(h) != Some(n))
            || frame.sealed_inductive.len() + rest.len() != old.sealed_inductive.len()
            || frame
                .sealed_inductive
                .iter()
                .any(|(id, n)| old.sealed_inductive.get(id) != Some(n))
            || rest.iter().any(|n| {
                old.sealed_inductive.get(&n.id) != Some(n)
                    || frame.sealed_inductive.contains_key(&n.id)
            })
            || frame.finite != old.finite
            || frame.compositions != old.compositions
            || head.binding != Some(input)
            || self.envelope()?.unwrap_or(0) != returned
            || before.value(input.pointer)? != &AbstractValue::Pointer(head.pointer)
            || before.value(input.permission)?
                != &AbstractValue::Permission(
                    head.permission
                        .with_availability(PermissionAvailability::Consumed),
                )
            || before.value(answer.pointer).is_some()
            || before.value(answer.permission).is_some()
            || before.values().len().checked_add(2)? != after.values().len()
            || before
                .values()
                .iter()
                .any(|(&id, v)| after.value(id) != Some(v))
            || after.value(answer.pointer)? != &AbstractValue::Pointer(carrier.pointer)
            || self.live(after)? != answer.permission
        {
            return None;
        }
        Some(())
    }

    // Check the visible product against the withdrawn originals. This is
    // read-only both on a frozen continuation and after real elimination.
    // Neither a matching allocation set nor a matching root value suffices.
    pub(super) fn exposes(
        &self,
        state: &ResourceState,
        holder: PredicateHolder,
        sites: &OutputSites,
    ) -> Option<()> {
        let (_, steps) = self.records.split_last()?;
        let visible = exposure::Exposure::read(state, sites.root, sites.removed)?;
        if let Some(Obligation::Detached(h, _)) = state.predicates.extraction
            && h.0 != crate::vir::inductive_interface::result_receipt_holder(holder.0)
        {
            return None;
        }
        (visible.holder == holder && visible.recover(steps)? == self.delivery).then_some(())
    }

    pub(super) fn install(
        &self,
        out: &mut ResourceState,
        holder: PredicateHolder,
        sites: &OutputSites,
        budget: &mut LogicBudget,
    ) -> Option<()> {
        let (terminal, steps) = self.records.split_last()?;
        let refs: Vec<_> = steps.iter().collect();
        let original = product::Product {
            spine: &refs,
            separate: None,
            scope: out.next_predicate_scope,
            terminal,
        };
        let detached = sites.removed.map(|binding| {
            (
                PredicateHolder(crate::vir::inductive_interface::result_receipt_holder(
                    holder.0,
                )),
                binding,
            )
        });
        original
            .install(out, self.delivery, (holder, sites.root), detached, budget)
            .ok()?;
        if let Some((h, _)) = detached {
            let id = out.inductive_predicate_instance(h)?.id;
            out.predicates.extraction = Some(Obligation::Detached(h, id));
        }
        self.exposes(out, holder, sites)
    }
}

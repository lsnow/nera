//! A pending result is not a second copy of the chain. Until the mandatory
//! elimination only the verified prefix may forward and discriminate it.
use super::*;
use crate::verifier::summary::ExtractionSummary;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::verifier::resource) enum Obligation {
    // Each path owns its own progress through the immutable instruction plan.
    Pending(Arc<Pending>, usize),
    // Discharged by a proved free or a fresh insertion of this exact owner.
    Detached(PredicateHolder, InductiveInstanceId),
}
#[derive(Debug, PartialEq, Eq)]
pub(in crate::verifier::resource) struct Pending {
    holder: PredicateHolder,
    comparison: (VirLocation, bool),
    elimination: transition::Elimination,
    // A private expected post-state in the actual elimination coordinates.
    // It has no pending state of its own. Never install its SSA or heap.
    expected: ResourceState,
    projected_frame: PredicateLedger,
    scope: u64,
}

pub(in crate::verifier) struct Call {
    pub state: ResourceState,
    pub before: ResourceState,
    pub evidence: usize,
}

pub(in crate::verifier) fn begin(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    site: VirLocation,
    arguments: &[VirValueId],
    interface: &ExtractionSummary,
    limit: usize,
) -> Result<Vec<Call>, Error> {
    // Select only by the actual moved pointer/permission pair. Neither
    // holder order nor the selector address identifies the input package.
    // The physical transition independently rereads the actual site.
    let [pointer, permission, _] = arguments else {
        return Err(Error::Profile);
    };
    let binding = PredicateBinding {
        pointer: *pointer,
        permission: *permission,
    };
    let mut eligible = input.predicates.inductive.iter().filter(|(_, r)| {
        r.construction
            .step()
            .is_some_and(|h| h.binding == Some(binding))
    });
    let (&holder, root) = eligible.next().ok_or(Error::Profile)?;
    if eligible.next().is_some() {
        return Err(Error::Profile);
    }
    if root.declaration() != interface.predicate {
        return Err(Error::Profile);
    }
    let removed = PredicateHolder(crate::vir::inductive_interface::result_receipt_holder(
        holder.0,
    ));
    let transfers = transition::transfer_with(
        input,
        unit,
        site,
        holder,
        root.id,
        removed,
        &mut LogicBudget::default(),
        Some(limit),
        |f, _, budget| {
            interface
                .plan
                .bind(f, &interface.exits, &interface.effects, budget)?;
            Ok(interface.plan.clone())
        },
    )?;
    transfers
        .into_iter()
        .map(|mut t| {
            let evidence = crate::predicate_logic::delivery::cover::select(
                interface.exits.iter().map(|e| e.0),
                t.case,
            )
            .ok_or(Error::Profile)?;
            let head = root.construction.step().ok_or(Error::Profile)?;
            let mut before = input.clone();
            *before
                .value_mut(head.binding.ok_or(Error::Profile)?.permission)
                .ok_or(Error::Profile)? = AbstractValue::Permission(head.permission);
            if let Some(h) = t.detached {
                t.state.predicates.extraction =
                    Some(Obligation::Detached(h, t.state.predicates.inductive[&h].id));
            }
            t.suspended.predicates.extraction = Some(Obligation::Pending(
                Arc::new(Pending {
                    holder,
                    comparison: t.comparison,
                    elimination: t.elimination,
                    expected: t.state,
                    projected_frame: t.projected_frame,
                    scope: input.next_predicate_scope,
                }),
                0,
            ));
            Ok(Call {
                state: t.suspended,
                before,
                evidence,
            })
        })
        .collect()
}

impl ResourceState {
    // Normally the holder check covers a detached result. Losing that
    // holder (or replacing it with another generation) is not a discharge.
    pub(in crate::verifier) fn unaccounted_result(&self) -> Option<PredicateHolder> {
        match &self.predicates.extraction {
            Some(Obligation::Detached(h, id)) => self
                .inductive_predicate_instance(*h)
                .is_none_or(|r| r.id != *id)
                .then_some(*h),
            _ => self.pending_result(),
        }
    }
    pub(super) fn delivery_continuation(&self, holder: PredicateHolder) -> Option<&Self> {
        let Some(Obligation::Pending(p, 0)) = &self.predicates.extraction else {
            return None;
        };
        (p.holder == holder
            && p.scope == self.next_predicate_scope
            && self.allocations == p.expected.allocations)
            .then_some(&p.expected)
    }
    pub(in crate::verifier) fn pending_result(&self) -> Option<PredicateHolder> {
        match &self.predicates.extraction {
            Some(Obligation::Pending(p, _)) => Some(p.holder),
            _ => None,
        }
    }
    // Matching a prefix instruction permits its ordinary transfer, never
    // installation of a value or permission from the look-ahead state.
    pub(in crate::verifier) fn advance_result(&mut self, site: VirLocation, op: &I) -> bool {
        let Some(Obligation::Pending(p, next)) = &mut self.predicates.extraction else {
            return false;
        };
        let Some((at, expected)) = p.elimination.prefix().get(*next) else {
            return false;
        };
        if *at != site || expected != op {
            return false;
        }
        *next += 1;
        true
    }
    pub(in crate::verifier) fn extraction_comparison(&self, site: VirLocation) -> Option<bool> {
        let Some(Obligation::Pending(p, _)) = &self.predicates.extraction else {
            return None;
        };
        (p.comparison.0 == site).then_some(p.comparison.1)
    }
    pub(in crate::verifier) fn unpack_result(&self, site: VirLocation, op: &I) -> Option<Self> {
        let Some(Obligation::Pending(p, next)) = &self.predicates.extraction else {
            return None;
        };
        if *next != p.elimination.prefix().len()
            || self.allocations != p.expected.allocations
            || !self.loans.is_empty()
            || self.next_predicate_scope != p.scope
        {
            return None;
        }
        let mut out = self.clone();
        out.predicates.extraction = None;
        if out.predicates != p.projected_frame {
            return None;
        }
        let mut out = p
            .elimination
            .consume(out, site, op, &p.expected, p.holder)?;
        out.next_predicate_scope = p.expected.next_predicate_scope;
        out.predicates = p.expected.predicates.clone();
        let mut budget = LogicBudget::default();
        closed::check(&out, out.predicates.inductive.get(&p.holder)?, &mut budget).ok()?;
        if let Some(Obligation::Detached(holder, _)) = out.predicates.extraction {
            relink::check_detached_frame(&out, holder, &mut budget).ok()?;
        }
        Some(out)
    }
    /// Only the implicit output receipt. Ordinary source openings still need
    /// an explicit finish, and a missing free never removes this obligation.
    pub(in crate::verifier) fn release_result(
        &self,
        memory: &VirMemorySchema,
        permission: VirValueId,
    ) -> Option<(PredicateHolder, Result<Self, PredicateError>)> {
        let Some(Obligation::Detached(holder, instance)) = self.predicates.extraction else {
            return None;
        };
        let r = self.inductive_predicate_instance(holder)?;
        if r.id != instance || r.construction.step()?.binding?.permission != permission {
            return None;
        }
        let effect = StepEffect::Finish {
            holder,
            instance,
            opening: r.opening.as_ref()?.id,
            tail: TailDisposition::Finished,
        };
        let result = transfer_step(self, memory, &r.definition, r.definition.module, &effect)
            .map(|mut out| {
                out.predicates.extraction = None;
                out
            })
            .map_err(Into::into);
        Some((holder, result))
    }
}

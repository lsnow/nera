//! A pending result is not a second copy of the chain. Until the mandatory
//! elimination it is inaccessible except for the verified discriminator.
use super::*;
use crate::verifier::summary::ExtractionSummary;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::verifier::resource) enum Obligation {
    Pending(Arc<Pending>),
    // Discharged by a proved free or a fresh insertion of this exact owner.
    Detached(PredicateHolder, InductiveInstanceId),
}
#[derive(Debug, PartialEq, Eq)]
pub(in crate::verifier::resource) struct Pending {
    holder: PredicateHolder,
    comparison: (VirLocation, bool),
    sites: OutputSites,
    // A private expected post-state in the actual elimination coordinates.
    // It has no pending state of its own. Never install its SSA or heap.
    expected: ResourceState,
    projected_frame: PredicateLedger,
    scope: u64,
}

pub(in crate::verifier) struct Call {
    pub state: ResourceState,
    pub before: ResourceState,
    pub members: Vec<AbstractPointer>,
    pub item: Option<AbstractPointer>,
    pub evidence: usize,
}

pub(in crate::verifier) fn begin(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    site: VirLocation,
    arguments: &[VirValueId],
    interface: &ExtractionSummary,
) -> Result<Call, Error> {
    // Select only by the actual moved pointer/permission pair. Neither
    // holder order nor the selector address identifies the input package.
    // transfer_segment_extraction independently rereads the actual site.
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
    let mut t = transfer_segment_extraction(
        input,
        unit,
        site,
        holder,
        root.id,
        removed,
        &mut LogicBudget::default(),
    )?;
    if interface.effects != t.effects {
        return Err(Error::Profile);
    }
    let evidence = interface
        .exits
        .iter()
        .position(|e| e.0 == t.case)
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
    t.suspended.predicates.extraction = Some(Obligation::Pending(Arc::new(Pending {
        holder,
        comparison: t.comparison,
        sites: t.sites,
        expected: t.state,
        projected_frame: t.projected_frame,
        scope: input.next_predicate_scope,
    })));
    Ok(Call {
        state: t.suspended,
        before,
        members: t.members,
        item: None,
        evidence,
    })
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
    pub(in crate::verifier) fn pending_result(&self) -> Option<PredicateHolder> {
        match &self.predicates.extraction {
            Some(Obligation::Pending(p)) => Some(p.holder),
            _ => None,
        }
    }
    pub(in crate::verifier) fn extraction_comparison(&self, site: VirLocation) -> Option<bool> {
        let Some(Obligation::Pending(p)) = &self.predicates.extraction else {
            return None;
        };
        (p.comparison.0 == site).then_some(p.comparison.1)
    }
    pub(in crate::verifier) fn unpack_result(&self, site: VirLocation, op: &I) -> Option<Self> {
        let Some(Obligation::Pending(p)) = &self.predicates.extraction else {
            return None;
        };
        if p.sites.location != site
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
        let root = p.sites.root;
        let a = p.expected.value(root.pointer)?;
        if out.value(root.pointer) != Some(a) {
            return None;
        }
        let AbstractValue::Permission(reserved) = *p.expected.value(root.permission)? else {
            return None;
        };
        if reserved.availability() != PermissionAvailability::Consumed {
            return None;
        }
        match (op, p.sites.removed) {
            (
                I::PermissionDetach {
                    parent,
                    pointer,
                    result,
                },
                Some(x),
            ) if *parent == x.permission
                && *pointer == root.pointer
                && result.id == root.permission =>
            {
                if out.value(x.pointer)? != p.expected.value(x.pointer)?
                    || out.value(x.permission)? != p.expected.value(x.permission)?
                {
                    return None;
                }
            }
            (I::PermissionMove { source, result }, None) if result.id == root.permission => {
                let AbstractValue::Permission(actual) = out.value_mut(*source)? else {
                    return None;
                };
                if *actual != reserved.with_availability(PermissionAvailability::Available) {
                    return None;
                }
                actual.mark_consumed();
            }
            _ => return None,
        }
        out.define_value(root.permission, AbstractValue::Permission(reserved))
            .ok()?;
        if out.values != p.expected.values {
            return None;
        }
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

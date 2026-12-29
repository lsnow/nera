//! Bind the first physical use of a returned envelope to the exact SSA
//! operation found on the checked arm. This record contains no permissions.
use super::super::super::step::HeadCarrier;
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) struct Elimination {
    sites: OutputSites,
    op: Box<crate::SpannedVirInstruction>,
}

impl Elimination {
    pub(super) fn bind(sites: &OutputSites, op: &crate::SpannedVirInstruction) -> Self {
        Self {
            sites: sites.clone(),
            op: Box::new(op.clone()),
        }
    }

    // The constructor proof supplies the two original carriers. On a miss
    // they are the very same owner. A comparison never supplies a token.
    pub(super) fn apply(
        &self,
        mut state: ResourceState,
        memory: &VirMemorySchema,
        head: &HeadCarrier,
        returned: &HeadCarrier,
    ) -> Option<ResourceState> {
        let root = self.sites.root;
        if state.value(root.pointer) != Some(&AbstractValue::Pointer(head.pointer))
            || state.value(root.permission).is_some()
            || [head, returned].iter().any(|h| {
                h.permission.availability() != PermissionAvailability::Available
                    || h.permission.provenance() != AbstractProvenance::Known(h.allocation)
                    || h.pointer.provenance() != h.permission.provenance()
            })
        {
            return None;
        }
        let reserved = AbstractValue::Permission(
            head.permission
                .with_availability(PermissionAvailability::Consumed),
        );
        match (&self.op.instruction, self.sites.removed) {
            (
                I::PermissionDetach {
                    parent,
                    pointer,
                    result,
                },
                Some(member),
            ) if *parent == member.permission
                && *pointer == root.pointer
                && result.id == root.permission
                && head.allocation != returned.allocation =>
            {
                if state.value(member.pointer) != Some(&AbstractValue::Pointer(returned.pointer))
                    || state.value(member.permission)
                        != Some(&AbstractValue::Permission(returned.permission))
                {
                    return None;
                }
                state.define_value(root.permission, reserved).ok()?;
            }
            (I::PermissionMove { source, result }, None)
                if result.id == root.permission
                    && returned.allocation == head.allocation
                    && returned.permission == head.permission
                    && returned.pointer == head.pointer =>
            {
                if state.value(*source) != Some(&AbstractValue::Permission(head.permission)) {
                    return None;
                }
                state =
                    unpack::execute(&state, memory, std::slice::from_ref(self.op.as_ref())).ok()?;
                let actual = state.value_mut(root.permission)?;
                if *actual != AbstractValue::Permission(head.permission) {
                    return None;
                }
                *actual = reserved;
            }
            _ => return None,
        }
        Some(state)
    }

    pub(in crate::verifier::resource::inductive::extraction) fn consume(
        &self,
        state: ResourceState,
        site: VirLocation,
        op: &I,
        expected: &ResourceState,
        holder: PredicateHolder,
    ) -> Option<ResourceState> {
        if site != self.sites.location || op != &self.op.instruction {
            return None;
        }
        let root = expected.inductive_predicate_instance(holder)?;
        let head = step_of(root).ok()?;
        if head.binding != Some(self.sites.root) || !root.folded || root.stale {
            return None;
        }
        let returned = match (self.sites.removed, &expected.predicates.extraction) {
            (None, None) => head,
            (Some(binding), Some(Obligation::Detached(h, id))) => {
                let item = expected.inductive_predicate_instance(*h)?;
                let step = step_of(item).ok()?;
                if item.id != *id || item.folded || item.stale || step.binding != Some(binding) {
                    return None;
                }
                step
            }
            _ => return None,
        };
        let out = self.apply(state, &root.memory, &head.carrier, &returned.carrier)?;
        (out.values == expected.values).then_some(out)
    }
}

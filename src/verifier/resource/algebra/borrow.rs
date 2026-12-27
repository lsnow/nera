//! Observe the physical layer alone, including simultaneous loans. This does
//! not make a shape proof skip loan instructions or allow an owner to move.
use super::*;
use crate::{VirInstruction, verification::VerificationPreview};

impl ResourceFootprint {
    /// Project a direct physical owner even during a loan. Check the real
    /// carrier; exclusive access is deliberately *not* concluded here.
    pub(in crate::verifier::resource) fn direct_owner(
        &mut self,
        state: &ResourceState,
        memory: &crate::VirMemorySchema,
        id: Id,
        element: VirMemoryAccess,
        binding: PredicateBinding,
    ) -> Check<()> {
        let (Some(AbstractValue::Pointer(p)), Some(AbstractValue::Permission(q))) = (
            state.value(binding.pointer),
            state.value(binding.permission),
        ) else {
            return Err(E::Source(id));
        };
        if whole::check_node_owner(
            state,
            memory,
            element,
            *p,
            *q,
            PermissionAvailability::Available,
        ) != Ok(id)
        {
            return Err(E::Source(id));
        }
        let bytes = ByteRange::new(0, state.allocation(id).ok_or(E::Source(id))?.size_bytes())
            .map_err(|_| E::Range(id))?;
        self.insert(
            id,
            Owner {
                element,
                bytes,
                carrier: Carrier::Direct(binding),
                seal: Seal::Local,
                groups: BTreeMap::new(),
            },
        )
    }
}

/// Snapshot after a real instruction in a single local block with direct
/// whole owners. No implicit projection of a stored or reborrowed loan.
pub fn borrowed(
    v: &VerificationPreview,
    site: VirLocation,
    b: &mut LogicBudget,
) -> Check<ResourceFootprint> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = site
    else {
        return Err(E::Unsupported);
    };
    if !v.is_checked() {
        return Err(E::Unsupported);
    }
    let runtime = v.validated_unit().ok_or(E::Unsupported)?.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|x| x.id == function)
        .ok_or(E::Unsupported)?;
    let [body] = f.blocks.as_slice() else {
        return Err(E::Unsupported);
    };
    if body.id != block {
        return Err(E::Unsupported);
    }
    let i = usize::try_from(ordinal).map_err(|_| E::Unsupported)?;
    let cfg = v
        .verification()
        .and_then(|p| p.functions().get(&function))
        .and_then(|p| p.cfg().block(block))
        .ok_or(E::Unsupported)?;
    let state = cfg
        .instruction_states()
        .map_err(|_| E::Unpaired)?
        .get(i)
        .ok_or(E::Unsupported)?;
    if state.predicate_instance_count() != 0 || state.loans().is_empty() {
        return Err(E::Unsupported);
    }
    charge(b, i + 1 + state.values().len() + state.allocations().len())?;
    let mut out = ResourceFootprint::default();
    for op in &body.instructions[..=i] {
        let VirInstruction::Allocate {
            pointer_result,
            permission_result,
            element,
            ..
        } = op.instruction
        else {
            continue;
        };
        let binding = PredicateBinding {
            pointer: pointer_result.id,
            permission: permission_result.id,
        };
        let id = Id::vir_allocation_site(binding.pointer);
        let a = state.allocation(id).ok_or(E::Source(id))?;
        if a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned {
            continue;
        }
        out.direct_owner(state, runtime.memory, id, element, binding)?;
    }
    for (&id, a) in state.allocations() {
        if a.liveness() != LivenessState::Dead && !out.owners.contains_key(&id) {
            return Err(E::Source(id));
        }
        if a.object_state()
            .resource_payloads()
            .values()
            .any(|p| !matches!(p, MovePathState::Moved))
        {
            return Err(E::Storage);
        }
    }
    out.loans_from(state, b)?;
    for (&ssa, v) in state.values() {
        let AbstractValue::Permission(p) = v else {
            continue;
        };
        if p.availability() == PermissionAvailability::Consumed {
            continue;
        }
        let AbstractProvenance::Known(id) = p.provenance() else {
            return Err(E::Unsupported);
        };
        match p.authority() {
            PermissionAuthority::Owner => {
                let Some(Carrier::Direct(binding)) = out.owners.get(&id).map(|o| o.carrier) else {
                    return Err(E::Source(id));
                };
                if binding.permission != ssa {
                    return Err(E::Source(id));
                }
            }
            PermissionAuthority::Loan(k)
                if out.loans.contains_key(&k) && state.loans()[&k].has_value_authority(ssa) => {}
            _ => return Err(E::Source(id)),
        }
    }
    out.separated(b)?;
    Ok(out)
}

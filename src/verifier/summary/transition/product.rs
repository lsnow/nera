//! Bind the aggregate ABI to the sealed input and each real pre-export heap.
//! Logical parameters, caller-owned buffers and the owners inside them have
//! distinct coordinates. Neither a payload permutation nor a DTO supplies a token.
use super::*;
use crate::verifier::{
    AbstractAllocationId as Id, AbstractPermission, AbstractProvenance, AbstractValue,
    FunctionCfgAnalysis, MovePathState, ResourceState, TypedResourcePayload,
    algebra::{self, Carrier, Seal},
};
use crate::{
    ValidatedVirUnit, VirAbiBinding, VirAbiValue, VirInterfaceStorage, VirInterfaceTransfer,
    VirMemorySchema, VirPointerKind, VirValueId, predicate_logic::LogicBudget,
};

mod groups;
pub(crate) use groups::StoredProduct;
#[cfg(test)]
mod tests;

/// No input package: distinct private exits have distinct fresh namespaces.
/// Determine this from the ABI and frozen return count, never from a loss.
pub(crate) fn separate_births(body: &FunctionSummary, abi: &VirAbiSignature) -> bool {
    body.return_count > 1
        && abi.parameters().is_empty()
        && matches!(abi.results(),[b] if b.value().is_indirect_aggregate() && b.interface().transfer==VirInterfaceTransfer::Move)
}

pub(in crate::verifier) fn project_product<'a>(
    body: &'a FunctionSummary,
    abi: &VirAbiSignature,
    returns: &'a [FunctionReturnState],
) -> Result<(Inputs<'a>, Vec<Outcome<'a>>), Error> {
    if !separate_births(body, abi) {
        return project(body, abi, returns);
    }
    // Do not accept a partial union or pick one world's effects. The ordinary
    // summary projector deliberately withholds all three global lists here.
    if body.effects != body.effects_shape
        || !matches!(
            body.effects,
            SummaryEffects {
                may_read: Knowledge::Unknown,
                may_write: Knowledge::Unknown,
                may_free: Knowledge::Unknown
            }
        )
    {
        return Err(Error::Unsupported);
    }
    let (inputs, worlds) = project_worlds(body, abi, returns)?;
    if inputs.len() != 1
        || inputs.values().next() != Some(&Role::ResultStorage(0))
        || worlds.iter().any(|o| {
            !o.guard.is_empty()
                || o.partition != Partition::Ordinary
                || o.destinations.len() < 2
                || !matches!(&o.world.effects.may_free,Knowledge::Known(free) if free.is_empty())
                || o.destinations.iter().any(|(n, d)| {
                    !matches!(
                        (n, d),
                        (ResourceName::Fresh(_), Destination::Stored { .. })
                            | (ResourceName::Input { .. }, Destination::Storage { .. })
                    )
                })
        })
    {
        return Err(Error::Unsupported);
    }
    Ok((inputs, worlds))
}

pub(in crate::verifier) struct Buffer {
    pub(in crate::verifier) id: Id,
    parameter: usize,
    token: AbstractPermission,
    pub(in crate::verifier) returned: usize,
    result: bool,
    pub(in crate::verifier) slots: BTreeMap<ResourcePayloadKey, VirMemoryAccess>,
}

impl Buffer {
    pub(in crate::verifier) fn bind(
        binding: &VirAbiBinding,
        result: bool,
        params: &[VirValueId],
        entry: &ResourceState,
        memory: &VirMemorySchema,
    ) -> Option<Self> {
        let VirAbiValue::IndirectAggregate { access } = *binding.value() else {
            return None;
        };
        let &[p, q] = binding.parameter_slots() else {
            return None;
        };
        let &[returned] = binding.result_slots() else {
            return None;
        };
        let AbstractValue::Pointer(pointer) = *entry.value(*params.get(p as usize)?)? else {
            return None;
        };
        let AbstractValue::Permission(token) = *entry.value(*params.get(q as usize)?)? else {
            return None;
        };
        let AbstractProvenance::Known(id) = pointer.provenance() else {
            return None;
        };
        let shape = memory.object_shape(access).ok()?;
        let storage = entry.allocation(id)?;
        if binding.interface().transfer != VirInterfaceTransfer::Move
            || binding.interface().storage != VirInterfaceStorage::Indirect
            || pointer.memory_access() != Some(access)
            || pointer.offset_bytes().exact_value() != Some(0)
            || token.provenance() != pointer.provenance()
            || storage.size_bytes() != shape.size_bytes()
            || storage.ownership() != OwnershipState::Unowned
            || shape.resource_leaves().is_empty()
        {
            return None;
        }
        let mut slots = BTreeMap::new();
        for leaf in shape.resource_leaves() {
            let key = ResourcePayloadKey::new(leaf.bytes().start_bytes(), leaf.access());
            if leaf.kind() != VirPointerKind::Own
                || slots.insert(key, leaf.pointee_access()).is_some()
            {
                return None;
            }
        }
        Some(Self {
            id,
            parameter: p as usize,
            token,
            returned: returned as usize,
            result,
            slots,
        })
    }

    pub(in crate::verifier) fn name(&self, offsets: Vec<u64>) -> ResourceName {
        ResourceName::Input {
            parameter: self.parameter,
            payload_offsets: offsets,
        }
    }
}

// A leaf is observed with its *reserved* token. Compare that token across
// the cut, not just its name, pointee type, allocation or current contents.
fn sealed(
    product: &StoredProduct,
    state: &ResourceState,
    buffers: &[Buffer],
    output: bool,
    memory: &VirMemorySchema,
    budget: &mut LogicBudget,
) -> Option<BTreeMap<Id, TypedResourcePayload>> {
    let ledger = algebra::capture(state, memory, budget).ok()?;
    if !ledger.loans.is_empty() {
        return None;
    }
    let mut observed = BTreeMap::new();
    for buf in buffers {
        let storage = state.allocation(buf.id)?;
        let payloads = storage.object_state().resource_payloads();
        if !storage.object_state().is_precise()
            || storage.liveness() != LivenessState::Live
            || storage.ownership() != OwnershipState::Unowned
        {
            return None;
        }
        if buf.result && !output {
            if !payloads.is_empty() {
                return None;
            }
            continue;
        }
        if payloads.len() != buf.slots.len() {
            return None;
        }
        if buf.result == output {
            product.check(buf, state)?;
        }
        for (&key, &access) in &buf.slots {
            let slot = payloads.get(&key)?;
            if !buf.result && output {
                if *slot != MovePathState::Moved {
                    return None;
                }
                continue;
            }
            let MovePathState::Available(payload) = slot else {
                return None;
            };
            let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                return None;
            };
            let owner = ledger.owners.get(&id)?;
            if owner.carrier != Carrier::Stored(buf.id, key)
                || !matches!(owner.seal, Seal::Finite { .. })
                || owner.element != access
                || payload.permission().availability() != PermissionAvailability::Consumed
                || observed.insert(id, **payload).is_some()
            {
                return None;
            }
        }
    }
    (observed.len() == ledger.owners.len()).then_some(observed)
}

/// Check every kind of stored product, including the empty owner domain
/// of a factory and the empty codomain of a destructor.
pub(crate) fn product_abi(
    body: &FunctionSummary,
    unit: &ValidatedVirUnit,
    id: VirFunctionId,
    cfg: &FunctionCfgAnalysis,
    budget: &mut LogicBudget,
) -> Option<StoredProduct> {
    if body.binding.function != id
        || cfg.function() != id
        || !cfg.closure_audited()
        || &body.binding.unit.implementation != unit
        || body.effects_shape != body.effects
        || body.world_shapes.len() != cfg.returns().len()
        || body.return_guards.len() != cfg.returns().len()
        || !body
            .input_shape
            .iter()
            .eq(body.input_resources.iter().map(|s| &s.name))
    {
        return None;
    }
    let runtime = unit.runtime();
    let function = runtime.functions.iter().find(|f| f.id == id)?;
    let abi = &runtime.abis.function(id)?.signature;
    let params = &function
        .blocks
        .iter()
        .find(|b| b.id == function.entry)?
        .parameters;
    let memory = runtime.memory;
    let entry = cfg.function_entry_state();
    let (inputs, outcomes) = project_product(body, abi, cfg.returns()).ok()?;
    let separate = separate_births(body, abi);
    let mut pending = projection::frozen_returns(function, cfg)?;
    if pending.len() != outcomes.len() {
        return None;
    }
    let [result] = abi.results() else {
        return None;
    };
    let stored = result.value().is_indirect_aggregate();
    if !stored
        && (!matches!(
            result.value(),
            VirAbiValue::Scalar {
                ty: VirType::U64,
                ..
            }
        ) || result.interface().transfer != VirInterfaceTransfer::Copy)
    {
        return None;
    }
    let ids = params.iter().map(|v| v.id).collect::<Vec<_>>();
    let mut buffers = Vec::new();
    let mut names = BTreeMap::new();
    for (i, binding) in abi
        .parameters()
        .iter()
        .chain(stored.then_some(result))
        .enumerate()
    {
        let output = i == abi.parameters().len();
        let buf = Buffer::bind(binding, output, &ids, entry, memory)?;
        let name = buf.name(vec![]);
        let role = if output {
            Role::ResultStorage(0)
        } else {
            Role::ArgumentStorage(i)
        };
        if inputs.get(&name) != Some(&role) || names.insert(buf.id, name).is_some() {
            return None;
        }
        buffers.push(buf);
    }
    budget.charge(1 + buffers.len() + outcomes.len()).ok()?;
    let product = StoredProduct::compile(body, abi)?;
    let originals = sealed(&product, entry, &buffers, false, memory, budget)?;
    for buf in buffers.iter().filter(|b| !b.result) {
        let storage = entry.allocation(buf.id)?;
        for &key in buf.slots.keys() {
            let MovePathState::Available(payload) = storage.resource_payload(key) else {
                return None;
            };
            let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                return None;
            };
            if names
                .insert(id, buf.name(vec![key.offset_bytes()]))
                .is_some()
            {
                return None;
            }
        }
    }
    let mut projector = projection::Projector::new(function, abi);
    projector.product_entry(names.clone(), entry, params, body)?;
    // These products have one unguarded alternative. Bind its raw rows to
    // the CFG's canonical (block, case) traversal, even if two fresh worlds
    // have identical projections after erasure of their allocation sites.
    for (evidence, outcome) in outcomes.into_iter().enumerate() {
        let exit = outcome.exit;
        let (coordinate, before) = pending.pop_first()?;
        if outcome.alternative != 0
            || !outcome.guard.is_empty()
            || outcome.world.return_evidence != evidence
            || coordinate != (exit.block(), exit.case_ordinal())
        {
            return None;
        }
        let deposited = sealed(&product, before, &buffers, true, memory, budget)?;
        let mut actual = names.clone();
        if outcome.partition != Partition::Ordinary
            || (!separate && outcome.world.effects != body.effects)
        {
            return None;
        }
        if stored && !originals.is_empty() && originals != deposited {
            return None;
        }
        if !stored {
            for id in originals.keys() {
                let item = before.allocation(*id)?;
                if item.liveness() != LivenessState::Dead
                    || item.ownership() != OwnershipState::Unowned
                    || outcome.destinations.get(names.get(id)?) != Some(&Destination::Released)
                {
                    return None;
                }
            }
        }
        for buf in &buffers {
            if exit.values().get(buf.returned) != Some(&AbstractValue::Permission(buf.token)) {
                return None;
            }
            if !buf.result {
                continue;
            }
            let target = before.allocation(buf.id)?;
            let exported = exit.state().allocation(buf.id)?;
            for (index, &key) in buf.slots.keys().enumerate() {
                let MovePathState::Available(payload) = target.resource_payload(key) else {
                    return None;
                };
                let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                    return None;
                };
                // Fresh is scoped to this world, in physical discovery order.
                if originals.is_empty()
                    && (entry.allocation(id).is_some()
                        || actual.insert(id, ResourceName::Fresh(index)).is_some())
                {
                    return None;
                }
                let MovePathState::Available(out) = exported.resource_payload(key) else {
                    return None;
                };
                if out.pointer() != payload.pointer()
                    || out.permission().availability() != PermissionAvailability::Available
                    || out
                        .permission()
                        .with_availability(PermissionAvailability::Consumed)
                        != payload.permission()
                    || outcome.destinations.get(actual.get(&id)?)
                        != Some(&Destination::Stored {
                            buffer: names.get(&buf.id)?,
                            key,
                        })
                {
                    return None;
                }
            }
        }
        projector.product_exit(actual, cfg, before, &body.binding, &outcome)?;
    }
    Some(product)
}

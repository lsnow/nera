//! Apply a verified two-position rewrite to two actual disjoint packages.
//! No summary allocation, pointer recovery or ordinary owner-only fallback.
use super::*;
use extraction::{Call, ExtractionFailure as Error};

fn error(e: E) -> Error {
    if e == E::Budget {
        Error::Budget
    } else {
        Error::Profile
    }
}

pub(in crate::verifier) fn apply(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    callee: crate::VirFunctionId,
    args: &[VirValueId],
    results: &[VirValue],
    summary: &FunctionSummary,
    budget: &mut LogicBudget,
) -> Result<Call, Error> {
    let proof = summary.graft.as_ref().ok_or(Error::Profile)?;
    let rt = unit.runtime();
    let body = rt
        .functions
        .iter()
        .find(|f| f.id == callee)
        .ok_or(Error::Profile)?;
    let abi = &rt.abis.function(callee).ok_or(Error::Profile)?.signature;
    if !proof.bound_to(body, abi, rt.memory) {
        return Err(Error::Profile);
    }
    let [left, right, storage_binding] = bindings(abi, args).ok_or(Error::Profile)?;
    let (buffer, permission) = (&storage_binding.pointer, &storage_binding.permission);
    let [result] = results else {
        return Err(Error::Profile);
    };
    let (Some(AbstractValue::Pointer(out)), Some(AbstractValue::Permission(q))) = (
        input.value(*buffer).copied(),
        input.value(*permission).copied(),
    ) else {
        return Err(Error::Profile);
    };
    let AbstractProvenance::Known(storage @ Id::VirLocalStorageSite(_)) = out.provenance() else {
        return Err(Error::Profile);
    };
    let old = input.allocation(storage).ok_or(Error::Profile)?;
    let whole = ByteRange::new(0, old.size_bytes()).map_err(|_| Error::Profile)?;
    if result.ty != VirType::Permission
        || input.value(result.id).is_some()
        || out.offset_bytes().exact_value() != Some(0)
        || out.domain() != crate::VirPointerDomain::Allocation
        || q != AbstractPermission::new(
            out.provenance(),
            crate::AbstractByteRange::Exact(whole),
            AccessPermission::Write,
            FreeCapability::No,
        )
        || old.liveness() != LivenessState::Live
        || old.ownership() != OwnershipState::Unowned
        || !old.initialization().uninitialized().contains(whole)
        || !old.object_state().is_precise()
        || old
            .object_state()
            .resource_payloads()
            .values()
            .any(|p| !matches!(p, MovePathState::Moved))
    {
        return Err(Error::Profile);
    }
    check_exclusive(
        input,
        storage,
        Some(PredicateBinding {
            pointer: *buffer,
            permission: *permission,
        }),
        out,
    )
    .map_err(error)?;
    let inputs = [left, right];
    let holders = inputs.map(|v| PredicateHolder(v.pointer.get()));
    let nodes = &input.predicates.compositions;
    let vir = unit.as_unit();
    let [decl] = vir.specs.predicates() else {
        return Err(Error::Profile);
    };
    let Some(crate::PredicateBody::Inductive(def)) = &decl.representation else {
        return Err(Error::Profile);
    };
    let module = vir
        .source_map
        .source_span_for_origin(decl.origin)
        .ok_or(Error::Profile)?
        .source
        .get();
    let mut before = input.transition_candidate();
    let mut edges = [None; 2];
    for (i, &h) in holders.iter().enumerate() {
        let root = nodes.get(&h).ok_or(Error::Profile)?;
        let binding = inputs[i];
        if root.binding != Some(binding)
            || root.declaration.declaration != proof.predicate
            || decl.id != proof.predicate
            || root.declaration.module != module
            || &root.declaration.body != def.as_ref()
            || root.frozen.as_deref()
                != Some(&proof.branch.application(
                    root.pointer,
                    AbstractPointer::null(),
                    AbstractPointer::null(),
                ))
        {
            return Err(Error::Profile);
        }
        let selected = reader::Selection::select(input, h, budget).map_err(error)?;
        for (id, _, _) in selected.members {
            before
                .predicates
                .compositions
                .remove(&id)
                .ok_or(Error::Profile)?;
        }
        *before.value_mut(binding.permission).ok_or(Error::Profile)? =
            AbstractValue::Permission(root.permission);
        edges[i] = root
            .children
            .iter()
            .find(|e| e.field == proof.positions[i])
            .ok_or(Error::Profile)?
            .target;
    }
    let [source, target] = holders;
    let a = &nodes[&source];
    let b = &nodes[&target];
    if a.declaration != b.declaration || a.memory != b.memory || a.memory.as_ref() != rt.memory {
        return Err(Error::Profile);
    }
    let shape = a
        .memory
        .object_shape(out.memory_access().ok_or(Error::Profile)?)
        .map_err(|_| Error::Profile)?;
    if shape
        .resource_leaves()
        .iter()
        .map(|leaf| ResourcePayloadKey::new(leaf.bytes().start_bytes(), leaf.access()))
        .ne(proof.keys)
        || a.memory
            .layout(out.memory_access().ok_or(Error::Profile)?.layout)
            .is_none_or(|l| l.size_bytes != old.size_bytes())
    {
        return Err(Error::Profile);
    }
    let occupied = edges.map(|e| e.is_some());
    if !proof.covers_positions() {
        return Err(Error::Profile);
    }
    let evidence =
        crate::predicate_logic::delivery::cover::select(proof.exits.iter().map(|e| e.0), occupied)
            .ok_or(Error::Profile)?;
    let frontier = proof.frontiers.get(evidence).ok_or(Error::Profile)?;
    let mut next = input.transition_candidate();
    replace::install(&mut next, holders, proof, frontier, body)?;
    let dest = next.allocation_mut(storage).ok_or(Error::Profile)?;
    dest.mark_initialized(whole).map_err(|_| Error::Profile)?;
    dest.mark_valid(whole).map_err(|_| Error::Profile)?;
    let keys = summary.root_keys(evidence).ok_or(Error::Profile)?;
    for (h, key) in holders.into_iter().zip(keys) {
        let n = next
            .predicates
            .compositions
            .get_mut(&h)
            .ok_or(Error::Profile)?;
        n.binding = None;
        n.descent = Default::default();
        n.storage = Some((storage, key));
        let payload = TypedResourcePayload::new(
            n.pointer,
            n.permission
                .with_availability(PermissionAvailability::Consumed),
        );
        if !next
            .allocation_mut(storage)
            .ok_or(Error::Profile)?
            .set_resource_payload(key, MovePathState::available(payload))
            .map_err(|_| Error::Profile)?
        {
            return Err(Error::Budget);
        }
    }
    *next.value_mut(*permission).ok_or(Error::Profile)? =
        AbstractValue::Permission(q.with_availability(PermissionAvailability::Consumed));
    next.define_value(result.id, AbstractValue::Permission(q))
        .map_err(|_| Error::Profile)?;
    factory::check_packed(&next, budget).map_err(error)?;
    input.check_rebinding(&next).map_err(|_| Error::Profile)?;
    Ok(Call {
        state: next,
        before,
        evidence,
    })
}

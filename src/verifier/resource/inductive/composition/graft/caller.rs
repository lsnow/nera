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

// Only the reopened frontier receives new generations. Direct children
// authenticate their new parent instance; their own descendants stay sealed.
fn renew(state: &mut ResourceState, h: PredicateHolder) -> Result<(), Error> {
    let fresh = state.fresh_inductive_id().map_err(|_| Error::Budget)?;
    let nodes = &mut state.predicates.compositions;
    let mut n = nodes.remove(&h).ok_or(Error::Profile)?;
    n.id = fresh;
    n.descent = Default::default();
    for edge in &mut n.children {
        if let Some((child, id)) = edge.target {
            let c = nodes.get_mut(&child).ok_or(Error::Profile)?;
            if c.id != id || !c.attached {
                return Err(Error::Profile);
            }
            c.parent = Some((fresh, edge.field));
            edge.slot = Some(c.attachment(fresh, edge.field));
        }
    }
    nodes.insert(h, n);
    Ok(())
}

pub(in crate::verifier) fn apply(
    input: &ResourceState,
    args: &[VirValueId],
    results: &[VirValue],
    proof: &GraftSummary,
    budget: &mut LogicBudget,
) -> Result<(Call, usize), Error> {
    let [_, _, _, _, buffer, permission] = args else {
        return Err(Error::Profile);
    };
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
    let holders = [
        PredicateHolder(args[0].get()),
        PredicateHolder(args[2].get()),
    ];
    let nodes = &input.predicates.compositions;
    let mut before = input.transition_candidate();
    let mut members = vec![];
    let mut split = 0;
    let mut edges = [None; 2];
    for (i, &h) in holders.iter().enumerate() {
        let root = nodes.get(&h).ok_or(Error::Profile)?;
        let binding = PredicateBinding {
            pointer: args[2 * i],
            permission: args[2 * i + 1],
        };
        if root.binding != Some(binding)
            || root.declaration.declaration != proof.predicate
            || root
                .frozen
                .as_ref()
                .is_none_or(|args| args.len() != 3 || args[1..].iter().any(|p| !p.is_exact_null()))
        {
            return Err(Error::Profile);
        }
        let selected = reader::Selection::select(input, h, budget).map_err(error)?;
        for (id, _, _) in selected.members {
            members.push(
                before
                    .predicates
                    .compositions
                    .remove(&id)
                    .ok_or(Error::Profile)?
                    .pointer,
            );
        }
        if i == 0 {
            split = members.len();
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
    if a.declaration != b.declaration || a.memory != b.memory {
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
    let evidence = usize::from(edges[0].is_some()) + 2 * usize::from(edges[1].is_some());
    if proof.exits.get(evidence).is_none() {
        return Err(Error::Profile);
    }
    let mut next = input.transition_candidate();
    if let [Some((branch, _)), None] = edges {
        let c = &nodes[&branch];
        let mut write = |id, cell: Cell, p| -> Result<(), Error> {
            let allocation = next.allocation_mut(id).ok_or(Error::Profile)?;
            allocation.record_address_content(cell.0, cell.1, p);
            if allocation.address_content(cell.0, cell.1) != Some(p) {
                return Err(Error::Profile);
            }
            Ok(())
        };
        write(a.allocation, proof.cells[0], AbstractPointer::null())?;
        write(c.allocation, proof.cells[2], AbstractPointer::null())?;
        write(c.allocation, proof.cells[2], b.pointer)?;
        write(b.allocation, proof.cells[1], c.pointer)?;
        let records = &mut next.predicates.compositions;
        let edge = records
            .get_mut(&source)
            .ok_or(Error::Profile)?
            .children
            .iter_mut()
            .find(|e| e.field == proof.positions[0])
            .ok_or(Error::Profile)?;
        edge.target = None;
        edge.slot = None;
        let changed = records.get_mut(&branch).ok_or(Error::Profile)?;
        let frozen = changed.frozen.as_mut().ok_or(Error::Profile)?;
        if frozen.get(2) != Some(&a.pointer) {
            return Err(Error::Profile);
        }
        frozen[2] = b.pointer;
        renew(&mut next, branch)?;
        let records = &mut next.predicates.compositions;
        let id = records[&branch].id;
        let edge = records
            .get_mut(&target)
            .ok_or(Error::Profile)?
            .children
            .iter_mut()
            .find(|e| e.field == proof.positions[1])
            .ok_or(Error::Profile)?;
        edge.target = Some((branch, id));
        renew(&mut next, source)?;
        renew(&mut next, target)?;
    }
    let dest = next.allocation_mut(storage).ok_or(Error::Profile)?;
    dest.mark_initialized(whole).map_err(|_| Error::Profile)?;
    dest.mark_valid(whole).map_err(|_| Error::Profile)?;
    for (h, key) in holders.into_iter().zip(proof.keys) {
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
    Ok((
        Call {
            state: next,
            before,
            members,
            item: None,
            evidence,
        },
        split,
    ))
}

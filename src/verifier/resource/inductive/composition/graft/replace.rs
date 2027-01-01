//! Construct a complete post-forest by simultaneous position substitution.
//! No transient detached owner is published. Only changes of actual incoming
//! or outgoing incidences invalidate a node's own constructor generation.
use super::*;
use crate::predicate_logic::delivery::slots;
use extraction::ExtractionFailure as Error;

type Key = (PredicateHolder, u32);
type Forest = BTreeMap<Key, PredicateHolder>;

fn edges(nodes: &BTreeMap<PredicateHolder, Node>) -> Option<Forest> {
    let mut edges = Forest::new();
    for (&h, n) in nodes {
        for e in &n.children {
            match (e.target, e.slot) {
                (None, None) => (),
                (Some((c, stamp)), Some(slot)) => {
                    let child = nodes.get(&c)?;
                    if child.id != stamp
                        || !child.attached
                        || child.parent != Some((n.id, e.field))
                        || child.attachment(n.id, e.field) != slot
                        || edges.insert((h, e.field), c).is_some()
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
    }
    Some(edges)
}

// Project the complete audited domain, removing just the selected coordinates.
// A missing position is not an empty edge. Check the physical incidences and
// declared child arguments as well as the packed attachment generations.
fn split(
    state: &ResourceState,
    proof: &GraftSummary,
    holders: [PredicateHolder; 2],
) -> Option<(Forest, [Option<PredicateHolder>; 2])> {
    let nodes = &state.predicates.compositions;
    let mut rest = edges(nodes)?;
    let mut selected = [None; 2];
    let nil = AbstractPointer::null();
    for (i, h) in holders.into_iter().enumerate() {
        let root = nodes.get(&h)?;
        let field = proof.positions[i];
        let mut slot = root.children.iter().filter(|e| e.field == field);
        let child = slot.next()?.target.map(|t| t.0);
        if slot.next().is_some()
            || !root.whole_root()
            || rest.remove(&(h, field)) != child
            || root.frozen.as_deref()? != proof.branch.application(root.pointer, nil, nil)
        {
            return None;
        }
        let address = if let Some(c) = child {
            let n = nodes.get(&c)?;
            let (range, access) = proof.cells[2];
            if n.frozen.as_deref()? != proof.branch.application(n.pointer, nil, root.pointer)
                || state
                    .allocation(n.allocation)?
                    .address_content(range, access)?
                    != root.pointer
            {
                return None;
            }
            n.pointer
        } else {
            nil
        };
        let (range, access) = proof.cells[i];
        if state
            .allocation(root.allocation)?
            .address_content(range, access)?
            != address
        {
            return None;
        }
        selected[i] = child;
    }
    Some((rest, selected))
}

/// Check the committed call, independently of the builder and the diagnostic
/// member list. A correct pair of visible payloads alone cannot discharge it.
pub(in crate::verifier) fn delivered(
    summary: &FunctionSummary,
    evidence: usize,
    before: &ResourceState,
    after: &ResourceState,
    abi: &crate::VirAbiSignature,
    args: &[VirValueId],
) -> Option<()> {
    let proof = summary.graft.as_ref()?;
    let [a, b, out] = bindings(abi, args)?;
    let AbstractValue::Pointer(buffer) = before.value(out.pointer)? else {
        return None;
    };
    let AbstractProvenance::Known(storage) = buffer.provenance() else {
        return None;
    };
    let keys = summary.root_keys(evidence)?;
    let holders = [a, b].map(|pair| PredicateHolder(pair.pointer.get()));
    for (i, h) in holders.into_iter().enumerate() {
        let input = before.predicates.compositions.get(&h)?;
        let post = after.predicates.compositions.get(&h)?;
        if input.binding != Some([a, b][i])
            || input.storage.is_some()
            || post.storage != Some((storage, keys[i]))
        {
            return None;
        }
        post.check_storage(after, storage, keys[i]).ok()?;
    }
    before.check_rebinding(after).ok()?;
    for (&h, old) in &before.predicates.compositions {
        let new = after.predicates.compositions.get(&h)?;
        if !holders.contains(&h) && (old.binding != new.binding || old.storage != new.storage) {
            return None;
        }
        // Closed bindings (including retained historical SSA coordinates)
        // are consumed. Only the exact stored carrier may be exempt.
        for (state, node) in [(before, old), (after, new)] {
            check_exclusive_except_storage(
                state,
                node.allocation,
                None,
                node.pointer,
                node.storage,
            )
            .ok()?;
        }
    }
    let (prior, input) = split(before, proof, holders)?;
    let (rest, output) = split(after, proof, holders)?;
    let actual = Delivery::recover(input, output)?;
    let frontier = proof.frontiers.get(evidence)?;
    (prior == rest
        && input.map(|v| v.is_some()) == frontier.occupied
        && actual == frontier.delivery)
        .then_some(())
}

struct Edit {
    new: Forest,
    changed: BTreeSet<PredicateHolder>,
    moving: PredicateHolder,
}

fn prepare(
    state: &mut ResourceState,
    holders: [PredicateHolder; 2],
    proof: &GraftSummary,
    frontier: &Frontier,
    body: &VirFunction,
) -> Option<Edit> {
    let change = frontier.relocation()?;
    let nodes = &state.predicates.compositions;
    let old = edges(nodes)?;
    let key = |i: usize| Some((*holders.get(i)?, *proof.positions.get(i)?));
    let from: Key = key(change.from)?;
    let to: Key = key(change.to)?;
    let moving = *old.get(&from)?;
    let new = slots::Move::substitute(&[slots::Move { from, to }], old.clone())?;
    let changed = slots::changed(&old, &new);
    let exposed =
        [holders[0], holders[1], moving].map(|h| (nodes[&h].pointer, nodes[&h].permission));
    let previous = nodes.get(&from.0)?.pointer;
    let next = nodes.get(&to.0)?.pointer;
    let memory = nodes.get(&moving)?.memory.clone();
    let child = nodes.get(&moving)?.pointer;
    for at in &frontier.events {
        if let Event::Store(i, field, value) = at.event {
            let pair = store::pair(body, at.block, at.index)?;
            let I::FieldAddress {
                field: id,
                owner,
                field_access,
                offset_bytes,
                ..
            } = pair[0].instruction
            else {
                return None;
            };
            let (p, q) = *exposed.get(i)?;
            let (range, access) = *proof.cells.get(i)?;
            let VirMemoryTypeKind::Struct { fields } = memory.kind(owner.ty)? else {
                return None;
            };
            if fields.get(field as usize) != Some(&id)
                || p.memory_access() != Some(owner)
                || access != field_access
                || range.start() != offset_bytes
                || range.length() != memory.layout(field_access.layout)?.size_bytes
            {
                return None;
            }
            let address = match value {
                Some(k) => exposed.get(k)?.0,
                None => AbstractPointer::null(),
            };
            store::apply(state, &memory, pair, p, q, address)?;
        }
    }
    let frozen = state
        .predicates
        .compositions
        .get_mut(&moving)?
        .frozen
        .as_mut()?;
    let nil = AbstractPointer::null();
    if frozen.as_slice() != proof.branch.application(child, nil, previous) {
        return None;
    }
    frozen.copy_from_slice(&proof.branch.application(child, nil, next));
    Some(Edit {
        new,
        changed,
        moving,
    })
}

pub(super) fn install(
    state: &mut ResourceState,
    holders: [PredicateHolder; 2],
    proof: &GraftSummary,
    frontier: &Frontier,
    body: &VirFunction,
) -> Result<(), Error> {
    if frontier.relocation().is_none() {
        return Ok(());
    }
    let Edit {
        new,
        mut changed,
        moving,
    } = prepare(state, holders, proof, frontier, body).ok_or(Error::Profile)?;
    // Issue in stable traversal order, but derive membership independently
    // of that order. Resolve the new graph only after all stamps are known.
    let mut issued = vec![];
    for h in [moving].into_iter().chain(holders) {
        if changed.remove(&h) {
            let fresh = state.fresh_inductive_id().map_err(|_| Error::Budget)?;
            let n = state
                .predicates
                .compositions
                .get_mut(&h)
                .ok_or(Error::Profile)?;
            n.id = fresh;
            n.descent = Default::default();
            issued.push(h);
        }
    }
    if !changed.is_empty() {
        return Err(Error::Profile);
    }
    let nodes = &mut state.predicates.compositions;
    for h in issued {
        let mut parent = nodes.remove(&h).ok_or(Error::Profile)?;
        for e in &mut parent.children {
            if let Some(&c) = new.get(&(h, e.field)) {
                let child = nodes.get_mut(&c).ok_or(Error::Profile)?;
                if !child.attached {
                    return Err(Error::Profile);
                }
                child.parent = Some((parent.id, e.field));
                e.target = Some((c, child.id));
                e.slot = Some(child.attachment(parent.id, e.field));
            } else {
                e.target = None;
                e.slot = None;
            }
        }
        nodes.insert(h, parent);
    }
    (edges(nodes).as_ref() == Some(&new))
        .then_some(())
        .ok_or(Error::Profile)
}

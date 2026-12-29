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

// Resolve the parent parameter from the checked child argument and the
// defining relation, not the ordinal of the field or a matching address.
fn parent_parameter(node: &Node, field: u32) -> Option<usize> {
    use InductiveTerm::{Field, Parameter};
    let body = &node.declaration.body;
    let [rel] = body.step.relations.as_slice() else {
        return None;
    };
    let (root, index) = match (&rel.left, &rel.right) {
        (Field { root, field: f }, Parameter(p)) | (Parameter(p), Field { root, field: f })
            if *f == field && rel.equal =>
        {
            (*root, *p as usize)
        }
        _ => return None,
    };
    body.step
        .children
        .iter()
        .all(|args| args.get(index) == Some(&Parameter(root)))
        .then_some(index)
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
    let parameter = parent_parameter(nodes.get(&moving)?, proof.parent)?;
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
        .as_mut()?
        .get_mut(parameter)?;
    if *frozen != previous {
        return None;
    }
    *frozen = next;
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

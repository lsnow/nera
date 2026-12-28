//! Predict changes from checked actions and compare with actual closed book
//! snapshots. Neither an unlinked hook nor ObjectDrop counts as a release.
use super::*;
use crate::{VirFunctionId, verification::VerificationPreview};
use owner_sets::{
    Event, Place,
    chains::{Action, Observation},
    fields::Use,
};

fn access(u: &Use) -> Access {
    Access {
        allocation: u.stamp.node,
        range: u.range,
        mode: u.mode,
        field: Some((u.stamp, u.field, u.site)),
    }
}

// Derive the destination of every member from its original responsibility,
// independently of the post-edit Book. Reads and boundary-only writes need
// the current member too, even when that member stays in the same order.
fn edit(
    input: &ResourceFootprint,
    hook: u32,
    moves: impl IntoIterator<Item = (Id, Place, Place)>,
    uses: &[Use],
) -> Check<ResourceDelta> {
    let mut destinations = BTreeMap::new();
    let mut invalidated = BTreeSet::new();
    for (id, from, to) in moves {
        let mut row = input.owners.get(&id).ok_or(E::Source(id))?.clone();
        let group = row.groups.get_mut(&hook).ok_or(E::Source(id))?;
        if group.stamp.place != from {
            return Err(E::Source(id));
        }
        if from != to {
            group.stamp.revision = group.stamp.revision.checked_add(1).ok_or(E::Generation)?;
            group.stamp.place = to;
            invalidated.extend(group.cells.iter().map(|&(f, _)| (id, f)));
        }
        if destinations.insert(id, row).is_some() {
            return Err(E::Duplicate(id));
        }
    }
    for u in uses {
        if u.stamp.hook != hook {
            return Err(E::Effect);
        }
        let id = u.stamp.node;
        if u.mode == Mode::Write {
            invalidated.insert((id, u.field));
        }
        if let Entry::Vacant(slot) = destinations.entry(id) {
            slot.insert(input.owners.get(&id).ok_or(E::Source(id))?.clone());
        }
    }
    Ok(ResourceDelta {
        frame: input
            .owners
            .keys()
            .filter(|id| !destinations.contains_key(id))
            .copied()
            .collect(),
        flows: destinations
            .into_iter()
            .map(|(source, row)| Flow {
                source,
                destination: Some(row),
            })
            .collect(),
        accesses: uses.iter().map(access).collect(),
        invalidated,
        returned_buffers: BTreeMap::new(),
    })
}

/// Local proof for a joint replacement. This checks only the two closed
/// boundaries; the enclosing walk still owes the entire permission replay.
pub(in crate::verifier::resource) fn replacement(
    index: usize,
    hook: u32,
    input: ResourceFootprint,
    output: &ResourceFootprint,
    moves: &[(Id, Place, Place)],
    uses: &[Use],
    b: &mut LogicBudget,
) -> Check<Step> {
    let delta = edit(&input, hook, moves.iter().copied(), uses)?;
    input.clone().commit(&delta, output, &BTreeSet::new(), b)?;
    Ok(Step {
        at: Boundary::Local(index),
        input,
        delta,
    })
}

/// Replays the original partition, access and topology checks once. Includes
/// the replay budget, but not the cost of proposing a plan.
pub fn hooks(
    v: &VerificationPreview,
    function: VirFunctionId,
    plan: &resource_steps::Plan,
    spec: &multi::Spec,
    b: &mut LogicBudget,
) -> Check<Report> {
    let start = b.remaining();
    let mut steps = Vec::new();
    walk(
        v,
        function,
        plan,
        spec,
        b,
        &mut ledger::Sink::Record(&mut steps),
    )?;
    Ok(Report {
        steps,
        logic_steps: start - b.remaining(),
    })
}

pub(super) fn walk(
    v: &VerificationPreview,
    function: VirFunctionId,
    plan: &resource_steps::Plan,
    spec: &multi::Spec,
    b: &mut LogicBudget,
    sink: &mut ledger::Sink<'_>,
) -> Check<()> {
    let mut frames = vec![];
    let proof = multi::walk(v, function, plan, spec, b, Some(&mut frames)).map_err(E::Local)?;
    if matches!(sink, ledger::Sink::Gather(_)) {
        for (state, fp) in &frames {
            physical::initialized(state, fp, b)?;
        }
    }
    let mut frames = frames.into_iter().map(|(_, fp)| fp);
    let mut current = frames.next().ok_or(E::Unpaired)?;
    let mut actions = proof.actions.iter();
    let mut replacements = proof.replacements.into_iter();
    let mut uses = proof.uses.as_slice();
    let mut drops = proof.reclaimed.iter();
    let mut frees = proof
        .partition
        .events
        .iter()
        .filter_map(|(site, event)| match event {
            Event::Released { id, binding } => Some((*id, *binding, *site)),
            _ => None,
        });
    for (index, step) in spec.steps.iter().enumerate() {
        let expected = frames.next().ok_or(E::Unpaired)?;
        let mut at = Boundary::Local(index);
        let mut released = BTreeSet::new();
        let delta = match *step {
            multi::Step::Replace { .. } => {
                let joint = replacements.next().ok_or(E::Unpaired)?;
                let (actual, rest) = uses
                    .split_at_checked(joint.delta.accesses.len())
                    .ok_or(E::Unpaired)?;
                if joint.at != at
                    || joint.input != current
                    || actual
                        .iter()
                        .map(access)
                        .ne(joint.delta.accesses.iter().copied())
                {
                    return Err(E::Effect);
                }
                uses = rest;
                joint.delta
            }
            multi::Step::Apply { hook, action } => {
                let (h, obs) = actions.next().ok_or(E::Unpaired)?;
                if *h != hook {
                    return Err(E::Effect);
                }
                let (sites, mode, moves) = match (action, obs) {
                    (Action::Scan { .. }, Observation::Scanned { loads, .. }) => {
                        (loads, Mode::Read, vec![])
                    }
                    (Action::Splice { from, to, .. }, Observation::Spliced { nodes, writes }) => (
                        writes,
                        Mode::Write,
                        nodes.iter().map(|&id| (id, from, to)).collect(),
                    ),
                    _ => return Err(E::Effect),
                };
                let (actual, rest) = uses.split_at_checked(sites.len()).ok_or(E::Unpaired)?;
                if actual
                    .iter()
                    .zip(sites)
                    .any(|(u, &site)| u.site != site || u.mode != mode)
                {
                    return Err(E::Effect);
                }
                uses = rest;
                edit(&current, hook, moves, actual)?
            }
            multi::Step::Require(stamp) => {
                if current
                    .owners
                    .get(&stamp.node)
                    .and_then(|o| o.groups.get(&stamp.hook))
                    .map(|g| g.stamp)
                    != Some(stamp)
                {
                    return Err(E::Generation);
                }
                edit(&current, stamp.hook, [], &[])?
            }
            multi::Step::Release(id) => {
                let drop = drops.next().ok_or(E::Release(id))?;
                let (freed, binding, site) = frees.next().ok_or(E::Release(id))?;
                at = Boundary::Reclaimed { step: index, site };
                let owner = current.owners.get(&id).ok_or(E::Source(id))?;
                if freed != id
                    || drop.node != id
                    || owner.carrier != Carrier::Direct(binding)
                    || owner.groups.len() != drop.hooks.len()
                {
                    return Err(E::Release(id));
                }
                let mut invalidated = BTreeSet::new();
                for (hook, g) in &owner.groups {
                    if drop.hooks.get(hook) != Some(&g.stamp) {
                        return Err(E::Generation);
                    }
                    invalidated.extend(g.cells.iter().map(|&(f, _)| (id, f)));
                }
                released.insert(id);
                ResourceDelta {
                    flows: vec![Flow {
                        source: id,
                        destination: None,
                    }],
                    frame: current
                        .owners
                        .keys()
                        .filter(|&&k| k != id)
                        .copied()
                        .collect(),
                    accesses: vec![],
                    invalidated,
                    returned_buffers: BTreeMap::new(),
                }
            }
        };
        ledger::record(sink, at, &mut current, &expected, delta, &released, b)?;
    }
    if !current.owners.is_empty()
        || frames.next().is_some()
        || actions.next().is_some()
        || replacements.next().is_some()
        || !uses.is_empty()
        || drops.next().is_some()
        || frees.next().is_some()
    {
        return Err(E::Unpaired);
    }
    Ok(())
}

//! Predict changes from checked actions and compare with actual closed book
//! snapshots. Neither an unlinked hook nor ObjectDrop counts as a release.
use super::*;
use crate::{VirFunctionId, verification::VerificationPreview};
use owner_sets::{
    Event,
    chains::{Action, Observation},
};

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
    let mut frames = vec![];
    let proof = multi::walk(v, function, plan, spec, b, Some(&mut frames)).map_err(E::Local)?;
    let mut frames = frames.into_iter();
    let mut current = frames.next().ok_or(E::Unpaired)?;
    let mut actions = proof.actions.iter();
    let mut uses = proof.uses.iter();
    let mut drops = proof.reclaimed.iter();
    let mut frees = proof
        .partition
        .events
        .iter()
        .filter_map(|(site, event)| match event {
            Event::Released { id, binding } => Some((*id, *binding, *site)),
            _ => None,
        });
    let mut steps = vec![];
    for (index, &step) in spec.steps.iter().enumerate() {
        let expected = frames.next().ok_or(E::Unpaired)?;
        let mut at = Boundary::Local(index);
        let mut selected = BTreeSet::new();
        let mut released = BTreeSet::new();
        let mut accesses = vec![];
        let mut invalidated = BTreeSet::new();
        let mut destinations = BTreeMap::new();
        match step {
            multi::Step::Apply { hook, action } => {
                let (h, obs) = actions.next().ok_or(E::Unpaired)?;
                if *h != hook {
                    return Err(E::Effect);
                }
                let (sites, mode) = match (action, obs) {
                    (Action::Scan { .. }, Observation::Scanned { loads, .. }) => {
                        (loads, Mode::Read)
                    }
                    (Action::Splice { from, to, .. }, Observation::Spliced { nodes, writes }) => {
                        for &id in nodes {
                            let mut row = current.owners.get(&id).ok_or(E::Source(id))?.clone();
                            let group = row.groups.get_mut(&hook).ok_or(E::Source(id))?;
                            if group.stamp.place != from {
                                return Err(E::Source(id));
                            }
                            if from != to {
                                group.stamp.revision =
                                    group.stamp.revision.checked_add(1).ok_or(E::Generation)?;
                                group.stamp.place = to;
                                invalidated.extend(group.cells.iter().map(|&(f, _)| (id, f)));
                            }
                            if destinations.insert(id, row).is_some() {
                                return Err(E::Duplicate(id));
                            }
                            selected.insert(id);
                        }
                        (writes, Mode::Write)
                    }
                    _ => return Err(E::Effect),
                };
                for &site in sites {
                    let u = uses.next().ok_or(E::Unpaired)?;
                    if u.site != site || u.mode != mode || u.stamp.hook != hook {
                        return Err(E::Effect);
                    }
                    let id = u.stamp.node;
                    if mode == Mode::Write {
                        invalidated.insert((id, u.field));
                    }
                    selected.insert(id);
                    accesses.push(Access {
                        allocation: id,
                        range: u.range,
                        mode,
                        field: Some((u.stamp, u.field, site)),
                    });
                }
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
                for (hook, g) in &owner.groups {
                    if drop.hooks.get(hook) != Some(&g.stamp) {
                        return Err(E::Generation);
                    }
                    invalidated.extend(g.cells.iter().map(|&(f, _)| (id, f)));
                }
                selected.insert(id);
                released.insert(id);
            }
        }
        let delta = ResourceDelta {
            flows: selected
                .iter()
                .map(|&source| Flow {
                    source,
                    destination: if released.contains(&source) {
                        None
                    } else {
                        destinations
                            .remove(&source)
                            .or_else(|| current.owners.get(&source).cloned())
                    },
                })
                .collect(),
            frame: current
                .owners
                .keys()
                .filter(|id| !selected.contains(id))
                .copied()
                .collect(),
            accesses,
            invalidated,
            returned_buffers: BTreeMap::new(),
        };
        ledger::record(&mut steps, at, &mut current, &expected, delta, &released, b)?;
    }
    if !current.owners.is_empty()
        || frames.next().is_some()
        || actions.next().is_some()
        || uses.next().is_some()
        || drops.next().is_some()
        || frees.next().is_some()
    {
        return Err(E::Unpaired);
    }
    Ok(Report {
        steps,
        logic_steps: start - b.remaining(),
    })
}

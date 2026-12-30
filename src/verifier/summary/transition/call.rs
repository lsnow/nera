//! Join an applied observation to one formal world. No substitution here is
//! used for transfer: these are the diagnostic records of a completed call.
use super::*;
use crate::verifier::{
    AbstractAllocationId as Id, AbstractProvenance, AbstractValue, MovePathState, ResourceState,
    VerifierFindingSite,
};
use crate::{ProgramVerification, VirLocation};
use std::collections::BTreeSet;

#[derive(Debug, PartialEq, Eq)]
pub struct Application<'a> {
    pub site: VirLocation,
    pub case_ordinal: usize,
    pub instance: &'a audit::WorldInstantiation,
    /// One actual per destination, including the selected member, not every
    /// node covered by the may-effect on an inductive footprint. IDs are
    /// local to this caller, not global across functions or previews.
    pub actuals: BTreeMap<&'a ResourceName, Id>,
    pub frame: Frame,
}

/// A diagnostic comparison of *visible* allocations, pointer/permission SSA
/// and loans outside the substituted footprint. Not a predicate-frame proof.
#[derive(Debug, PartialEq, Eq)]
pub enum Frame {
    /// No unique adjacent state pair; never pretend the frame was empty.
    Unpaired,
    Compared {
        unchanged: BTreeSet<Id>,
        changed: BTreeSet<Id>,
    },
}

fn provenance(v: &AbstractValue) -> Option<Id> {
    let p = match v {
        AbstractValue::Pointer(p) => p.provenance(),
        AbstractValue::Permission(t) => t.provenance(),
        _ => return None,
    };
    if let AbstractProvenance::Known(id) = p {
        Some(id)
    } else {
        None
    }
}

fn frame(
    before: &ResourceState,
    after: &ResourceState,
    world: &audit::WorldInstantiation,
) -> Frame {
    let footprint = world
        .resources
        .iter()
        .map(|s| s.allocation)
        .collect::<BTreeSet<_>>();
    let outside = |id: &Id| !footprint.contains(id);
    let mut unchanged = before
        .allocations()
        .keys()
        .filter(|id| outside(id))
        .copied()
        .collect::<BTreeSet<_>>();
    let mut changed = BTreeSet::new();
    for (a, b) in [(before, after), (after, before)] {
        for (&id, allocation) in a.allocations() {
            if outside(&id) && b.allocation(id) != Some(allocation) {
                changed.insert(id);
            }
        }
        for (&key, value) in a.values() {
            if let Some(id) = provenance(value).filter(outside)
                && b.value(key) != Some(value)
            {
                changed.insert(id);
            }
        }
        for (&key, loan) in a.loans() {
            if let AbstractProvenance::Known(id) = loan.provenance()
                && outside(&id)
                && b.loan(key) != Some(loan)
            {
                changed.insert(id);
            }
        }
    }
    unchanged.retain(|id| !changed.contains(id));
    Frame::Compared { unchanged, changed }
}

type Actuals<'a> = BTreeMap<&'a ResourceName, Id>;

fn check_stores(outcome: &Outcome<'_>, actuals: &Actuals<'_>, post: &ResourceState) -> Option<()> {
    for (&name, d) in &outcome.destinations {
        let Destination::Stored { buffer, key } = *d else {
            continue;
        };
        let id = *actuals.get(buffer)?;
        let storage = post.allocation(id)?;
        let MovePathState::Available(payload) = storage.resource_payload(key) else {
            return None;
        };
        let expected = AbstractProvenance::Known(*actuals.get(name)?);
        // Both finite and recursive packages reserve their stored tokens.
        // Inspect the real slot, not the type of the formal partition.
        let availability =
            match post.finite_storage_claims(id, key) + post.inductive_storage_claims(id, key) {
                0 => PermissionAvailability::Available,
                1 => PermissionAvailability::Consumed,
                _ => return None,
            };
        if payload.pointer().provenance() != expected
            || payload.permission().provenance() != expected
            || payload.permission().availability() != availability
        {
            return None;
        }
    }
    Some(())
}

fn bind<'a>(
    outcome: &Outcome<'a>,
    obs: &audit::CallObservation,
    world: &audit::WorldInstantiation,
) -> Option<Actuals<'a>> {
    if outcome.alternative != world.alternative
        || outcome.world.return_evidence != world.return_evidence
        || outcome.world.values.len() != world.results.len()
        || outcome.guard != world.guard
        || outcome.world.effects != world.effects
        || outcome.world.links != world.exit_links
        || !world.entry_links.is_empty()
    {
        return None;
    }
    // Whole, separate objects only in this first observation profile. A
    // repeated child formal denotes a set, never its first substitution.
    let mut seen = BTreeSet::new();
    let mut actuals = BTreeMap::new();
    let at = |slot: u32| provenance(world.results.get(slot as usize)?);
    let sizes = outcome
        .world
        .resources
        .iter()
        .map(|r| (&r.name, r.size))
        .collect::<BTreeMap<_, _>>();
    for s in &world.resources {
        if s.base != 0 || !seen.insert(s.allocation) {
            return None;
        }
        if let ResourceName::InductiveChild { parameter } = s.formal {
            let root = ResourceName::Input {
                parameter,
                payload_offsets: vec![],
            };
            if !matches!(
                (outcome.partition, outcome.destinations.get(&root)),
                (
                    Partition::Selection { .. } | Partition::Attachment { .. },
                    Some(Destination::Carried { .. } | Destination::Returned { .. })
                ) | (
                    Partition::Positions { .. },
                    Some(Destination::Stored { .. })
                )
            ) || sizes.get(&root) != Some(&s.size)
            {
                return None;
            }
            match outcome.destinations.get(&s.formal) {
                Some(Destination::Returned { pointer, .. }) if at(*pointer)? == s.allocation => {}
                _ => continue,
            }
        }
        let (&name, &size) = sizes.get_key_value(&s.formal)?;
        if size != s.size || actuals.insert(name, s.allocation).is_some() {
            return None;
        }
    }
    if let Partition::Attachment { occupied, .. } = outcome.partition {
        let children = world
            .resources
            .iter()
            .filter(|s| matches!(s.formal, ResourceName::InductiveChild { .. }))
            .count();
        if (children != 0) != occupied
            || world.resources.iter().any(
                |s| matches!(s.formal,ResourceName::InductiveChild { parameter } if parameter != 0),
            )
        {
            return None;
        }
    }
    for (&name, d) in &outcome.destinations {
        let id = *actuals.get(name)?;
        match *d {
            Destination::Returned {
                pointer,
                permission,
            } if at(pointer)? != id || at(permission)? != id => return None,
            Destination::Restored {
                permission, view, ..
            } => {
                if at(permission)? != id {
                    return None;
                }
                if let Some(v) = view
                    && (at(v.pointer)? != id || at(v.permission)? != id)
                {
                    return None;
                }
            }
            Destination::Storage { permission } if at(permission)? != id => return None,
            _ => {}
        }
        if let ResourceName::Input {
            parameter,
            payload_offsets,
        } = name
            && payload_offsets.is_empty()
        {
            let argument = obs.arguments.get(*parameter)?.1.as_ref()?;
            if provenance(argument)? != id {
                return None;
            }
        }
    }
    Some(actuals)
}

// This product has no selector, scalar guard, fresh binder or release.
// Entry-cell equations can still eliminate individual private exits.
pub(in crate::verifier) fn stored_product(abi: &VirAbiSignature, outcomes: &[Outcome<'_>]) -> bool {
    !abi.parameters().is_empty()
        && abi.results().len() == 1
        && abi.parameters().iter().chain(abi.results()).all(|b| {
            b.interface().transfer == crate::VirInterfaceTransfer::Move
                && b.value().is_indirect_aggregate()
        })
        && !outcomes.is_empty()
        && outcomes.iter().all(|o| {
            o.partition == Partition::Ordinary
                && o.guard.is_empty()
                && o.destinations.iter().all(|(name, d)| {
                    matches!(name, ResourceName::Input { .. })
                        && matches!(d, Destination::Stored { .. } | Destination::Storage { .. })
                })
        })
}

/// Project the ordered subsequence actually installed by closed-body transfer.
/// The audit must match every row, but never chooses a row. `project` already
/// established that every formal return evidence occurs exactly once.
pub(in crate::verifier) fn selected<'a, 'b>(
    outcomes: &'a [Outcome<'b>],
    exits: &[usize],
    worlds: &[audit::WorldInstantiation],
) -> Option<Vec<&'a Outcome<'b>>> {
    if exits.is_empty() || exits.len() != worlds.len() {
        return None;
    }
    let mut remaining = outcomes.iter();
    exits
        .iter()
        .zip(worlds)
        .map(|(&exit, w)| {
            let formal = remaining.find(|o| o.world.return_evidence == exit)?;
            (exit == w.return_evidence && formal.alternative == w.alternative).then_some(formal)
        })
        .collect()
}

pub(super) fn collect<'a>(
    report: &'a ProgramVerification,
    body: &FunctionSummary,
    abi: &VirAbiSignature,
    outcomes: &[Outcome<'a>],
) -> Result<Vec<Application<'a>>, Error> {
    let mut calls = vec![];
    let stored = stored_product(abi, outcomes);
    let index = outcomes
        .iter()
        .map(|o| ((o.alternative, o.world.return_evidence), o))
        .collect::<BTreeMap<_, _>>();
    for (caller, verified) in report.functions() {
        for call in &verified.summary().call_uses {
            let obs = &call.observation;
            if call.outcome != CallSummaryOutcome::Applied
                || obs.dependency.as_ref() != Some(&body.binding)
            {
                continue;
            }
            let Some(VerifierFindingSite::Runtime(
                site @ VirLocation::Instruction {
                    function,
                    block,
                    ordinal,
                },
            )) = obs.finding.map(|f| f.site())
            else {
                return Err(Error::Application);
            };
            if function != *caller || obs.mapping_loss.is_some() || obs.worlds.is_empty() {
                return Err(Error::Application);
            }
            let b = verified.cfg().block(block).ok_or(Error::Application)?;
            let i = usize::try_from(ordinal).map_err(|_| Error::Application)?;
            let states = b.instruction_conditional_states();
            let before = if i == 0 {
                b.entry_conditional_state()
            } else {
                states.get(i - 1).ok_or(Error::Application)?
            };
            let after = states.get(i).ok_or(Error::Application)?;
            let raw = if stored {
                let transfer = b
                    .indirect_transfer(i, obs.case_ordinal)
                    .ok_or(Error::Application)?;
                if transfer.before.path_condition() != &obs.guard {
                    return Err(Error::Application);
                }
                let rows =
                    selected(outcomes, transfer.exits, &obs.worlds).ok_or(Error::Application)?;
                Some((transfer, rows))
            } else {
                None
            };
            for (ordinal, instance) in obs.worlds.iter().enumerate() {
                let (outcome, pair) = if let Some((transfer, rows)) = &raw {
                    (
                        rows[ordinal],
                        Some((transfer.before, &transfer.outcomes[ordinal])),
                    )
                } else {
                    let &outcome = index
                        .get(&(instance.alternative, instance.return_evidence))
                        .ok_or(Error::Application)?;
                    let pair = if matches!(
                        outcome.partition,
                        Partition::Selection { .. } | Partition::Attachment { .. }
                    ) && *caller != body.binding.function
                    {
                        let a = before
                            .cases()
                            .get(obs.case_ordinal)
                            .ok_or(Error::Application)?;
                        let row = b
                            .direct_transfer(i, obs.case_ordinal, a)
                            .ok_or(Error::Application)?;
                        let (exit, post) = row.get(ordinal).ok_or(Error::Application)?;
                        if !verified.cfg().closure_audited()
                            || obs.worlds.len() != row.len()
                            || *exit != instance.return_evidence
                            || a.path_condition() != &obs.guard
                        {
                            return Err(Error::Application);
                        }
                        Some((a, post))
                    } else {
                        match (before.cases(), after.cases(), obs.worlds.len()) {
                            ([a], [b], 1)
                                if before.is_precise()
                                    && after.is_precise()
                                    && obs.case_ordinal == 0
                                    && a.path_condition() == &obs.guard =>
                            {
                                Some((a, b))
                            }
                            _ => None,
                        }
                    };
                    (outcome, pair)
                };
                let actuals = bind(outcome, obs, instance).ok_or(Error::Application)?;
                let frame = if let Some((a, b)) = pair {
                    check_stores(outcome, &actuals, b).ok_or(Error::Application)?;
                    frame(a, b, instance)
                } else {
                    Frame::Unpaired
                };
                calls.push(Application {
                    site,
                    case_ordinal: obs.case_ordinal,
                    instance,
                    actuals,
                    frame,
                });
            }
        }
    }
    Ok(calls)
}

#[cfg(test)]
#[test]
fn branched_refolds_require_the_exact_selected_subsequence_even_for_equal_results() {
    for key in [14, 15] {
        let v = super::tests::preview(
            "binder",
            &branched::provider(key),
            "reader",
            branched::READER,
        );
        let functions = v.verification().unwrap().functions();
        let call = functions
            .values()
            .flat_map(|f| &f.summary().call_uses)
            .find(|c| c.symbol == "binder::flip")
            .unwrap();
        let obs = &call.observation;
        let id = obs.dependency.as_ref().unwrap().function;
        let t = observe(&v, id).unwrap();
        let exits = if key == 14 { &[0, 1][..] } else { &[1][..] };
        let check = |worlds: &[_]| selected(&t.outcomes, exits, worlds).is_some();
        assert!(check(&obs.worlds));
        let mut bad = obs.worlds.clone();
        bad.pop();
        assert!(!check(&bad));
        bad.push(obs.worlds[0].clone());
        bad.last_mut().unwrap().return_evidence = 0;
        assert!(!check(&bad));
        bad = obs.worlds.clone();
        bad[0].alternative += 1;
        assert!(!check(&bad));
        if key == 14 {
            bad = obs.worlds.clone();
            bad.reverse();
            assert!(!check(&bad));
            assert!(selected(&t.outcomes, &[1, 0], &bad).is_none());
            bad[1] = bad[0].clone();
            assert!(selected(&t.outcomes, &[1, 1], &bad).is_none());
        }
    }
}

#[cfg(test)]
#[test]
fn repeated_formal_members_need_the_frozen_substitution_not_just_an_id_set() {
    let v = super::tests::preview(
        "nursery",
        include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../spec/cases/modules/intrusive/garden.nera"),
    );
    let rt = v.validated_unit().unwrap().runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap();
    let t = observe(&v, f.id).unwrap();
    let a = &t.applications[0];
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = a.site
    else {
        panic!()
    };
    let functions = v.verification().unwrap().functions();
    let caller = &functions[&function];
    let obs = caller
        .summary()
        .call_uses
        .iter()
        .map(|c| &c.observation)
        .find(|o| o.dependency.as_ref() == Some(t.binding))
        .unwrap();
    let w = a.instance;
    let outcome = &t.outcomes[w.return_evidence];
    let mut changed = w.clone();
    changed.resources.swap(1, 2);
    assert_ne!(w, &changed);
    // The read-only diagnostic projection compares sets, not traversal order.
    assert_eq!(bind(outcome, obs, &changed).unwrap(), a.actuals);
    let i = ordinal as usize;
    let b = rt
        .functions
        .iter()
        .find(|c| c.id == function)
        .unwrap()
        .blocks
        .iter()
        .find(|b| b.id == block)
        .unwrap();
    let crate::VirInstruction::Call {
        arguments, results, ..
    } = &b.instructions[i].instruction
    else {
        panic!()
    };
    let states = caller
        .cfg()
        .block(block)
        .unwrap()
        .instruction_conditional_states();
    let matches = |instance| {
        matches_instance(
            functions[&f.id].summary(),
            &states[i - 1].cases()[0],
            &states[i].cases()[0],
            arguments,
            results,
            instance,
        )
    };
    assert!(matches(w));
    assert!(!matches(&changed));
}

#[cfg(test)]
#[test]
fn a_foreign_substitution_or_changed_frame_is_not_a_matching_observation() {
    let v = super::tests::preview(
        "relocate",
        include_str!("../../../../spec/cases/modules/intrusive/relocate.nera"),
        "rehome",
        include_str!("../../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    let f = v
        .validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let t = observe(&v, f.id).unwrap();
    let call = &t.applications[0];
    let w = call.instance;
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = call.site
    else {
        panic!()
    };
    let caller = &v.verification().unwrap().functions()[&function];
    let obs = caller
        .summary()
        .call_uses
        .iter()
        .map(|c| &c.observation)
        .find(|o| o.worlds.first().is_some_and(|a| std::ptr::eq(a, w)))
        .unwrap();
    let outcome = &t.outcomes[4];
    for fault in 0..6 {
        let mut wrong = w.clone();
        match fault {
            0 => wrong.resources[0].allocation = wrong.resources[1].allocation,
            1 => wrong.resources[1].size += 1,
            2 => wrong.resources[2].base += 1,
            3 => wrong.resources[2].formal = ResourceName::Fresh(0),
            4 => wrong.return_evidence = 3,
            _ => wrong.results[1] = obs.arguments[1].1.unwrap(),
        }
        assert!(bind(outcome, obs, &wrong).is_none());
    }
    let Frame::Compared { unchanged, .. } = &call.frame else {
        panic!()
    };
    let foreign = *unchanged.first().unwrap();
    let states = caller
        .cfg()
        .block(block)
        .unwrap()
        .instruction_conditional_states();
    let before = &states[ordinal as usize - 1].cases()[0];
    let mut after = states[ordinal as usize].cases()[0].clone();
    assert_eq!(frame(before, &after, w), call.frame);
    after
        .allocation_mut(foreign)
        .unwrap()
        .set_liveness(LivenessState::Dead);
    assert!(
        matches!(frame(before,&after,w),Frame::Compared{changed,..} if changed==[foreign].into())
    );
}

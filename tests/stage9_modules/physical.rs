//! III.3: zero authority from a proposed change or a matching diagnostic.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::VerificationPreview,
    verifier::{
        algebra::{self, Carrier, Failure as A},
        proof::physical::{self as p, Failure as F, Target},
    },
};
use transitions::{id, linked};

pub(super) fn audited(
    v: &VerificationPreview,
    f: VirFunctionId,
    t: Target<'_>,
    old: Option<&algebra::Report>,
) -> (p::Derivation, p::Judgment) {
    let g = p::goal(v, f, t, &mut LogicBudget::default()).unwrap();
    let d = p::propose(&g, &mut LogicBudget::default()).unwrap();
    let j = p::check(v, f, t, &d, &mut LogicBudget::default()).unwrap();
    assert_eq!(j.steps(), d.steps);
    assert!(g.points().eq(j.steps().iter().map(|s| s.point)));
    let cost = j.logic_steps();
    eprintln!(
        "physical {f:?} {:?}: {cost} units; {} steps",
        j.steps()[0].point,
        j.steps().len()
    );
    for short in [0, 1] {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - cost + short).unwrap();
        let result = p::check(v, f, t, &d, &mut b);
        if short == 0 {
            assert_eq!(result.as_ref(), Ok(&j));
        } else {
            assert_eq!(result, Err(F::Budget));
        }
    }
    if let Some(old) = old {
        assert_eq!(old.steps.len(), j.steps().len());
        for (i, s) in old.steps.iter().enumerate() {
            let (input, output) = &j.endpoints()[i];
            assert_eq!(&s.input, input);
            assert_eq!(j.steps()[i].delta, s.delta);
            let mut owners = s.input.owners.clone();
            for flow in &s.delta.flows {
                owners.remove(&flow.source).unwrap();
                if let Some(row) = &flow.destination {
                    owners.insert(flow.source, row.clone());
                }
            }
            assert_eq!(output.owners, owners);
            assert_eq!(output.buffers, s.delta.returned_buffers);
            assert_eq!(output.loans, input.loans);
            if matches!(t, Target::Fields { .. }) {
                assert_eq!(
                    output,
                    &old.steps
                        .get(i + 1)
                        .map(|s| s.input.clone())
                        .unwrap_or_default()
                );
            } else {
                assert!(output.facts.is_empty());
            }
        }
    }
    (d, j)
}
#[test]
fn unpaired_is_not_a_zero_step_physical_proof() {
    let session = CompilerSession::modules(
        db(&[("bump", BUMP), ("app", ARENA)]),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let v = session.verify("app").unwrap();
    let f = id(&v, "bump::reserve");
    assert_eq!(
        p::goal(&v, f, Target::Calls, &mut LogicBudget::default()),
        Err(F::Source(A::Unpaired))
    );
}

#[test]
fn actual_group_folds_and_caller_slots_preserve_each_source() {
    linked(
        (
            "splice",
            include_str!("../../spec/cases/modules/intrusive/splice.nera"),
        ),
        (
            "exchange",
            include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        "insert",
        SealedExit::PackageMerged,
        |v, _| {
            for name in ["splice::remove", "splice::insert"] {
                let f = id(v, name);
                let (d, proof) = audited(v, f, Target::Repartition, None);
                let split = name == "splice::remove";
                // The cut must be a single component, not just a pair of
                // equivalent heap snapshots. Charge the domain check too.
                assert_eq!(proof.logic_steps(), if split { 128 + 13 } else { 115 + 10 });
                let [(input, output)] = proof.endpoints() else {
                    panic!()
                };
                let holders = |fp: &algebra::ResourceFootprint| {
                    fp.owners
                        .values()
                        .map(|row| {
                            assert!(matches!(row.carrier, Carrier::Direct(_)));
                            let algebra::Seal::Finite { holder, .. } = row.seal else {
                                panic!()
                            };
                            holder
                        })
                        .collect::<std::collections::BTreeSet<_>>()
                        .len()
                };
                assert_eq!(
                    (holders(input), holders(output)),
                    if split { (1, 2) } else { (2, 1) }
                );
                for (key, row) in &input.owners {
                    assert_eq!(row.carrier, output.owners[key].carrier);
                }
                let [group] = d.steps.as_slice() else {
                    panic!()
                };
                let p::Point::Group { first, count } = group.point else {
                    panic!()
                };
                assert_eq!(
                    (first.instance, count),
                    if split { (Some(41), 2) } else { (Some(44), 1) }
                );
                let g = p::goal(v, f, Target::Repartition, &mut LogicBudget::default()).unwrap();
                let run = |proof: &p::Derivation| {
                    p::check(
                        v,
                        f,
                        Target::Repartition,
                        proof,
                        &mut LogicBudget::default(),
                    )
                };
                // Reassociate the separating product. Consume the same three
                // original leaves in a different order, not a different route.
                let mut alt = g.candidate(d.steps.clone());
                alt.steps[0].delta.flows.reverse();
                assert_eq!(run(&alt).unwrap().endpoints(), proof.endpoints());
                let mut bad = d.clone();
                let flows = &mut bad.steps[0].delta.flows;
                flows[2] = flows[0].clone();
                assert!(matches!(
                    run(&bad),
                    Err(F::Step {
                        reason: A::Duplicate(_),
                        ..
                    })
                ));
                let mut bad = d.clone();
                let fake = AbstractAllocationId::External(u32::MAX);
                bad.steps[0].delta.flows[2].source = fake;
                assert_eq!(
                    run(&bad),
                    Err(F::Step {
                        index: 0,
                        reason: A::Source(fake)
                    })
                );
                let mut bad = d.clone();
                let final_flow = bad.steps[0].delta.flows.last_mut().unwrap();
                final_flow.destination = None;
                assert!(matches!(
                    run(&bad),
                    Err(F::Step {
                        reason: A::Release(_),
                        ..
                    })
                ));
                let old = algebra::calls(v, f, &mut LogicBudget::default()).unwrap();
                let (calls, proof) = audited(v, f, Target::Calls, Some(&old));
                assert_eq!(proof.logic_steps(), if split { 852 } else { 480 });
                let mut bad = calls.clone();
                let last = bad.steps.pop().unwrap();
                assert_eq!(
                    p::check(v, f, Target::Calls, &bad, &mut LogicBudget::default()),
                    Err(F::Missing(last.point))
                );
                let mut bad = calls.clone();
                let p::Point::Call { exit, .. } = &mut bad.steps[0].point else {
                    panic!()
                };
                *exit = usize::MAX;
                assert_eq!(
                    p::check(v, f, Target::Calls, &bad, &mut LogicBudget::default()),
                    Err(F::Site(0))
                );
                let mut bad = calls.clone();
                let gone = bad.steps[0].delta.frame.pop_first().unwrap();
                assert_eq!(
                    p::check(v, f, Target::Calls, &bad, &mut LogicBudget::default()),
                    Err(F::Step {
                        index: 0,
                        reason: A::Source(gone)
                    })
                );
                // An extra identity flow preserves both endpoints but changes
                // the actual domain. It is not the original call's frame.
                bad.steps[0].delta.flows.push(algebra::Flow {
                    source: gone,
                    destination: Some(proof.endpoints()[0].0.owners[&gone].clone()),
                });
                assert_eq!(
                    p::check(v, f, Target::Calls, &bad, &mut LogicBudget::default()),
                    Err(F::Step {
                        index: 0,
                        reason: A::Effect
                    })
                );
                assert_eq!(
                    p::check(v, f, Target::Calls, &d, &mut LogicBudget::default()),
                    Err(F::Site(0))
                );
                assert!(
                    proof
                        .steps()
                        .iter()
                        .all(|s| s.delta.flows.len() == 3 && s.delta.frame.len() == 3)
                );
            }
        },
    );
}
#[test]
fn attached_generation_and_result_buffer_are_not_swappable_roots() {
    linked(
        (
            "nursery",
            include_str!("../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        (
            "garden",
            include_str!("../../spec/cases/modules/intrusive/garden.nera"),
        ),
        "graft",
        SealedExit::TreeTransferred,
        |v, _| {
            let f = id(v, "nursery::graft");
            let old = algebra::calls(v, f, &mut LogicBudget::default()).unwrap();
            let (d, j) = audited(v, f, Target::Calls, Some(&old));
            let mut bad = d.clone();
            let mut roots = bad.steps[0]
                .delta
                .flows
                .iter_mut()
                .filter_map(|f| f.destination.as_mut())
                .filter(|r| matches!(r.carrier, Carrier::Stored(..)));
            let (a, z) = (roots.next().unwrap(), roots.next().unwrap());
            std::mem::swap(&mut a.carrier, &mut z.carrier);
            assert!(matches!(
                p::check(v, f, Target::Calls, &bad, &mut LogicBudget::default()),
                Err(F::Step {
                    reason: A::Destination(_),
                    ..
                })
            ));
            assert_eq!(j.logic_steps(), 3188);
            let (input, output) = &j.endpoints()[0];
            assert_eq!(output.owners.len(), 6);
            let run = |proof: &p::Derivation| {
                p::check(v, f, Target::Calls, proof, &mut LogicBudget::default())
            };
            let mut bad = d.clone();
            let flows = &mut bad.steps[0].delta.flows;
            let child = flows
                .iter()
                .position(|f| {
                    matches!(input.owners[&f.source].carrier, Carrier::Attached { .. })
                        && output.owners[&f.source].carrier != input.owners[&f.source].carrier
                })
                .unwrap();
            let id = flows[child].source;
            flows[child].destination.as_mut().unwrap().carrier = input.owners[&id].carrier;
            assert_eq!(
                run(&bad),
                Err(F::Step {
                    index: 0,
                    reason: A::Destination(id)
                })
            );
            bad.steps[0].delta.flows.remove(child);
            assert_eq!(
                run(&bad),
                Err(F::Step {
                    index: 0,
                    reason: A::Source(id)
                })
            );
            let mut bad = d.clone();
            let buffer = *input.buffers.keys().next().unwrap();
            assert!(!input.owners.contains_key(&buffer) && !output.owners.contains_key(&buffer));
            bad.steps[0].delta.flows[0].source = buffer;
            assert_eq!(
                run(&bad),
                Err(F::Step {
                    index: 0,
                    reason: A::Source(buffer)
                })
            );
            let mut bad = d.clone();
            bad.steps[0].delta.returned_buffers.clear();
            assert_eq!(
                run(&bad),
                Err(F::Step {
                    index: 0,
                    reason: A::Storage
                })
            );
            assert_eq!(run(&d), Ok(j));
        },
    );
}

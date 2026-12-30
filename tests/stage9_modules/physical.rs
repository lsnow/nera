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
#[path = "../support/branched_binder.rs"]
mod branched;

#[test]
fn branched_refolds_replay_each_input_and_private_exit_with_the_same_live_frame() {
    use algebra::Boundary;
    let client = branched::READER;
    let console = caller("reader", client, "main");
    let original = provider("binder", include_str!("../support/binder.nera"));
    let app = console.verify_caller("reader", &[original.root()]).unwrap();
    for (key, exits, cost) in [(14, &[0usize, 1][..], 1537), (15, &[1][..], 1085)] {
        let rows = exits.len() * 2;
        let lib = branched::provider(key);
        let signed = provider("binder", &lib);
        assert_eq!(
            app.check_reuse(&console, &[signed.root()]),
            Ok(ReuseKind::Exact)
        );
        let full = CompilerSession::modules(
            db(&[("binder", &lib), ("reader", client)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        assert!(matches!(
            full.link_application(&app, &[], &[&original]),
            Err(LinkError::Input(_))
        ));
        let link = full.link_application(&app, &[], &[&signed]).unwrap();
        let checked = link.checked_protocols().unwrap();
        assert_eq!(
            (checked.sites, checked.observations, checked.logic_steps),
            (7, 12, cost)
        );
        assert_eq!(link.delivery_steps(), 54);
        let v = link.preview();
        let f = id(v, "binder::flip");
        let report = super::algebra::exact(|b| algebra::calls(v, f, b));
        assert_eq!((report.steps.len(), report.logic_steps), (rows, 226 * rows));
        assert!(checked.conservation.iter().any(
            |(k, c)| matches!(k,InterfaceDeclarationIdentity::Named{name,..} if name=="flip")
                && *c == (rows, report.logic_steps)
        ));
        let (proof, judgment) = audited(v, f, Target::Calls, Some(&report));
        for (i, step) in report.steps.iter().enumerate() {
            let Boundary::ApplicationWorld {
                site,
                case,
                outcome,
            } = step.at
            else {
                panic!()
            };
            assert_eq!((case, outcome), (i / exits.len(), i % exits.len()));
            let p::Point::Call {
                site: s,
                alternative,
                exit,
            } = proof.steps[i].point
            else {
                panic!()
            };
            assert_eq!(
                (s.location, s.case, alternative, exit),
                (site, case, 0, exits[outcome])
            );
            assert_eq!((step.delta.frame.len(), step.delta.flows.len()), (3, 3));
            let (before, after) = &judgment.endpoints()[i];
            for id in &step.delta.frame {
                assert_eq!(before.owners[id], after.owners[id]);
            }
        }
        // Even identical physical endpoints do not authorize exchanging
        // derivations across either axis, or omitting a repeated return.
        assert!(
            judgment
                .endpoints()
                .windows(2)
                .all(|pair| pair[0] == pair[1])
        );
        for j in 1..rows {
            let mut wrong = proof.clone();
            wrong.steps.swap(0, j);
            assert!(matches!(
                p::check(v, f, Target::Calls, &wrong, &mut LogicBudget::default()),
                Err(F::Site(0))
            ));
        }
        let mut partial = proof.clone();
        partial.steps.pop();
        assert!(matches!(
            p::check(v, f, Target::Calls, &partial, &mut LogicBudget::default()),
            Err(F::Missing(_))
        ));
        link.replay(&full).unwrap();
        assert_eq!(
            interpret(link.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn selected_lifetimes_bind_disjoint_births_and_nonconsecutive_retirements_at_one_site() {
    use nera::interface_contract::EffectTarget;
    let reader = include_str!("../support/reader.nera");
    let original = provider("binder", include_str!("../support/binder.nera"));
    let local = caller("reader", reader, "main");
    let app = local.verify_caller("reader", &[original.root()]).unwrap();
    for (key, value, steps) in [(14, 15, 210), (15, 42, 203)] {
        let lib = branched::births(key);
        let signed = provider("binder", &lib);
        assert_eq!(signed.root().effects(), original.root().effects());
        let (_, effect) = signed
            .root()
            .effects()
            .iter()
            .find(
                |(k, _)| matches!(k,InterfaceDeclarationIdentity::Named{name,..} if name=="start"),
            )
            .unwrap();
        assert_eq!(
            effect.may_write,
            [EffectTarget::Fresh, EffectTarget::ResultBuffer(0)]
                .into_iter()
                .collect()
        );
        assert!(effect.may_read.is_empty() && effect.may_free.is_empty());
        assert_eq!(
            app.check_reuse(&local, &[signed.root()]),
            Ok(ReuseKind::Exact)
        );
        let full = CompilerSession::modules(
            db(&[("binder", &lib), ("reader", reader)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        assert!(matches!(
            full.link_application(&app, &[], &[&original]),
            Err(LinkError::Input(_))
        ));
        let link = full.link_application(&app, &[], &[&signed]).unwrap();
        let audit = link.checked_protocols().unwrap();
        assert_eq!(
            (
                link.delivery_steps(),
                audit.sites,
                audit.observations,
                audit.logic_steps
            ),
            (45, 3, 5, 543)
        );
        assert_eq!(
            audit.conservation.values().copied().collect::<Vec<_>>(),
            [(2, 163), (2, 318), (1, 38)]
        );
        let v = link.preview();
        let main = &v.verification().unwrap().functions()[&id(v, "reader::main")];
        let close = main
            .summary()
            .call_uses
            .iter()
            .filter(|c| c.symbol == "binder::close")
            .map(|c| &c.observation)
            .collect::<Vec<_>>();
        assert_eq!(close.len(), 2);
        assert_eq!(close[0].instance_site, close[1].instance_site);
        for (case, exits) in [&[0, 1, 3][..], &[1, 3][..]].into_iter().enumerate() {
            assert_eq!(close[case].case_ordinal, case);
            assert!(
                close[case]
                    .worlds
                    .iter()
                    .map(|w| w.return_evidence)
                    .eq(exits.iter().copied())
            );
        }
        assert_eq!(
            link.replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .logic_steps,
            37
        );
        link.replay(&full).unwrap();
        let x = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(x.values(), [VirRuntimeValue::U64(value)]);
        assert_eq!(x.steps(), steps);
    }
}

#[test]
fn joined_products_keep_disjoint_allocation_sites_through_one_factory_return() {
    let reader = include_str!("../support/reader.nera");
    let local = caller("reader", reader, "main");
    let original = provider("binder", include_str!("../support/binder.nera"));
    let app = local.verify_caller("reader", &[original.root()]).unwrap();
    for (key, same, answer, steps, route) in [
        (14, false, 15, 221, 543),
        (15, false, 42, 213, 543),
        (14, true, 42, 213, 512),
    ] {
        let lib = branched::joined(key, same);
        let signed = provider("binder", &lib);
        assert_eq!(
            app.check_reuse(&local, &[signed.root()]),
            Ok(ReuseKind::Exact)
        );
        let full = CompilerSession::modules(
            db(&[("reader", reader), ("binder", &lib)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        assert!(matches!(
            full.link_application(&app, &[], &[&original]),
            Err(LinkError::Input(_))
        ));
        let link = full.link_application(&app, &[], &[&signed]).unwrap();
        let audit = link.checked_protocols().unwrap();
        assert_eq!(
            (
                link.delivery_steps(),
                audit.sites,
                audit.observations,
                audit.logic_steps
            ),
            (45, 3, 5, route)
        );
        let v = link.preview();
        let bodies = v.verification().unwrap().functions();
        for name in [
            "binder::start",
            "binder::flip",
            "binder::close",
            "reader::main",
        ] {
            let cfg = bodies[&id(v, name)].cfg();
            assert!(cfg.closure_audited() && cfg.loop_blocks().is_empty());
        }
        let cfg = bodies[&id(v, "binder::start")].cfg();
        let [a, b] = cfg.returns() else { panic!() };
        assert_eq!(a.block(), b.block());
        assert_eq!([a.case_ordinal(), b.case_ordinal()], [0, 1]);
        let call = id(v, "binder::flip");
        let r = super::algebra::exact(|budget| algebra::calls(v, call, budget));
        let [first, second] = r.steps.as_slice() else {
            panic!()
        };
        assert_ne!(first.at, second.at);
        assert_eq!(first.delta.flows.len(), 3);
        assert_eq!(second.delta.flows.len(), 3);
        assert!(
            first
                .input
                .owners
                .keys()
                .all(|id| !second.input.owners.contains_key(id))
        );
        audited(v, call, Target::Calls, Some(&r));
        link.replay(&full).unwrap();
        let x = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(x.values(), [VirRuntimeValue::U64(answer)]);
        assert_eq!(x.steps(), steps);
    }
}

#[test]
fn joined_products_require_enough_closure_work_even_without_a_backedge() {
    use nera::{
        CfgAnalysisConfig, CfgAnalysisError, VerificationError, session::SessionRequest,
        verification::PreviewFailure,
    };
    let lib = branched::joined(14, false);
    for limit in [0, 3105, 3106] {
        let request = SessionRequest {
            analysis: CfgAnalysisConfig {
                max_closure_audit_steps: limit,
                ..Default::default()
            },
            ..Default::default()
        };
        let full = CompilerSession::modules(
            db(&[
                ("binder", &lib),
                ("reader", include_str!("../support/reader.nera")),
            ]),
            request,
            "reader::main",
        )
        .unwrap();
        let v = full.verify("reader").unwrap();
        if limit == 3106 {
            assert!(v.is_checked());
        } else {
            assert!(
                matches!(v.failure(),Some(PreviewFailure::Verification(VerificationError::Cfg{error:CfgAnalysisError::ClosureAuditBudgetExceeded{limit:n},..})) if *n==limit)
            );
            assert!(v.verification().is_none());
        }
    }
}

#[test]
fn joined_products_distinguish_case_collapse_from_a_missing_raw_table() {
    use nera::{
        CfgAnalysisError, ResourceJoinError, VerificationError, verification::PreviewFailure,
    };
    let lib = branched::births(14);
    let signed = provider("binder", &lib);
    for (n, inputs, outcomes, distinct) in [(2, 0, 0, 0), (3, 12, 30, 18), (4, 16, 40, 24)] {
        let mut reader = include_str!("../support/reader.nera")
            .split_once('{')
            .unwrap()
            .0
            .to_owned();
        reader.push('{');
        for i in 0..n {
            reader += &format!("let a{i}=start();");
        }
        for i in 0..n {
            reader += &format!("let b{i}=flip(a{i});");
        }
        for i in (0..n).rev() {
            reader += &format!("let c{i}=close(b{i});");
        }
        reader += "return c0;}";
        let app = caller("reader", &reader, "main")
            .verify_caller("reader", &[signed.root()])
            .unwrap();
        let full = CompilerSession::modules(
            db(&[("reader", &reader), ("binder", &lib)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        let linked = full.link_application(&app, &[], &[&signed]);
        if n == 2 {
            let link = linked.unwrap();
            let audit = link.checked_protocols().unwrap();
            assert_eq!(
                (audit.sites, audit.observations, audit.logic_steps),
                (6, 21, 2756)
            );
            assert_eq!(
                audit.conservation.values().copied().collect::<Vec<_>>(),
                [(10, 871), (8, 1688), (3, 138)]
            );
            continue;
        }
        assert!(matches!(linked, Err(LinkError::ClosedVerification)));
        let v = full.verify("reader").unwrap();
        assert!(!v.is_checked());
        let Some(PreviewFailure::Verification(VerificationError::Cfg {
            function,
            error:
                CfgAnalysisError::CaseCollapse {
                    block,
                    index,
                    inputs: i,
                    outcomes: o,
                    distinct: d,
                    limit: 16,
                    error: ResourceJoinError::PredicateStateMismatch,
                },
        })) = v.failure()
        else {
            panic!("{:?}", v.failure())
        };
        assert_eq!((*i, *o, *d), (inputs, outcomes, distinct));
        let caller = v
            .validated_unit()
            .unwrap()
            .runtime()
            .functions
            .iter()
            .find(|f| f.id == *function)
            .unwrap();
        let bb = caller.blocks.iter().find(|b| b.id == *block).unwrap();
        assert!(
            matches!(&bb.instructions[*index].instruction,nera::VirInstruction::Call{target,..} if target.symbol=="binder::close")
        );
    }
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
fn single_linked_refolds_check_declaration_changes_and_permutations_as_products() {
    linked(
        (
            "chain",
            include_str!("../../spec/cases/modules/intrusive/chain.nera"),
        ),
        (
            "client",
            include_str!("../../spec/cases/modules/intrusive/client.nera"),
        ),
        "rotate",
        SealedExit::PackageReturned,
        |v, _| {
            for (name, order) in [
                ("take_front", [0, 1, 2]),
                ("append", [0, 2, 1]),
                ("rotate", [0, 2, 1]),
            ] {
                let f = id(v, &format!("chain::{name}"));
                let (mut d, proof) = audited(v, f, Target::Repartition, None);
                let [(before, after)] = proof.endpoints() else {
                    panic!()
                };
                assert_eq!(before.owners.len(), 3);
                for (original, owner) in &before.owners {
                    let delivered = &after.owners[original];
                    let algebra::Seal::Finite {
                        predicate: src,
                        index: i,
                        ..
                    } = owner.seal
                    else {
                        panic!()
                    };
                    let algebra::Seal::Finite {
                        predicate: dst,
                        index: j,
                        ..
                    } = delivered.seal
                    else {
                        panic!()
                    };
                    assert_eq!(owner.carrier, delivered.carrier);
                    assert_eq!(i, order[j]);
                    assert_eq!(src == dst, name == "rotate");
                }
                let [s] = d.steps.as_mut_slice() else {
                    panic!()
                };
                assert!(matches!(s.point, p::Point::Group { count: 1, .. }));
                let [_, a, b] = s.delta.flows.as_mut_slice() else {
                    panic!()
                };
                std::mem::swap(&mut a.destination, &mut b.destination);
                assert!(
                    p::check(v, f, Target::Repartition, &d, &mut LogicBudget::default()).is_err()
                );
            }
        },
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

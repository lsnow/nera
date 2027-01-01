use super::*;

use boundary::branched;

#[test]
fn branched_refolds_preserve_the_installed_exits_before_deduplication() {
    for (key, exits) in [(14, &[0usize, 1][..]), (15, &[1][..])] {
        let v = preview(
            "binder",
            &branched::provider(key),
            "reader",
            branched::READER,
        );
        let unit = v.validated_unit().unwrap();
        let rt = unit.runtime();
        let report = v.verification().unwrap();
        let id = rt
            .functions
            .iter()
            .find(|f| f.name == "binder::flip")
            .unwrap()
            .id;
        let t = boundary::observe(&v, id).unwrap();
        assert_eq!(
            (t.outcomes.len(), t.applications.len()),
            (2, 2 * exits.len())
        );
        let site = t.applications[0].site;
        let VirLocation::Instruction {
            function,
            block,
            ordinal,
        } = site
        else {
            panic!()
        };
        let i = ordinal as usize;
        let cfg = report.functions()[&function].cfg().block(block).unwrap();
        let states = cfg.instruction_conditional_states();
        assert_eq!(
            (states[i - 1].cases().len(), states[i].cases().len()),
            (2, 2)
        );
        let program = unit.resolve().unwrap();
        let plan = || Coverage::new(&program, report, id).unwrap();
        assert_eq!(plan().finish(), Err(E::Unpaired));
        assert_eq!(plan().take(site, 1), Err(E::Unpaired));
        let mut coverage = plan();
        for case in 0..2 {
            assert_eq!(cfg.indirect_exits(i, case), Some(exits));
            let rows = cfg.indirect_outcomes(i, case).unwrap();
            assert_eq!(rows.len(), exits.len());
            assert!(rows.iter().all(|s| s == &rows[0]));
            for (index, &exit) in exits.iter().enumerate() {
                assert_eq!(coverage.take(site, case), Ok((index, exit)));
            }
        }
        assert_eq!(coverage.take(site, 1), Err(E::Unpaired));
        coverage.finish().unwrap();
        assert_eq!(cfg.indirect_exits(i, 2), None);
        assert_ne!(cfg.indirect_outcomes(i, 0), cfg.indirect_outcomes(i, 1));
    }
}

#[test]
fn branched_refolds_never_recover_discarded_rows_from_a_smaller_join() {
    let prefix = (0..4)
        .map(|i| format!("let s{i}=start();let z{i}=close(s{i});"))
        .collect::<String>();
    let src = include_str!("../../../../../../tests/support/reader.nera")
        .replace("let b=flip(a);", &format!("{prefix}let b=flip(a);"));
    let v = preview("binder", &branched::provider(14), "reader", &src);
    let rt = v.validated_unit().unwrap().runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.name == "binder::flip")
        .unwrap();
    let caller = rt
        .functions
        .iter()
        .find(|f| f.name == "reader::main")
        .unwrap();
    let proof = &v.verification().unwrap().functions()[&caller.id];
    let calls = proof
        .summary()
        .call_uses
        .iter()
        .filter(|c| c.symbol == f.name)
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 16);
    assert!(calls.iter().all(|c| c.observation.worlds.len() == 2));
    let crate::VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. }) =
        calls[0].observation.finding.unwrap().site()
    else {
        panic!()
    };
    let cfg = proof.cfg().block(block).unwrap();
    assert_eq!(
        cfg.instruction_conditional_states()[ordinal as usize]
            .cases()
            .len(),
        16
    );
    assert!(proof.cfg().closure_audited());
    assert_eq!(
        cfg.indirect_result_overflow(ordinal as usize),
        Some((16, 32, 16))
    );
    for case in 0..16 {
        assert!(cfg.indirect_transfer(ordinal as usize, case).is_none());
    }
    assert!(cfg.indirect_outcomes(ordinal as usize, 0).is_none());
    assert!(matches!(
        boundary::observe(&v, f.id),
        Err(boundary::Error::Application)
    ));
}

fn exercise(v: &VerificationPreview, name: &str) -> usize {
    let rt = v.validated_unit().unwrap().runtime();
    let id = rt.functions.iter().find(|f| f.name == name).unwrap().id;
    let t = boundary::observe(v, id).unwrap();
    let functions = v.verification().unwrap().functions();
    let summary = functions[&id].summary();
    for a in &t.applications {
        let VirLocation::Instruction {
            function,
            block,
            ordinal,
        } = a.site
        else {
            panic!()
        };
        let i = ordinal as usize;
        let caller = rt.functions.iter().find(|f| f.id == function).unwrap();
        let b = caller.blocks.iter().find(|b| b.id == block).unwrap();
        let VirInstruction::Call {
            arguments, results, ..
        } = &b.instructions[i].instruction
        else {
            panic!()
        };
        let cfg = functions[&function].cfg().block(block).unwrap();
        let states = cfg.instruction_conditional_states();
        let before = &states[i - 1].cases()[0];
        let after = &states[i].cases()[0];
        let pair = Pair {
            before,
            after,
            args: arguments,
            results,
        };
        let o = t
            .outcomes
            .iter()
            .find(|o| o.world.return_evidence == a.instance.return_evidence)
            .unwrap();
        let recover =
            |pair: &Pair<'_>, obs: &Application<'_>| pair.recover(&t, o, summary, rt.memory, obs);
        let original = recover(&pair, a).unwrap();
        let delta = |p: &Pair<'_>| {
            let transport = recover(p, a)?;
            let b = &mut LogicBudget::default();
            let mut input = capture(p.before, rt.memory, b)?;
            let mut output = capture(p.after, rt.memory, b)?;
            bind(&transport, o, p, &mut input, &mut output, b)
        };
        let checked = delta(&pair).unwrap();
        // Keep the entire actual heap fixed while editing only the report.
        for fault in 0..6 {
            let mut world = a.instance.clone();
            let mut actuals = a.actuals.clone();
            let Frame::Compared { unchanged, changed } = &a.frame else {
                panic!()
            };
            let mut frame = Frame::Compared {
                unchanged: unchanged.clone(),
                changed: changed.clone(),
            };
            match fault {
                0 => world.resources.swap(0, 1),
                1 => {
                    let AbstractValue::Permission(p) = world.results[0] else {
                        panic!()
                    };
                    world.results[0] = AbstractValue::Permission(
                        p.with_availability(PermissionAvailability::Consumed),
                    );
                }
                2 => {
                    actuals.pop_first().unwrap();
                }
                3 => {
                    let Frame::Compared { unchanged, .. } = &mut frame else {
                        panic!()
                    };
                    unchanged.insert(world.resources[0].allocation);
                }
                4 => {
                    world.resources[0].base = 1;
                }
                _ => {
                    world.resources.pop();
                }
            }
            let bad = Application {
                site: a.site,
                case_ordinal: a.case_ordinal,
                instance: &world,
                actuals,
                frame,
            };
            assert!(recover(&pair, &bad).is_err(), "{name}: {fault}");
        }
        for i in 1..arguments.len() {
            let mut args = arguments.clone();
            args.swap(0, i);
            assert!(
                delta(&Pair {
                    args: &args,
                    ..pair
                })
                .is_err(),
                "{name} {i}"
            );
        }
        if let Some(&foreign) = checked.frame.first() {
            // Rebuilding the *participants* still succeeds. The separate
            // frame check must notice the changed, unpassed allocation.
            let mut broken = after.clone();
            broken
                .allocation_mut(foreign)
                .unwrap()
                .set_liveness(LivenessState::Dead);
            let changed = Pair {
                after: &broken,
                ..pair
            };
            assert_eq!(recover(&changed, a).unwrap().rows, original.rows);
            let mut input = capture(before, rt.memory, &mut LogicBudget::default()).unwrap();
            let mut output = capture(after, rt.memory, &mut LogicBudget::default()).unwrap();
            assert_eq!(
                bind(
                    &original,
                    o,
                    &changed,
                    &mut input,
                    &mut output,
                    &mut LogicBudget::default()
                ),
                Err(E::Frame(foreign))
            );
        }
        if o.partition != Partition::Ordinary {
            continue;
        }
        // Same original, slot, permission and audit row, but a different
        // private invariant. Check every participating group on both sides.
        for (post, state) in [(false, before), (true, after)] {
            let ledger = capture(state, rt.memory, &mut LogicBudget::default()).unwrap();
            let mut groups = BTreeSet::new();
            for flow in &checked.flows {
                let Seal::Finite { holder, .. } = ledger.owners[&flow.source].seal else {
                    panic!()
                };
                if !groups.insert(holder) {
                    continue;
                }
                for module in [false, true] {
                    let mut wrong = state.clone();
                    wrong
                        .predicates
                        .finite
                        .get_mut(&holder)
                        .unwrap()
                        .corrupt_seal(module);
                    assert_eq!(wrong.allocations(), state.allocations());
                    let changed = if post {
                        Pair {
                            after: &wrong,
                            ..pair
                        }
                    } else {
                        Pair {
                            before: &wrong,
                            ..pair
                        }
                    };
                    assert!(
                        delta(&changed).is_err(),
                        "wrong seal: {name} post={post} module={module}"
                    );
                }
            }
            assert!(!groups.is_empty());
        }
        for flow in &checked.flows {
            let Carrier::Stored(id, key) = flow.destination.as_ref().unwrap().carrier else {
                panic!()
            };
            let mut lost = after.clone();
            lost.allocation_mut(id)
                .unwrap()
                .set_resource_payload(key, MovePathState::Moved)
                .unwrap();
            assert!(
                recover(
                    &Pair {
                        after: &lost,
                        ..pair
                    },
                    a
                )
                .is_err()
            );
        }
        let mut swapped = results.clone();
        swapped.swap(0, 1);
        assert!(
            recover(
                &Pair {
                    results: &swapped,
                    ..pair
                },
                a
            )
            .is_err()
        );
    }
    t.applications.len()
}

#[test]
fn recovered_transports_cover_single_and_joint_buffers_with_real_frames() {
    let v = preview(
        "splice",
        include_str!("../../../../../../spec/cases/modules/intrusive/splice.nera"),
        "exchange",
        include_str!("../../../../../../spec/cases/modules/intrusive/exchange.nera"),
    );
    assert_eq!(exercise(&v, "splice::remove"), 2);
    assert_eq!(exercise(&v, "splice::insert"), 1);
    let v = preview(
        "chain",
        include_str!("../../../../../../spec/cases/modules/intrusive/chain.nera"),
        "client",
        include_str!("../../../../../../spec/cases/modules/intrusive/client.nera"),
    );
    assert_eq!(exercise(&v, "chain::rotate"), 2);
    let v = preview(
        "binder",
        include_str!("../../../../../../tests/support/binder.nera"),
        "reader",
        include_str!("../../../../../../tests/support/reader.nera"),
    );
    assert_eq!(exercise(&v, "binder::flip"), 1);
}

#[test]
fn recovered_transports_keep_repeated_children_separate_from_direct_roots() {
    let v = preview(
        "nursery",
        include_str!("../../../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../../../spec/cases/modules/intrusive/garden.nera"),
    );
    assert_eq!(exercise(&v, "nursery::graft"), 1);
}

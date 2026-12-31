use super::super::tests::preview;
use super::*;
use crate::{VerifierFindingSite, VirInstruction, VirLocation};

fn clients() -> [VerificationPreview; 2] {
    [
        preview(
            "relocate",
            include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera"),
            "rehome",
            include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
        ),
        preview(
            "nursery",
            include_str!("../../../../../spec/cases/modules/intrusive/nursery.nera"),
            "garden",
            include_str!("../../../../../spec/cases/modules/intrusive/garden.nera"),
        ),
    ]
}

#[test]
fn the_same_returned_pointer_cannot_hide_a_skipped_or_undecided_match() {
    let [v, _] = clients();
    check_targets(&v, &[(11, 11, [false; 3]), (11, 42, [false; 3])]);
}

#[test]
fn ordered_cut_requires_a_decision_on_exactly_the_executed_prefix() {
    let lib = include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera")
        .replace("item.key==key", "item.key>=key");
    let v = preview(
        "relocate",
        &lib,
        "rehome",
        include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    // [11,42] -> second, [11] -> miss, [42] -> first. A non-singleton
    // interval is useful only if every member tested gives a definite answer.
    check_targets(
        &v,
        &[
            (12, 42, [true; 3]),
            (11, 42, [false, false, true]),
            (42, 43, [false, true, false]),
            (0, 11, [false, false, true]),
            (43, u64::MAX, [false, true, false]),
        ],
    );
}

fn check_targets(v: &VerificationPreview, targets: &[(u64, u64, [bool; 3])]) {
    use crate::verifier::U64Interval;
    let rt = v.validated_unit().unwrap().runtime();
    let functions = v.verification().unwrap().functions();
    let main = &functions[&rt.entry];
    let f = rt.functions.iter().find(|f| f.id == rt.entry).unwrap();
    let body = functions[&rt
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap()
        .id]
        .summary();
    let mut cases = vec![];
    for call in &main.summary().call_uses {
        if call.symbol != "relocate::take" {
            continue;
        }
        let obs = &call.observation;
        let [w] = obs.worlds.as_slice() else { panic!() };
        let Some(VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. })) =
            obs.finding.map(|f| f.site())
        else {
            panic!()
        };
        let i = ordinal as usize;
        let VirInstruction::Call {
            arguments, results, ..
        } = &f
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap()
            .instructions[i]
            .instruction
        else {
            panic!()
        };
        let states = main
            .cfg()
            .block(block)
            .unwrap()
            .instruction_conditional_states();
        let pre = &states[i - 1].cases()[obs.case_ordinal];
        let [post] = states[i].cases() else { panic!() };
        let valid =
            |state: &ResourceState| matches_instance(body, state, post, arguments, results, w);
        assert!(valid(pre));
        let case = body.extraction.as_ref().unwrap().exits[w.return_evidence].0;
        cases.push(case);
        for &(lo, hi, expected) in targets {
            let mut changed = pre.clone();
            let cell = AbstractValue::U64(U64Interval::new(lo, hi).unwrap());
            *changed.value_mut(arguments[2]).unwrap() = cell;
            // The selector is immutable across the actual call. Changing
            // only its pre-state cannot justify the old suspended SSA row.
            assert_eq!(valid(&changed), post.value(arguments[2]) == Some(&cell));
            let mut suspended = post.clone();
            *suspended.value_mut(arguments[2]).unwrap() = cell;
            assert_eq!(
                matches_instance(body, &changed, &suspended, arguments, results, w),
                expected[cases.len() - 1],
                "{case:?} [{lo}, {hi}]"
            );
        }
        // The same physical result and all public effects are still present.
        // Unknown earlier or selected words cannot be treated as mismatches.
        for (j, r) in w.resources.iter().enumerate() {
            let mut changed = pre.clone();
            changed
                .allocation_mut(r.allocation)
                .unwrap()
                .clear_scalar_contents();
            assert_eq!(valid(&changed), j == 0 || j + 1 == w.resources.len());
        }
    }
    assert_eq!(cases, [Case::ThereHit, Case::ThereMiss, Case::Here]);
}

#[test]
fn substitutions_rebuild_each_input_group_and_reject_an_abi_identical_exit() {
    let mut counts = [0; 3];
    for v in clients() {
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let rt = unit.runtime();
        let functions = v.verification().unwrap().functions();
        let main = &functions[&rt.entry];
        let f = rt.functions.iter().find(|f| f.id == rt.entry).unwrap();
        for call in &main.summary().call_uses {
            let obs = &call.observation;
            let [w] = obs.worlds.as_slice() else { continue };
            let Some(VerifierFindingSite::Runtime(VirLocation::Instruction {
                block, ordinal, ..
            })) = obs.finding.map(|f| f.site())
            else {
                panic!()
            };
            let i = ordinal as usize;
            let op = &f
                .blocks
                .iter()
                .find(|b| b.id == block)
                .unwrap()
                .instructions[i];
            let VirInstruction::Call {
                target,
                arguments,
                results,
            } = &op.instruction
            else {
                panic!()
            };
            let s = functions[&rt.call_target_id(target).unwrap()].summary();
            if !s.has_delivery() {
                continue;
            }
            let cfg = main.cfg().block(block).unwrap();
            let states = cfg.instruction_conditional_states();
            let pre = &(if i == 0 {
                cfg.entry_conditional_state()
            } else {
                &states[i - 1]
            })
            .cases()[obs.case_ordinal];
            let [post] = states[i].cases() else { panic!() };
            let valid = |args: &[VirValueId], post: &ResourceState, w: &WorldInstantiation| {
                matches_instance(s, pre, post, args, results, w)
            };
            assert!(valid(arguments, post, w));
            let mut bad = w.clone();
            for i in 0..s.world_shapes.len() {
                bad.return_evidence = i;
                assert_eq!(valid(arguments, post, &bad), i == w.return_evidence);
            }
            let mut bad = w.clone();
            bad.resources.swap(0, 1);
            assert!(!valid(arguments, post, &bad));
            let mut missing = w.clone();
            missing.resources.remove(1);
            assert!(!valid(arguments, post, &missing));
            let mut bad = w.clone();
            bad.resources[1].formal = bad.resources[0].formal.clone();
            assert!(!valid(arguments, post, &bad));
            let mut wrong = arguments.clone();
            wrong.swap(0, 1);
            assert!(!valid(&wrong, post, w));
            let mut wrong = arguments.clone();
            if arguments.len() >= 4 {
                wrong.swap(1, 3);
                assert!(!valid(&wrong, post, w));
                wrong.swap(0, 2);
                assert!(!valid(&wrong, post, w));
            }
            let mut wrong = post.clone();
            let token = results.last().unwrap().id;
            let Some(AbstractValue::Permission(p)) = wrong.value_mut(token) else {
                panic!()
            };
            *p = p.with_availability(if p.availability() == PermissionAvailability::Consumed {
                PermissionAvailability::Available
            } else {
                PermissionAvailability::Consumed
            });
            assert!(!valid(arguments, &wrong, w));
            let instance = substitute(s, pre, post, arguments, results, w.return_evidence).unwrap();
            assert_eq!(instance.indirect, s.graft.is_some());
            for (ranges, kind) in [
                (&w.effects.may_read, EffectKind::Read),
                (&w.effects.may_write, EffectKind::Write),
            ] {
                let Knowledge::Known(ranges) = ranges else {
                    panic!()
                };
                let expected = ranges
                    .iter()
                    .flat_map(|r| {
                        w.resources
                            .iter()
                            .filter(move |m| m.formal == r.resource)
                            .map(move |m| {
                                (AbstractProvenance::Known(m.allocation), r.range.clone())
                            })
                    })
                    .collect::<Vec<_>>();
                let actual = instance
                    .events
                    .iter()
                    .filter(|e| e.kind == kind)
                    .map(|e| {
                        let AbstractByteRange::Exact(range) = e.range else {
                            panic!()
                        };
                        (e.pointer.unwrap().provenance(), SummaryRange::Exact(range))
                    })
                    .collect::<Vec<_>>();
                assert_eq!(actual, expected);
            }
            if s.graft.is_some() {
                counts[2] += 1;
                // Two hidden descendants have the same formal and size.
                let mut changed = w.clone();
                assert_eq!(changed.resources[1].formal, changed.resources[2].formal);
                changed.resources.swap(1, 2);
                assert!(!valid(arguments, post, &changed));
                let mut buffer = arguments.clone();
                buffer.swap(0, 4);
                buffer.swap(1, 5);
                assert!(!valid(&buffer, post, w));
            } else if s.insertion.is_some() {
                counts[1] += 1;
            } else {
                counts[0] += 1;
            }
        }
    }
    assert_eq!(counts, [3, 1, 1]);
}

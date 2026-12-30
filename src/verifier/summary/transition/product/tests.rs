use super::*;
use crate::predicate_logic::MAX_SUBSTITUTION_NODES;
use crate::verifier::summary::transition::tests::preview;

use crate::verifier::summary::transition::branched;

#[test]
fn branched_refolds_export_only_through_the_returned_buffer_permission() {
    use crate::verifier::contract::instantiate_contracts;
    let v = preview(
        "binder",
        &branched::provider(14),
        "reader",
        branched::READER,
    );
    let unit = v.validated_unit().unwrap();
    let program = unit.resolve().unwrap();
    let contracts = instantiate_contracts(&program).unwrap();
    let rt = unit.runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.name == "binder::flip")
        .unwrap();
    let abi = &rt.abis.function(f.id).unwrap().signature;
    let interface = contracts
        .get(f.contract)
        .unwrap()
        .predicates
        .iter()
        .find(|p| p.metadata.ensures)
        .unwrap();
    let inputs = f
        .blocks
        .iter()
        .find(|b| b.id == f.entry)
        .unwrap()
        .parameters
        .iter()
        .map(|p| p.id)
        .collect::<Vec<_>>();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    assert_eq!(cfg.returns().len(), 2);
    for exit in cfg.returns() {
        let block = f.blocks.iter().find(|b| b.id == exit.block()).unwrap();
        let crate::VirTerminator::Return { values } = &block.terminator.terminator else {
            panic!()
        };
        let before = &cfg
            .block(block.id)
            .unwrap()
            .exit_conditional_state()
            .cases()[exit.case_ordinal()];
        assert!(inputs.iter().all(|id| before.value(*id).is_none()));
        let run = |state: &mut ResourceState, args: &[_], results: &[_]| {
            interface.export_post(state, results, args, abi, cfg.function_entry_state())
        };
        let mut after = before.clone();
        assert_eq!(run(&mut after, &inputs, values).unwrap().len(), 3);
        assert!(after.values().keys().eq(before.values().keys()));
        let mut bad = values.clone();
        bad.swap(0, 1);
        let mut wrong = inputs.clone();
        wrong.swap(0, 2);
        for (args, results) in [(&inputs, &bad), (&wrong, values)] {
            let mut candidate = before.clone();
            assert!(run(&mut candidate, args, results).is_err());
            assert_eq!(&candidate, before);
        }
    }
}

#[test]
fn joined_products_bind_even_indistinguishable_worlds_to_their_own_return_case() {
    let v = preview(
        "binder",
        &branched::joined(14, true),
        "reader",
        include_str!("../../../../../tests/support/reader.nera"),
    );
    let unit = v.validated_unit().unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "binder::start")
        .unwrap()
        .id;
    let f = &v.verification().unwrap().functions()[&id];
    let cfg = f.cfg();
    assert!(cfg.closure_audited() && cfg.loop_blocks().is_empty());
    let [a, b] = cfg.returns() else { panic!() };
    assert_eq!(a.block(), b.block());
    assert_eq!((a.case_ordinal(), b.case_ordinal()), (0, 1));
    let block = cfg.block(a.block()).unwrap();
    let [left, right] = block.exit_conditional_state().cases() else {
        panic!()
    };
    assert_ne!(left, right);
    assert!(block.exit_state().is_err());
    let mut bad = f.summary().clone();
    let Knowledge::Known(alts) = &mut bad.normal_returns else {
        panic!()
    };
    let [one, two] = alts[0].worlds.as_mut_slice() else {
        panic!()
    };
    let mut renamed = two.clone();
    renamed.return_evidence = one.return_evidence;
    assert_eq!(&renamed, one);
    std::mem::swap(&mut one.return_evidence, &mut two.return_evidence);
    bad.world_shapes = alts[0].worlds.clone();
    let check = |s| product_abi(s, unit, id, cfg, &mut LogicBudget::default());
    assert_eq!(check(f.summary()), Some(()));
    assert_eq!(check(&bad), None);
}

#[test]
fn stored_products_keep_factory_effects_local_even_when_private_copies_agree() {
    let v = preview(
        "binder",
        &branched::births(14),
        "reader",
        include_str!("../../../../../tests/support/reader.nera"),
    );
    let unit = v.validated_unit().unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "binder::start")
        .unwrap()
        .id;
    let f = &v.verification().unwrap().functions()[&id];
    assert_eq!(f.cfg().returns().len(), 2);
    assert_eq!(f.summary().effects.may_write, Knowledge::Unknown);
    assert!(matches!(observe(&v, id), Err(Error::Unsupported)));
    inspect(&v, "binder::start", 2, 6, |i, bad, last| match i {
        0 => bad.effects = last.effects.clone(),
        1 => last.effects.may_read = Knowledge::Unknown,
        2 => last.effects.may_write = Knowledge::Known(vec![]),
        3 => last.effects.may_free = Knowledge::Known(vec![ResourceName::Fresh(0)]),
        4 => last.return_evidence = 0,
        _ => {
            let Knowledge::Known(writes) = &mut last.effects.may_write else {
                panic!()
            };
            writes[0].resource = ResourceName::Fresh(99);
        }
    });
}

#[test]
fn stored_products_recheck_the_origin_that_can_exclude_a_whole_retirement() {
    let lib = include_str!("../../../../../tests/support/binder.nera")
        .replace("let answer=", "let probe=a.value; let answer=")
        .replace(
            "if answer==42 { return answer; }\n return answer;",
            "if probe!=15 { return answer; }\n return probe;",
        );
    let v = preview(
        "binder",
        &lib,
        "reader",
        include_str!("../../../../../tests/support/reader.nera"),
    );
    inspect(&v, "binder::close", 2, 3, |i, _, w| {
        assert!(w.value_origins[0].is_some());
        match i {
            0 => w.value_origins[0] = None,
            1 => w.value_origins.swap(0, 1),
            _ => w.bool_value_origins.clear(),
        }
    });
}

fn binder() -> VerificationPreview {
    preview(
        "binder",
        include_str!("../../../../../tests/support/binder.nera"),
        "reader",
        include_str!("../../../../../tests/support/reader.nera"),
    )
}

fn inspect(
    v: &VerificationPreview,
    name: &str,
    returns: usize,
    cases: usize,
    edit: impl Fn(usize, &mut FunctionSummary, &mut ReturnWorld),
) {
    let unit = v.validated_unit().unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id;
    let proof = &v.verification().unwrap().functions()[&id];
    let cfg = proof.cfg();
    let body = proof.summary();
    let run = |s: &FunctionSummary, cap| {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - cap).unwrap();
        let ok = product_abi(s, unit, id, cfg, &mut b).is_some();
        (ok, cap - b.remaining())
    };
    let (ok, cost) = run(body, MAX_SUBSTITUTION_NODES);
    assert!(ok, "{name}");
    assert_eq!(run(body, cost), (true, cost));
    assert!(!run(body, cost - 1).0);
    assert_eq!(cfg.returns().len(), returns);
    for i in 0..cases {
        let mut bad = body.clone();
        let Knowledge::Known(mut alts) = bad.normal_returns.clone() else {
            panic!()
        };
        let w = alts.last_mut().unwrap().worlds.last_mut().unwrap();
        edit(i, &mut bad, w);
        // Corrupt the private copies too. The real ABI and frozen heaps
        // must decide, even when every redundant snapshot agrees.
        bad.world_shapes = alts.iter().flat_map(|a| a.worlds.iter().cloned()).collect();
        bad.normal_returns = Knowledge::Known(alts);
        bad.effects_shape = bad.effects.clone();
        assert_ne!(bad, *body, "{name} {i}");
        assert!(!run(&bad, MAX_SUBSTITUTION_NODES).0, "{name} {i}");
    }
}

#[test]
fn stored_products_bind_physical_inputs_consumed_paths_and_slot_types() {
    let v = binder();
    inspect(&v, "binder::flip", 1, 10, |i, s, w| {
        let root = s
            .input_resources
            .iter_mut()
            .find(|r| !r.payloads.is_empty())
            .unwrap();
        let old = w
            .resources
            .iter_mut()
            .find(|r| r.name == root.name)
            .unwrap();
        match i {
            0 => root.payloads[0].access = root.payloads[1].access,
            1 => old.payloads[0].access = old.payloads[1].access,
            2 => old.payloads[0].offset += 1,
            3 => {
                old.payloads.pop();
            }
            4 => old.payloads.push(old.payloads[0].clone()),
            5 => old.payloads[1].state = SummaryMovePath::Unknown,
            6 => {
                let SummaryValue::Pointer(p) = &mut s.inputs[0].value else {
                    panic!()
                };
                p.access = None;
            }
            7 => {
                let SummaryValue::Permission(p) = &mut s.inputs[1].value else {
                    panic!()
                };
                p.free = FreeCapability::Yes;
            }
            8 => {
                let SummaryMovePath::Available { pointer, .. } = &mut root.payloads[1].state else {
                    panic!()
                };
                pointer.alignment *= 2;
            }
            _ => w.post_inputs = Knowledge::Known(vec![]),
        }
    });
}

#[test]
fn stored_products_recheck_new_and_released_owners_even_without_an_equation() {
    let v = binder();
    inspect(&v, "binder::start", 1, 6, |i, _, w| {
        let leaves = &mut w
            .resources
            .iter_mut()
            .find(|r| !r.payloads.is_empty())
            .unwrap()
            .payloads;
        match i {
            0 => {
                let (a, b) = leaves.split_at_mut(2);
                std::mem::swap(&mut a[1].state, &mut b[0].state);
            }
            1 => leaves[0].access = leaves[1].access,
            2 => leaves[1].state = leaves[2].state.clone(),
            3 => {
                let SummaryMovePath::Available { permission, .. } = &mut leaves[1].state else {
                    panic!()
                };
                permission.availability = PermissionAvailability::Consumed;
            }
            4 => {
                let SummaryValue::Permission(t) = &mut w.values[0].value else {
                    panic!()
                };
                t.free = FreeCapability::Yes;
            }
            _ => w.values.clear(),
        }
    });
    inspect(&v, "binder::close", 2, 5, |i, _, w| match i {
        0 => w.return_evidence = 0,
        1 => w.values.swap(0, 1),
        2 => w.values[0].value = SummaryValue::Null,
        3 => {
            let SummaryValue::Permission(t) = &mut w.values[1].value else {
                panic!()
            };
            t.authority = SummaryAuthority::Unknown;
        }
        _ => {
            w.resources
                .iter_mut()
                .find(|r| r.liveness == LivenessState::Dead)
                .unwrap()
                .liveness = LivenessState::Live
        }
    });
}

#[test]
fn stored_products_do_not_infer_a_permutation_or_an_effect_from_the_issued_copy() {
    let v = preview(
        "splice",
        include_str!("../../../../../spec/cases/modules/intrusive/splice.nera"),
        "exchange",
        include_str!("../../../../../spec/cases/modules/intrusive/exchange.nera"),
    );
    for op in ["splice::insert", "splice::remove"] {
        inspect(&v, op, 1, 5, |i, s, w| {
            let leaves = &mut w
                .resources
                .iter_mut()
                .find(|r| {
                    r.payloads
                        .iter()
                        .any(|p| matches!(p.state, SummaryMovePath::Available { .. }))
                })
                .unwrap()
                .payloads;
            match i {
                0 => {
                    let (a, b) = leaves.split_at_mut(2);
                    std::mem::swap(&mut a[1].state, &mut b[0].state);
                }
                1 => leaves[1].offset += 1,
                2 => {
                    let SummaryMovePath::Available { pointer, .. } = &mut leaves[0].state else {
                        panic!()
                    };
                    pointer.domain_path = None;
                }
                3 => {
                    let Knowledge::Known(writes) = &mut w.effects.may_write else {
                        panic!()
                    };
                    writes.pop().unwrap();
                    s.effects = w.effects.clone();
                }
                _ => {
                    let (left, right) = w.values.split_at_mut(1);
                    std::mem::swap(&mut left[0].value, &mut right[0].value);
                }
            }
        });
    }
}

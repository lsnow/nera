//! Canonical source summaries and internal conditional-body harnesses.
//! No ValidatedVirUnit is fabricated and no public DTO enters the registry.
use super::*;
use crate::verifier::contract::{InstantiatedContracts, instantiate_contracts};
use crate::verifier::transfer::{
    ContractTransferContext, LoanTransferContext, transfer_instruction_with_contracts_and_memory,
};
use crate::verifier::{AbstractValue, PredicateHolder};
use crate::{SpannedVirInstruction, VirCallTarget, VirInstruction, VirValue, VirValueId};

#[test]
fn window_authorization_keeps_direct_and_recursive_writes_in_every_world() {
    let source = include_str!("../../../../spec/cases/verify/intrusive-window.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("window.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let id = unit.runtime().functions[1].id;
    let interface = Interface::instantiate(unit.as_unit(), id).unwrap().unwrap();
    let original = report.functions()[&id].summary();
    assert!(authorizes_call(original, &interface));
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let child = ResourceName::InductiveChild { parameter: 0 };
    for (name, start, end) in [(&root, 16, 24), (&child, 8, 16), (&child, 16, 24)] {
        let Knowledge::Known(ranges) = &original.effects.may_write else {
            panic!()
        };
        let range = SummaryRange::Exact(ByteRange::new(start, end).unwrap());
        assert!(
            ranges
                .iter()
                .any(|r| &r.resource == name && r.range == range)
        );
        for world in [None, Some(0), Some(1), Some(2), Some(3)] {
            let mut bad = original.clone();
            let effects = if let Some(number) = world {
                let Knowledge::Known(alternatives) = &mut bad.normal_returns else {
                    panic!()
                };
                &mut alternatives
                    .iter_mut()
                    .flat_map(|a| &mut a.worlds)
                    .find(|w| w.return_evidence == number)
                    .unwrap()
                    .effects
            } else {
                &mut bad.effects
            };
            let Knowledge::Known(writes) = &mut effects.may_write else {
                panic!()
            };
            writes.retain(|r| &r.resource != name || r.range != range);
            assert!(!authorizes_call(&bad, &interface));
        }
    }
}

#[test]
fn segment_authorization_requires_both_exits_and_the_recursive_footprint() {
    let source = include_str!("../../../../spec/cases/verify/intrusive-destroy.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("cut.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let f = &unit.runtime().functions[1];
    let interface = Interface::instantiate(unit.as_unit(), f.id)
        .unwrap()
        .unwrap();
    let original = report.functions()[&f.id].summary();
    assert!(interface.consumes_segment && authorizes_call(original, &interface));
    for mutation in 0..8 {
        let mut candidate = original.clone();
        let Knowledge::Known(alts) = &mut candidate.normal_returns else {
            panic!()
        };
        let world = &mut alts[0].worlds[0];
        match mutation {
            0 => candidate.inductive.as_mut().unwrap().consumes_segment = false,
            1 => candidate.inductive.as_mut().unwrap().consumes_head = true,
            2 => candidate.inductive.as_mut().unwrap().returns_successor = true,
            3 => world.resources[0].liveness = LivenessState::Live,
            4 => world.effects.may_free = Knowledge::Known(vec![world.resources[0].name.clone()]),
            5 => candidate.effects.may_free = Knowledge::Unknown,
            6 => world.return_evidence = 1 - world.return_evidence,
            _ => world.effects.may_read = Knowledge::Known(vec![]),
        }
        assert!(!authorizes_call(&candidate, &interface), "{mutation}");
    }
}

#[test]
fn a_successor_summary_cannot_relabel_the_result_or_claim_an_owner() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "successor.nera",
        include_str!("../../../../spec/cases/verify/intrusive-successor.nera"),
    ));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let id = unit.runtime().functions[1].id;
    let interface = Interface::instantiate(unit.as_unit(), id).unwrap().unwrap();
    let original = report.functions()[&id].summary();
    assert!(interface.returns_successor && authorizes_call(original, &interface));
    assert!(scalar_result(original).is_none());
    for mutation in 0..4 {
        let mut changed = original.clone();
        let Knowledge::Known(worlds) = &mut changed.normal_returns else {
            panic!()
        };
        let world = &mut worlds[0].worlds[0];
        match mutation {
            0 => changed.inductive.as_mut().unwrap().returns_successor = false,
            1 => changed.results[0] = VirType::U64,
            2 => world.values[0].value = changed.inputs[1].value.clone(),
            _ => {
                let SummaryValue::Pointer(pointer) = &mut world.values[0].value else {
                    panic!()
                };
                pointer.resource = Knowledge::Known(world.resources[0].name.clone());
            }
        }
        assert!(!authorizes_call(&changed, &interface));
    }
}

#[test]
fn consuming_authorization_needs_definite_death_in_every_original_world() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "consume.nera",
        include_str!("../../../../spec/cases/verify/intrusive-consume.nera"),
    ));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let id = unit.runtime().functions[1].id;
    let interface = Interface::instantiate(unit.as_unit(), id).unwrap().unwrap();
    let summary = report.functions()[&id].summary();
    assert!(interface.consumes_head() && authorizes_call(summary, &interface));
    for mutation in 0..8 {
        let mut candidate = summary.clone();
        let Knowledge::Known(alts) = &mut candidate.normal_returns else {
            panic!()
        };
        let world = &mut alts[0].worlds[0];
        match mutation {
            0 => world.resources[0].liveness = LivenessState::Live,
            1 => world.resources[0].ownership = OwnershipState::Owned,
            2 => world.effects.may_free = Knowledge::Unknown,
            3 => world.return_evidence = 1 - world.return_evidence,
            4 => candidate.inductive.as_mut().unwrap().consumes_head = false,
            5 => candidate.effects.may_free = Knowledge::Known(vec![]),
            6 => world.resources.clear(),
            _ => candidate.audit_complete = false,
        }
        assert!(
            !authorizes_call(&candidate, &interface),
            "mutation {mutation}"
        );
    }
}

#[test]
fn relay_publication_requires_complete_world_mappings_and_rebased_effects() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "relay.nera",
        include_str!("../../../../spec/cases/verify/inductive-relay.nera"),
    ));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let summary = |name: &str| {
        let id = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id;
        report.functions()[&id].summary()
    };
    let relay = summary("relay");
    let body = summary("restore");
    let edge = &relay.call_uses[0].observation;
    assert!(relay_matches(relay, body, edge));
    for mutation in 0..8 {
        let mut candidate = relay.clone();
        let mut observation = edge.clone();
        match mutation {
            0 => {
                observation.worlds.pop();
            }
            1 => observation.worlds[1] = observation.worlds[0].clone(),
            2 => observation.worlds[0].resources[0].base = 8,
            3 => observation.worlds[0].results.clear(),
            4 => observation.worlds[0].effects.may_write = Knowledge::Known(vec![]),
            5 => candidate.effects = body.effects.clone(), // wrong input ordinal
            6 => candidate.effects.may_read = Knowledge::Known(vec![]),
            _ => {
                let Knowledge::Known(returns) = &mut candidate.normal_returns else {
                    unreachable!()
                };
                returns[0].worlds[0].effects.may_write = Knowledge::Known(vec![]);
            }
        }
        assert!(
            !relay_matches(&candidate, body, &observation),
            "mutation {mutation}"
        );
    }
}

#[test]
fn opaque_head_reads_require_verified_bounded_effects_in_every_return_world() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-open.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("opaque-read.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let summary = report.functions()[&crate::VirFunctionId::new(1)].summary();
    assert!(callable_profile(summary));
    assert!(matches!(&summary.effects.may_read, Knowledge::Known(reads) if !reads.is_empty()));
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let size = summary
        .input_resources
        .iter()
        .find(|r| r.name == root)
        .unwrap()
        .size;
    for mutation in 0..5 {
        let mut bad = summary.clone();
        let effects = if mutation == 4 {
            let Knowledge::Known(alternatives) = &mut bad.normal_returns else {
                panic!()
            };
            &mut alternatives[0].worlds[0].effects
        } else {
            &mut bad.effects
        };
        match mutation {
            0 => effects.may_read = Knowledge::Unknown,
            1 => {
                effects.may_read = Knowledge::Known(vec![SummaryFootprint {
                    resource: root.clone(),
                    range: SummaryRange::Unknown,
                }])
            }
            2 => {
                effects.may_read = Knowledge::Known(vec![SummaryFootprint {
                    resource: root.clone(),
                    range: SummaryRange::Exact(ByteRange::new(0, size + 1).unwrap()),
                }])
            }
            3 => {
                effects.may_read = Knowledge::Known(vec![SummaryFootprint {
                    resource: ResourceName::Input {
                        parameter: 2,
                        payload_offsets: vec![],
                    },
                    range: SummaryRange::Exact(ByteRange::new(0, 8).unwrap()),
                }])
            }
            _ => {
                effects.may_write = Knowledge::Known(vec![SummaryFootprint {
                    resource: root.clone(),
                    range: SummaryRange::Exact(ByteRange::new(0, size + 1).unwrap()),
                }])
            }
        }
        assert!(!callable_profile(&bad), "mutation {mutation}");
    }
}

#[test]
fn ordinary_call_preserves_opaque_identity_only_with_closed_matching_body_evidence() {
    for branch in [false, true] {
        crate::verifier::contract::inductive::tests::with_conditional_cfg(
            branch,
            |program, function, interface, cfg| {
                let abi = &program
                    .runtime()
                    .abis
                    .function(function.id)
                    .unwrap()
                    .signature;
                let (boundary, _) =
                    project_interface(interface, function, abi, program.runtime().memory, cfg)
                        .unwrap();
                // Both components come from the actual lowered body: ordinary
                // resource/effect projection and conditional package exit replay.
                // Canonical projection still refuses this injected interface, as
                // tested separately; this harness exercises private call consumers.
                let report = crate::verify_program(program, Default::default()).unwrap();
                let mut candidate = report.functions()[&function.id].summary().clone();
                candidate.inductive = Some(boundary.clone());
                candidate.inductive_shape = Some(boundary);
                candidate.closed = false;
                candidate.state = SummaryState::Candidate;
                candidate.projected_state = SummaryState::Candidate;
                assert!(callable_profile(&candidate));
                assert!(!authorizes_call(&candidate, interface));
                let mut registry = SummaryRegistry::new(candidate.binding.clone());
                registry.close(
                    &function.name,
                    &mut candidate,
                    report.functions()[&function.id].cfg(),
                );
                assert_eq!(candidate.state, SummaryState::Closed);
                assert!(authorizes_call(&candidate, interface));
                let mut contracts = InstantiatedContracts::new();
                let mut contract = instantiate_contracts(program)
                    .unwrap()
                    .get(function.contract)
                    .unwrap()
                    .clone();
                contract.inductive = Some(interface.clone());
                contracts.insert(contract).unwrap();
                let target = VirCallTarget {
                    symbol: function.name.clone(),
                    signature: function.signature.clone(),
                    contract: function.contract,
                    abi: Some(abi.clone()),
                };
                let inputs = function
                    .blocks
                    .iter()
                    .find(|b| b.id == function.entry)
                    .unwrap()
                    .parameters
                    .iter()
                    .map(|p| p.id)
                    .collect::<Vec<_>>();
                let outputs = function
                    .signature
                    .results
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| VirValue {
                        id: VirValueId::new(900 + i as u32),
                        ty: *ty,
                    })
                    .collect::<Vec<_>>();
                let instruction = SpannedVirInstruction {
                    source_span: function.blocks[0].terminator.source_span,
                    instruction: VirInstruction::Call {
                        results: outputs.clone(),
                        target: target.clone(),
                        arguments: inputs.clone(),
                    },
                };
                let original = cfg.function_entry_state();
                let saved = original.clone();
                let run = |state: &ResourceState,
                           registry: Option<&SummaryRegistry>,
                           instruction: &SpannedVirInstruction| {
                    let journal = std::cell::RefCell::new(EffectJournal::default());
                    let transfer = transfer_instruction_with_contracts_and_memory(
                        state,
                        instruction,
                        ContractTransferContext {
                            contracts: &contracts,
                            call_site: 17,
                            load_module: None,
                            summary: Some(SummaryTransferContext {
                                site: None,
                                case_ordinal: 0,
                                registry,
                                journal: &journal,
                                limit: 1000,
                                audit_limit: 10000,
                            }),
                        },
                        program.runtime().memory,
                        Default::default(),
                        LoanTransferContext {
                            borrows: program.runtime().borrows,
                            function: function.id,
                            limits: crate::verifier::transfer::LoanTransferLimits {
                                max_region_pairs: 256,
                                max_active_loans: 256,
                                max_aliases_per_loan: 256,
                                max_region_constraints: 256,
                                max_reborrow_depth: 32,
                            },
                        },
                    )
                    .unwrap();
                    (transfer, journal.into_inner())
                };
                let (applied, journal) = run(original, Some(&registry), &instruction);
                assert!(
                    applied.obligations().iter().all(|o| o.is_proven()),
                    "{:?}",
                    applied.obligations()
                );
                let returned = &applied.states[0];
                assert_eq!(returned.allocations(), original.allocations());
                assert_eq!(
                    returned
                        .inductive_predicate_instance(PredicateHolder(1))
                        .unwrap()
                        .id(),
                    original
                        .inductive_predicate_instance(PredicateHolder(1))
                        .unwrap()
                        .id()
                );
                assert!(
                    matches!(returned.value(outputs[1].id), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
                );
                assert_eq!(journal.calls[0].outcome, CallSummaryOutcome::Applied);
                assert_eq!(
                    journal.calls[0].observation.worlds.len(),
                    cfg.returns().len()
                );
                assert!(!journal.incomplete);
                assert_eq!(original, &saved);
                let (missing, missing_journal) = run(original, None, &instruction);
                assert!(missing.obligations().iter().any(|o| !o.is_proven()));
                assert_eq!(
                    missing_journal.calls[0].outcome,
                    CallSummaryOutcome::NotClosed
                );
                assert_eq!(
                    missing.states[0].inductive_predicate_instance(PredicateHolder(1)),
                    original.inductive_predicate_instance(PredicateHolder(1))
                );
                assert!(
                    !matches!(missing.states[0].value(outputs[1].id), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Available)
                );
                let mut next_call = instruction.clone();
                let VirInstruction::Call { results, .. } = &mut next_call.instruction else {
                    unreachable!()
                };
                results[0].id = VirValueId::new(910);
                results[1].id = VirValueId::new(911);
                let (reused, reused_journal) = run(returned, Some(&registry), &next_call);
                assert!(reused.obligations().iter().any(|o| !o.is_proven()));
                assert_eq!(
                    reused_journal.calls[0].outcome,
                    CallSummaryOutcome::Preconditions
                );
                assert!(
                    !reused.states[0].path_condition().is_reachable(),
                    "a refuted call retains its obligation and follows the common unreachable-path rule"
                );
                assert!(
                    returned
                        .inductive_predicate_instance(PredicateHolder(1))
                        .is_some()
                );
                let VirInstruction::Call { arguments, .. } = &mut next_call.instruction else {
                    unreachable!()
                };
                arguments[1] = outputs[0].id;
                arguments[2] = outputs[1].id;
                let (second, second_journal) = run(returned, Some(&registry), &next_call);
                assert!(
                    second.obligations().iter().all(|o| o.is_proven()),
                    "{:?}",
                    second.obligations()
                );
                assert_eq!(second_journal.calls[0].outcome, CallSummaryOutcome::Applied);
                let mut hypotheses = std::collections::BTreeMap::new();
                hypotheses.insert(function.name.clone(), candidate.clone());
                let trial = registry.trial(&hypotheses);
                let (hypothesis, _) = run(original, Some(&trial), &instruction);
                assert!(hypothesis.obligations().iter().any(|o| !o.is_proven()));
            },
        );
    }
}

#[test]
fn unchanged_call_profile_rejects_loss_effects_wrong_identity_and_extra_authority() {
    crate::verifier::contract::inductive::tests::with_conditional_cfg(
        false,
        |program, function, interface, cfg| {
            let abi = &program
                .runtime()
                .abis
                .function(function.id)
                .unwrap()
                .signature;
            let (boundary, _) =
                project_interface(interface, function, abi, program.runtime().memory, cfg).unwrap();
            let report = crate::verify_program(program, Default::default()).unwrap();
            let mut base = report.functions()[&function.id].summary().clone();
            base.inductive = Some(boundary.clone());
            base.inductive_shape = Some(boundary);
            assert!(callable_profile(&base));
            for mutation in 0..6 {
                let mut bad = base.clone();
                match mutation {
                    0 => bad.effects.may_write = Knowledge::Unknown,
                    1 => bad.parameters.push(VirType::Permission),
                    2 => bad.results.push(VirType::U64),
                    3 => bad.inductive.as_mut().unwrap().returns[0].input = 1,
                    4 => bad.inductive.as_mut().unwrap().returns.clear(),
                    _ => {
                        let Knowledge::Known(a) = &mut bad.normal_returns else {
                            unreachable!()
                        };
                        a[0].worlds[0].effects.may_free = Knowledge::Unknown;
                    }
                }
                assert!(!callable_profile(&bad), "mutation {mutation}");
            }
        },
    );
}

#[test]
fn restored_head_writes_publish_only_bounded_effects_in_every_return_world() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-write-restore.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("restored.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let summary = report.functions()[&crate::VirFunctionId::new(1)].summary();
    assert!(callable_profile(summary));
    assert_eq!(summary.state, SummaryState::Closed);
    let Knowledge::Known(writes) = &summary.effects.may_write else {
        panic!()
    };
    assert!(!writes.is_empty());
    for world in [false, true] {
        for fault in 0..4 {
            let mut bad = summary.clone();
            let effects = if world {
                let Knowledge::Known(alternatives) = &mut bad.normal_returns else {
                    panic!()
                };
                &mut alternatives[0].worlds[0].effects
            } else {
                &mut bad.effects
            };
            let mut changed = writes.clone();
            match fault {
                0 => effects.may_write = Knowledge::Unknown,
                1 => {
                    changed[0].range = SummaryRange::Unknown;
                    effects.may_write = Knowledge::Known(changed);
                }
                2 => {
                    changed[0].resource = ResourceName::Input {
                        parameter: 99,
                        payload_offsets: vec![],
                    };
                    effects.may_write = Knowledge::Known(changed);
                }
                _ => effects.may_free = Knowledge::Unknown,
            }
            assert!(!callable_profile(&bad), "world={world}, fault={fault}");
        }
    }
}

#[test]
fn child_effects_are_explicit_and_bounded_in_each_world() {
    for (source, writable) in [
        (
            include_str!("../../../../spec/cases/verify/inductive-tail-read.nera"),
            false,
        ),
        (
            include_str!("../../../../spec/cases/verify/inductive-tail-write.nera"),
            true,
        ),
        (
            include_str!("../../../../spec/cases/verify/inductive-child-open.nera"),
            true,
        ),
        (
            include_str!("../../../../spec/cases/verify/inductive-deep-borrow.nera"),
            true,
        ),
        (
            include_str!("../../../../spec/cases/verify/inductive-branch-close.nera"),
            true,
        ),
    ] {
        let output = crate::analyze(&crate::SourceFile::from_text("child-read.nera", source));
        let program = output.vir().unwrap().resolve().unwrap();
        let report = crate::verify_program(&program, Default::default()).unwrap();
        assert!(report.is_memory_checked_core0());
        let summary = report.functions()[&crate::VirFunctionId::new(1)].summary();
        assert!(callable_profile(summary));
        summary
            .validate_structure(&program, crate::VirFunctionId::new(1), Default::default())
            .unwrap();
        assert!(
            report.functions()[&crate::VirFunctionId::new(1)]
                .cfg()
                .returns()
                .iter()
                .all(|r| r
                    .state()
                    .allocations()
                    .keys()
                    .all(|id| !matches!(id, crate::AbstractAllocationId::InductiveLoan { .. })))
        );
        let mut erased_effects = summary.clone();
        if writable {
            erased_effects.effects.may_write = Knowledge::Known(vec![]);
        } else {
            erased_effects.effects.may_read = Knowledge::Known(vec![]);
        }
        assert!(
            erased_effects
                .validate_structure(&program, crate::VirFunctionId::new(1), Default::default())
                .is_err()
        );
        let child = ResourceName::InductiveChild { parameter: 0 };
        assert!(
            matches!(&summary.effects.may_read, Knowledge::Known(ranges) if ranges.iter().any(|r| r.resource == child))
        );
        if writable {
            assert!(
                matches!(&summary.effects.may_write, Knowledge::Known(ranges) if ranges.iter().any(|r| r.resource == child))
            );
        }
        assert!(summary.input_resources.iter().all(|r| r.name != child));
        for world in [false, true] {
            for mutation in 0..4 {
                let mut bad = summary.clone();
                let effects = if world {
                    let Knowledge::Known(alternatives) = &mut bad.normal_returns else {
                        panic!()
                    };
                    &mut alternatives[0].worlds[0].effects
                } else {
                    &mut bad.effects
                };
                let footprint = SummaryFootprint {
                    resource: if mutation == 0 {
                        ResourceName::InductiveChild { parameter: 2 }
                    } else {
                        child.clone()
                    },
                    range: if mutation == 1 {
                        SummaryRange::Unknown
                    } else {
                        SummaryRange::Exact(
                            ByteRange::new(0, if mutation == 2 { 17 } else { 8 }).unwrap(),
                        )
                    },
                };
                if mutation == 3 {
                    effects.may_free = Knowledge::Known(vec![footprint.resource]);
                } else if writable {
                    effects.may_write = Knowledge::Known(vec![footprint]);
                } else {
                    effects.may_read = Knowledge::Known(vec![footprint]);
                }
                assert!(!callable_profile(&bad), "world {world} mutation {mutation}");
            }
        }
    }
}

#[test]
fn stable_inductive_loop_summary_replays_body_and_retains_temporary_write_effects() {
    let source = include_str!("../../../../spec/cases/verify/inductive-loop.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("loop-summary", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let id = crate::VirFunctionId::new(1);
    let summary = report.functions()[&id].summary();
    assert!(callable_profile(summary));
    summary
        .validate_structure(&program, id, Default::default())
        .unwrap();
    assert!(matches!(&summary.effects.may_write, Knowledge::Known(ranges) if !ranges.is_empty()));
    let mut bad = summary.clone();
    bad.effects.may_write = Knowledge::Known(vec![]);
    assert!(
        bad.validate_structure(&program, id, Default::default())
            .is_err()
    );
}

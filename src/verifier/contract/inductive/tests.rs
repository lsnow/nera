use super::*;
use crate::predicate_logic::{WitnessArguments, inductive::*};
use crate::verifier::{PermissionAvailability, transfer_instruction_with_memory};
use crate::{VirLocation, VirPredicateId, VirTerminator, VirValidationErrorKind};

const SOURCE: &str = "struct Node { value:u64,next:ptr<Node>, }
    predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
    fn relay(n:u64,p:Own<Node>,end:ptr<Node>)->Own<Node> { return p; }
    fn main()->u64 { return 0; }";

pub(in crate::verifier) fn with_conditional_cfg(
    branch: bool,
    check: impl FnOnce(
        &crate::ResolvedVirUnit<'_>,
        &crate::VirFunction,
        &Interface,
        &crate::verifier::FunctionCfgAnalysis,
    ),
) {
    let source = if branch {
        SOURCE.replace("{ return p; }", "{ if n == 0 { return p; } return p; }")
    } else {
        SOURCE.to_owned()
    };
    let (_, interface, _, _) = fixture_for_source(&source);
    let output = crate::analyze(&crate::SourceFile::from_text("boundary.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let function = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relay")
        .unwrap();
    let mut contracts = instantiate_contracts(&program).unwrap();
    contracts
        .contracts
        .get_mut(&function.contract)
        .unwrap()
        .inductive = Some(interface.clone());
    let cfg = crate::verifier::cfg::analyze_function_cfg_with_contracts(
        &program,
        function.id,
        &contracts,
        Default::default(),
    )
    .unwrap();
    assert!(cfg.all_obligations_proven(), "{:?}", cfg.obligations());
    check(&program, function, &interface, &cfg);
}

#[test]
fn inductive_summary_replays_each_return_and_preserves_typed_input_coordinates() {
    with_conditional_cfg(true, |program, function, interface, cfg| {
        use crate::verifier::summary::{ValueCoordinate, ValueEpoch, inductive::project_interface};
        let abi = &program
            .runtime()
            .abis
            .function(function.id)
            .unwrap()
            .signature;
        let projected =
            project_interface(interface, function, abi, program.runtime().memory, cfg).unwrap();
        assert_eq!(
            projected,
            project_interface(interface, function, abi, program.runtime().memory, cfg).unwrap()
        );
        let (summary, entry) = projected;
        assert_eq!(cfg.returns().len(), 2);
        assert_eq!(summary.returns.len(), 2);
        assert_eq!(summary.inputs.len(), 1);
        assert_eq!(
            (summary.inputs[0].pointer, summary.inputs[0].permission),
            (1, 2)
        );
        assert_eq!(
            summary.inputs[0]
                .arguments
                .iter()
                .map(|(_, r)| &r.coordinate)
                .collect::<Vec<_>>(),
            [
                &ValueCoordinate::Parameter(1),
                &ValueCoordinate::Parameter(3),
                &ValueCoordinate::Parameter(0)
            ]
        );
        assert_eq!(summary.inputs[0].arguments[2].0, LogicType::U64);
        for (index, returned) in summary.returns.iter().enumerate() {
            assert_eq!(
                (
                    returned.return_evidence,
                    returned.input,
                    returned.pointer,
                    returned.permission
                ),
                (index, 0, 0, 1)
            );
            assert_eq!(returned.arguments[0].1.epoch, ValueEpoch::Post);
            assert_eq!(
                returned.arguments[0].1.coordinate,
                ValueCoordinate::Result(0)
            );
            assert!(
                returned.arguments[1..]
                    .iter()
                    .all(|(_, r)| r.epoch == ValueEpoch::Pre)
            );
        }
        assert_eq!(entry.predicate_instance_count(), 0);
        assert_eq!(cfg.function_entry_state().predicate_instance_count(), 1);
        assert_eq!(
            entry.allocations(),
            cfg.function_entry_state().allocations()
        );
        let input = function
            .blocks
            .iter()
            .find(|b| b.id == function.entry)
            .unwrap()
            .parameters[2]
            .id;
        assert!(
            matches!(entry.value(input), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Available)
        );
        assert!(
            matches!(cfg.function_entry_state().value(input), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
        );
        // Injected conditional contracts are not the canonical program metadata.
        // In particular, the main projector cannot publish them under that binding.
        assert!(
            crate::verifier::summary::project(
                program,
                function,
                cfg,
                &[],
                &[],
                crate::verifier::summary::SummaryBinding::new(
                    crate::verifier::summary::SummaryBinding::unit(program),
                    function.id,
                    Default::default()
                )
            )
            .is_err()
        );
    });
}

#[test]
fn inductive_summary_rejects_relabeling_entry_or_return_arguments() {
    with_conditional_cfg(false, |program, function, interface, cfg| {
        let abi = &program
            .runtime()
            .abis
            .function(function.id)
            .unwrap()
            .signature;
        for mutation in 0..4 {
            let mut changed = interface.clone();
            match mutation {
                0 => {
                    changed.ensures.as_mut().unwrap().arguments.inputs[1].1 =
                        WitnessInput::Scalar(1)
                }
                1 => changed.requires.arguments.inputs[1].1 = WitnessInput::Scalar(1),
                2 => changed.requires.holder += 1,
                _ => changed.ensures.as_mut().unwrap().bindings[0].1 = 0,
            }
            assert!(
                crate::verifier::summary::inductive::project_interface(
                    &changed,
                    function,
                    abi,
                    program.runtime().memory,
                    cfg,
                )
                .is_err(),
                "mutation {mutation}"
            );
        }
        let ordinary = crate::verifier::cfg::analyze_function_cfg_with_contracts(
            program,
            function.id,
            &instantiate_contracts(program).unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(
            crate::verifier::summary::inductive::project_interface(
                interface,
                function,
                abi,
                program.runtime().memory,
                &ordinary,
            )
            .is_err(),
            "an owner-only body has no opaque input evidence"
        );
    });
}

// Use a genuinely lowered owner ABI and ordinary return body. The candidate
// inductive tables remain unvalidated for execution, as in frontend tests.
fn fixture() -> (VirUnit, Interface, ResourceState, Vec<VirValueId>) {
    fixture_for_source(SOURCE)
}

fn fixture_for_source(text: &str) -> (VirUnit, Interface, ResourceState, Vec<VirValueId>) {
    let source = crate::SourceFile::from_text("boundary.nera", text);
    let output = crate::analyze(&source);
    let mut unit = output.vir().expect("ordinary owner ABI").as_unit().clone();
    let node = unit.specs.predicates()[0]
        .representation
        .as_ref()
        .unwrap()
        .as_finite()
        .unwrap()
        .resources[0]
        .pointee;
    let body = InductiveDefinition {
        parameters: vec![
            InductiveBinder {
                name: "root".into(),
                ty: LogicType::Address(node),
            },
            InductiveBinder {
                name: "end".into(),
                ty: LogicType::Address(node),
            },
            InductiveBinder {
                name: "limit".into(),
                ty: LogicType::U64,
            },
        ],
        guard: AddressRelation {
            left: InductiveTerm::Parameter(0),
            right: InductiveTerm::Parameter(1),
            equal: true,
        },
        base: InductiveBranch::default(),
        step: InductiveBranch {
            owns: vec![InductiveTerm::Parameter(0)],
            initialized: vec![InductiveTerm::Parameter(0)],
            children: vec![vec![
                InductiveTerm::Field { root: 0, field: 1 },
                InductiveTerm::Parameter(1),
                InductiveTerm::Parameter(2),
            ]],
            ..Default::default()
        },
    };
    let function = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.name == "relay")
        .unwrap();
    let function_id = function.id;
    let inputs: Vec<_> = function.blocks[0].parameters.iter().map(|v| v.id).collect();
    let origin = unit
        .source_map
        .origin_at(VirLocation::FunctionEntry {
            function: function_id,
        })
        .unwrap()
        .id;
    unit.specs.predicates_mut()[0].representation = Some(PredicateBody::Inductive(Box::new(body)));
    for ensures in [false, true] {
        unit.specs
            .predicate_interfaces_mut()
            .push(VirPredicateInterface {
                predicate: VirPredicateId::new(0),
                function: function_id,
                ensures,
                in_place: false,
                holder: if ensures { 0 } else { 1 },
                bindings: vec![if ensures { (0, 1) } else { (1, 2) }],
                fields: vec![vec![]],
                origin,
                arguments: WitnessArguments {
                    inputs: vec![
                        (
                            LogicType::Address(node),
                            if ensures {
                                WitnessInput::Result(0)
                            } else {
                                WitnessInput::Scalar(1)
                            },
                        ),
                        (LogicType::Address(node), WitnessInput::Scalar(3)),
                        (LogicType::U64, WitnessInput::Scalar(0)),
                    ],
                    ..Default::default()
                },
            });
    }
    assert!(matches!(
        unit.validate().unwrap_err().kind(),
        VirValidationErrorKind::PredicateBodyFeatureGated(_)
    ));
    let interface = Interface::instantiate(&unit, function_id).unwrap().unwrap();
    let mut state = ResourceState::new();
    let allocation = AbstractAllocationId::new(0);
    let shape = unit.memory.object_shape(node).unwrap();
    state
        .define_allocation(
            allocation,
            AbstractAllocation::new(crate::VirRegionId::new(0), shape.size_bytes(), 8).unwrap(),
        )
        .unwrap();
    state
        .define_value(inputs[0], AbstractValue::U64(U64Interval::unknown()))
        .unwrap();
    state
        .define_value(
            inputs[1],
            AbstractValue::Pointer(
                AbstractPointer::new(
                    AbstractProvenance::Known(allocation),
                    U64Interval::exact(0),
                    GuaranteedAlignment::new(8).unwrap(),
                )
                .with_memory_access(Some(node)),
            ),
        )
        .unwrap();
    state
        .define_value(
            inputs[2],
            AbstractValue::Permission(AbstractPermission::new(
                AbstractProvenance::Known(allocation),
                AbstractByteRange::Exact(ByteRange::new(0, shape.size_bytes()).unwrap()),
                AccessPermission::Write,
                FreeCapability::Yes,
            )),
        )
        .unwrap();
    state
        .define_value(
            inputs[3],
            AbstractValue::Pointer(
                AbstractPointer::new(
                    AbstractProvenance::Unknown,
                    U64Interval::unknown(),
                    GuaranteedAlignment::new(1).unwrap(),
                )
                .with_memory_access(Some(node)),
            ),
        )
        .unwrap();
    state.seed_parameter_origins(function_id, &inputs);
    state.seed_address_origins(function_id, &inputs);
    (unit, interface, state, inputs)
}

fn body(unit: &VirUnit, entry: &ResourceState) -> (ResourceState, Vec<VirValueId>) {
    let function = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.name == "relay")
        .unwrap();
    let mut state = entry.clone();
    for instruction in &function.blocks[0].instructions {
        let transfer = transfer_instruction_with_memory(&state, instruction, &unit.memory).unwrap();
        assert!(
            transfer.all_obligations_proven(),
            "{:?}",
            transfer.obligations()
        );
        state = transfer.state().clone();
    }
    let VirTerminator::Return { values } = &function.blocks[0].terminator.terminator else {
        panic!()
    };
    (state, values.clone())
}

#[test]
fn opaque_contract_entry_and_real_owner_return_preserve_identity_without_initializing_root() {
    let (unit, interface, mut state, inputs) = fixture();
    let before = state.clone();
    interface.install_entry(&mut state, &inputs).unwrap();
    assert_eq!(state.allocations(), before.allocations());
    let instance = state
        .inductive_predicate_instance(PredicateHolder(1))
        .unwrap();
    assert_eq!(instance.branch(), None);
    assert_eq!(state.predicate_instance_count(), 1);
    let entry = state.clone();
    let (mut state, results) = body(&unit, &entry);
    let before_export = state.clone();
    interface
        .export_post(&mut state, &entry, &inputs, &results)
        .unwrap();
    assert_eq!(state.predicate_instance_count(), 0);
    assert_eq!(state.allocations(), entry.allocations());
    let Some(AbstractValue::Permission(permission)) = state.value(results[1]) else {
        panic!()
    };
    assert_eq!(permission.availability(), PermissionAvailability::Available);
    assert!(
        interface
            .export_post(&mut state, &entry, &inputs, &results)
            .is_err(),
        "no double return"
    );
    let mut replay = before_export;
    interface
        .export_post(&mut replay, &entry, &inputs, &results)
        .unwrap();
    assert_eq!(replay, state, "independent component replay");
}

#[test]
fn opaque_contract_post_uses_entry_snapshots_including_symbolic_addresses() {
    let (unit, interface, mut entry, inputs) = fixture();
    interface.install_entry(&mut entry, &inputs).unwrap();
    let (mut exit, results) = body(&unit, &entry);
    // Old parameter facts may be absent or replaced at the exit. Ensures reads
    // the original input epoch, not a newly observed scalar/address value.
    *exit.value_mut(inputs[0]).unwrap() = AbstractValue::U64(U64Interval::exact(99));
    *exit.value_mut(inputs[3]).unwrap() = AbstractValue::Pointer(AbstractPointer::null());
    interface
        .export_post(&mut exit, &entry, &inputs, &results)
        .unwrap();
    assert_eq!(
        exit.value(inputs[0]),
        Some(&AbstractValue::U64(U64Interval::exact(99)))
    );
    assert_eq!(
        exit.value(inputs[3]),
        Some(&AbstractValue::Pointer(AbstractPointer::null()))
    );
}

#[test]
fn opaque_contract_rejects_missing_pair_malformed_slots_and_foreign_post_definition() {
    let (base, _, _, _) = fixture();
    let function = base.specs.predicate_interfaces()[0].function;
    for mutation in 0..6 {
        let mut unit = base.clone();
        match mutation {
            0 => {
                unit.specs.predicate_interfaces_mut().pop();
            }
            1 => unit.specs.predicate_interfaces_mut()[1].ensures = false,
            2 => unit.specs.predicate_interfaces_mut()[1].predicate = VirPredicateId::new(99),
            3 => unit.specs.predicate_interfaces_mut()[0].bindings[0].1 = 1,
            4 => {
                unit.specs.predicate_interfaces_mut()[1].arguments.inputs[0].1 =
                    WitnessInput::Scalar(1)
            }
            5 => {
                let extra = unit.specs.predicate_interfaces()[0].clone();
                unit.specs.predicate_interfaces_mut().push(extra);
            }
            _ => unreachable!(),
        }
        assert!(
            Interface::instantiate(&unit, function).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn opaque_contract_rejects_missing_authority_changed_root_and_wrong_return_atomically() {
    let (unit, interface, input, inputs) = fixture();
    let mut invalid = input.clone();
    let Some(AbstractValue::Permission(p)) = invalid.value(inputs[2]).copied() else {
        panic!()
    };
    *invalid.value_mut(inputs[2]).unwrap() =
        AbstractValue::Permission(p.with_availability(PermissionAvailability::Consumed));
    let before = invalid.clone();
    assert!(interface.install_entry(&mut invalid, &inputs).is_err());
    assert_eq!(invalid, before);
    let mut entry = input;
    interface.install_entry(&mut entry, &inputs).unwrap();
    let (exit, results) = body(&unit, &entry);
    for mutation in 0..4 {
        let mut exit = exit.clone();
        let mut results = results.clone();
        match mutation {
            0 => results[1] = inputs[2], // consumed old owner carrier
            1 => results[0] = inputs[3], // endpoint is not returned owner
            2 => {
                exit.allocation_mut(AbstractAllocationId::new(0))
                    .unwrap()
                    .mark_initialized(ByteRange::new(0, 8).unwrap())
                    .unwrap();
            }
            3 => {
                results.pop();
            }
            _ => unreachable!(),
        }
        let before = exit.clone();
        assert!(
            interface
                .export_post(&mut exit, &entry, &inputs, &results)
                .is_err(),
            "mutation {mutation}"
        );
        assert_eq!(exit, before, "failed export is atomic");
    }
}

#[test]
fn opaque_contract_cannot_project_a_finite_owner_only_summary() {
    let (unit, interface, mut state, inputs) = fixture();
    let function = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == interface.requires.function)
        .unwrap();
    let mut contract = InstantiatedContract::new(
        function.contract,
        function.signature.clone(),
        ContractState::new(function.signature.parameters.len()),
        ContractState::new(function.signature.results.len()),
    )
    .unwrap();
    contract.inductive = Some(interface);
    assert!(contract.has_explicit_contract());
    contract
        .install_predicate_entry(&mut state, &inputs)
        .unwrap();
    assert!(contract.predicate_entry_abi_view(&state, &inputs).is_err());
}

#[test]
fn opaque_exit_rejects_a_recreated_obligation_and_shared_budget_exhaustion() {
    let (unit, interface, mut entry, inputs) = fixture();
    interface.install_entry(&mut entry, &inputs).unwrap();
    let (mut exit, results) = body(&unit, &entry);
    let before = exit.clone();
    let params = [
        ExitArgument::Result(
            typed(interface.definition.body.parameters[0].ty, 0, &results).unwrap(),
        ),
        ExitArgument::Entry(typed(interface.definition.body.parameters[1].ty, 3, &inputs).unwrap()),
        ExitArgument::Entry(typed(LogicType::U64, 0, &inputs).unwrap()),
    ];
    let mut budget = LogicBudget::default();
    while budget.charge(1).is_ok() {}
    assert!(
        boundary::return_at_exit(
            &entry,
            &exit,
            &interface.memory,
            &interface.definition,
            PredicateHolder(1),
            &params,
            binding(interface.ensures.as_ref().unwrap(), &results).unwrap(),
            &mut budget
        )
        .is_err()
    );
    assert_eq!(exit, before);
    interface
        .export_post(&mut exit, &entry, &inputs, &results)
        .unwrap();
    let mut new_inputs = inputs.clone();
    new_inputs[1] = results[0];
    new_inputs[2] = results[1];
    interface.install_entry(&mut exit, &new_inputs).unwrap();
    let recreated = exit.clone();
    assert!(
        interface
            .export_post(&mut exit, &entry, &inputs, &results)
            .is_err()
    );
    assert_eq!(exit, recreated);
}

#[test]
fn cfg_consumes_conditional_entry_and_checks_the_actual_owner_return() {
    let (_, interface, _, _) = fixture();
    let output = crate::analyze(&crate::SourceFile::from_text("boundary.nera", SOURCE));
    let program = output.vir().unwrap().resolve().unwrap();
    let function = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relay")
        .unwrap();
    let mut contracts = instantiate_contracts(&program).unwrap();
    // Inject only the private analysis contract over an already validated
    // ordinary runtime body. This does not admit recursive source or manufacture
    // a ValidatedVirUnit bypassing the execution gate.
    contracts
        .contracts
        .get_mut(&function.contract)
        .unwrap()
        .inductive = Some(interface.clone());
    let analyze = |contracts: &InstantiatedContracts| {
        crate::verifier::cfg::analyze_function_cfg_with_contracts(
            &program,
            function.id,
            contracts,
            Default::default(),
        )
        .unwrap()
    };
    let cfg = analyze(&contracts);
    assert!(cfg.all_obligations_proven(), "{:?}", cfg.obligations());
    assert_eq!(cfg.function_entry_state().predicate_instance_count(), 1);
    assert_eq!(cfg.returns().len(), 1);
    assert_eq!(cfg.returns()[0].state().predicate_instance_count(), 0);
    assert_eq!(cfg, analyze(&contracts));
    // A different endpoint in ensures is typed, but not the input obligation.
    contracts
        .contracts
        .get_mut(&function.contract)
        .unwrap()
        .inductive
        .as_mut()
        .unwrap()
        .ensures
        .as_mut()
        .unwrap()
        .arguments
        .inputs[1]
        .1 = WitnessInput::Scalar(1);
    let rejected = analyze(&contracts);
    assert!(rejected.obligations().iter().any(|o| matches!(
        o.obligation().kind(),
        crate::verifier::ResourceObligationKind::PredicateInterfaceValid { ensures: true, .. }
    ) && !o.obligation().is_proven()));
}

#[test]
fn ordinary_call_cannot_use_the_conditional_body_contract_as_a_certificate() {
    let (_, interface, _, _) = fixture();
    let text = SOURCE.replace(
        "fn main()->u64 { return 0; }",
        "fn main()->u64 {
        let end=null<Node>(); let p=alloc<Node>(1); p.value=42; p.next=end;
        let q=relay(42,p,end); free(q); return 0; }",
    );
    let output = crate::analyze(&crate::SourceFile::from_text("call.nera", text));
    let program = output.vir().unwrap().resolve().unwrap();
    let function = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relay")
        .unwrap();
    let mut contracts = instantiate_contracts(&program).unwrap();
    contracts
        .contracts
        .get_mut(&function.contract)
        .unwrap()
        .inductive = Some(interface);
    let main = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap();
    let cfg = crate::verifier::cfg::analyze_function_cfg_with_contracts(
        &program,
        main.id,
        &contracts,
        Default::default(),
    )
    .unwrap();
    assert!(cfg.obligations().iter().any(|o| matches!(
        o.obligation().kind(),
        crate::verifier::ResourceObligationKind::PredicateInterfaceValid { ensures: false, .. }
    ) && o.obligation().status()
        == ObligationStatus::Refuted));
}

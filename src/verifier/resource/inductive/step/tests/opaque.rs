use super::*;

#[test]
fn caller_package_moves_real_hidden_records_to_fresh_return_ssa_atomically() {
    use crate::verifier::resource::inductive::boundary::prepare_call;
    let (f, d, caller, _, _) = nested();
    let old = caller.clone();
    let prepared = prepare_call(
        &caller,
        &f.memory,
        &d,
        &f.parameters,
        f.head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    let view = prepared.abi_view();
    assert!(view.predicates.inductive.is_empty());
    assert!(view.predicates.sealed_inductive.is_empty());
    assert_eq!(view.allocations, caller.allocations);
    assert!(
        matches!(view.value(f.head.permission), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Available)
    );
    let result = PredicateBinding {
        pointer: VirValueId::new(900),
        permission: VirValueId::new(901),
    };
    let returned = prepared
        .return_unchanged(result, &mut LogicBudget::default())
        .unwrap();
    assert_eq!(caller, old);
    assert_eq!(returned.allocations, caller.allocations);
    assert_eq!(
        returned.predicates.sealed_inductive,
        caller.predicates.sealed_inductive
    );
    assert_eq!(token(&returned, 0), token(&caller, 0));
    assert!(
        matches!(returned.value(result.permission), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
    );
    assert!(
        prepare_call(
            &returned,
            &f.memory,
            &d,
            &f.parameters,
            f.head,
            &mut LogicBudget::default()
        )
        .is_err(),
        "the old carrier cannot be passed twice"
    );
    let mut parameters = f.parameters.clone();
    parameters[0].id = result.pointer;
    assert!(
        prepare_call(
            &returned,
            &f.memory,
            &d,
            &parameters,
            result,
            &mut LogicBudget::default()
        )
        .is_ok()
    );
    let mut rebased = f;
    rebased.head = result;
    rebased.parameters = parameters;
    let opened = run(
        &returned,
        &rebased,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&returned, 0),
            parameters: rebased.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(9),
        },
    )
    .unwrap();
    assert!(
        opened
            .inductive_predicate_instance(PredicateHolder(9))
            .is_some(),
        "the actual child survives the call"
    );
}

#[test]
fn caller_package_rejects_bad_arguments_occupied_results_and_exhausted_budget() {
    use crate::verifier::resource::inductive::boundary::prepare_call;
    let (f, d, caller, _, _) = nested();
    let before = caller.clone();
    let mut wrong = f.parameters.clone();
    wrong[1] = wrong[0];
    assert!(
        prepare_call(
            &caller,
            &f.memory,
            &d,
            &wrong,
            f.head,
            &mut LogicBudget::default()
        )
        .is_err()
    );
    for result in [
        f.head,
        PredicateBinding {
            pointer: VirValueId::new(900),
            permission: VirValueId::new(900),
        },
    ] {
        let prepared = prepare_call(
            &caller,
            &f.memory,
            &d,
            &f.parameters,
            f.head,
            &mut LogicBudget::default(),
        )
        .unwrap();
        assert!(
            prepared
                .return_unchanged(result, &mut LogicBudget::default())
                .is_err()
        );
    }
    let prepared = prepare_call(
        &caller,
        &f.memory,
        &d,
        &f.parameters,
        f.head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    let mut budget = LogicBudget::default();
    while budget.charge(1).is_ok() {}
    assert!(
        prepared
            .return_unchanged(
                PredicateBinding {
                    pointer: VirValueId::new(900),
                    permission: VirValueId::new(901)
                },
                &mut budget
            )
            .is_err()
    );
    assert!(prepare_call(&caller, &f.memory, &d, &f.parameters, f.head, &mut budget).is_err());
    assert_eq!(caller, before);
}
use crate::verifier::resource::inductive::boundary::{
    AssumedParameter, assume_parameter, return_parameter,
};

pub(super) fn frame() -> (
    Fixture,
    InductiveResourceDefinition,
    ResourceState,
    Vec<VirValue>,
    PredicateBinding,
) {
    let (f, definition, mut state, parameters, head) = nested();
    // An independent body-entry world: ordinary owner ABI parameters only.
    // In particular there is no stored base/step record for the unknown tail.
    for entry in state
        .predicates
        .inductive
        .values()
        .chain(state.predicates.sealed_inductive.values())
    {
        if let Some(carrier) = entry.construction.carrier() {
            state.values.insert(
                carrier.binding.unwrap().permission,
                AbstractValue::Permission(carrier.permission),
            );
        }
    }
    state.predicates = PredicateLedger::new();
    let allocation = state.allocation_mut(AbstractAllocationId::new(0)).unwrap();
    allocation.clear_address_contents();
    allocation.clear_scalar_contents();
    (f, definition, state, parameters, head)
}

fn assume(
    f: &Fixture,
    d: &InductiveResourceDefinition,
    state: &ResourceState,
    parameters: &[VirValue],
    head: PredicateBinding,
) -> (ResourceState, AssumedParameter) {
    let before = state.clone();
    let result = assume_parameter(
        state,
        &f.memory,
        d,
        PredicateHolder(1),
        parameters,
        head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(*state, before);
    result
}

fn return_tail(
    state: &ResourceState,
    assumption: &AssumedParameter,
    parameters: &[VirValue],
) -> Result<ResourceState, InductiveCheckError> {
    let before = state.clone();
    let result = return_parameter(
        state,
        assumption,
        PredicateHolder(1),
        parameters,
        &mut LogicBudget::default(),
    );
    assert_eq!(*state, before);
    result
}

fn wrap(f: &Fixture, state: &ResourceState) -> StepEffect {
    StepEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        head: f.head,
        tail: PredicateHolder(1),
        tail_instance: token(state, 1),
    }
}
fn unwrap(f: &Fixture, state: &ResourceState) -> StepEffect {
    StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(state, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(1),
    }
}

#[test]
fn local_constructor_wraps_and_restores_an_unenumerated_tail() {
    let (f, d, input, params, head) = frame();
    let (opaque, assumption) = assume(&f, &d, &input, &params, head);
    assert!(opaque.predicates.sealed_inductive.is_empty());
    assert_eq!(opaque.predicates.inductive.len(), 1);
    assert_eq!(
        opaque.predicates.inductive[&PredicateHolder(1)].branch(),
        None
    );
    assert!(
        opaque
            .empty_predicate_instance(PredicateHolder(1))
            .is_none()
    );
    let id = token(&opaque, 1);
    let folded = run(&opaque, &f, &d, &wrap(&f, &opaque)).unwrap();
    assert_eq!(folded.predicates.sealed_inductive.len(), 1);
    assert_eq!(folded.predicates.sealed_inductive[&id].branch(), None);
    let opened = run(&folded, &f, &d, &unwrap(&f, &folded)).unwrap();
    let refolded = run(
        &opened,
        &f,
        &d,
        &StepEffect::Refold {
            holder: PredicateHolder(0),
            instance: token(&opened, 0),
            opening: opened.inductive_opening(PredicateHolder(0)).unwrap(),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(1),
        },
    )
    .unwrap();
    let opened = run(&refolded, &f, &d, &unwrap(&f, &refolded)).unwrap();
    assert_eq!(
        return_tail(&opened, &assumption, &params),
        error(PredicateError::OutstandingCleanup)
    );
    let freed = super::lifecycle::free(&opened, &f, f.head);
    let finished = run(
        &freed,
        &f,
        &d,
        &StepEffect::Finish {
            holder: PredicateHolder(0),
            instance: token(&freed, 0),
            opening: freed.inductive_opening(PredicateHolder(0)).unwrap(),
            tail: TailDisposition::Retain {
                holder: PredicateHolder(1),
            },
        },
    )
    .unwrap();
    assert_eq!(token(&finished, 1), id);
    let returned = return_tail(&finished, &assumption, &params).unwrap();
    assert_eq!(returned.predicate_instance_count(), 0);
    assert!(returned.predicates.sealed_inductive.is_empty());
    assert_eq!(
        returned.values[&head.permission],
        input.values[&head.permission]
    );
    assert_eq!(returned.allocations, finished.allocations);
    assert_eq!(
        return_tail(&returned, &assumption, &params),
        error(PredicateError::MissingHolder)
    );
}

#[test]
fn opaque_is_neither_an_empty_constructor_nor_an_openable_step() {
    let (f, d, input, params, head) = frame();
    let (state, _) = assume(&f, &d, &input, &params, head);
    let id = token(&state, 1);
    for effect in [
        EmptyEffect::Unfold {
            holder: PredicateHolder(1),
            instance: id,
        },
        EmptyEffect::Finish {
            holder: PredicateHolder(1),
            instance: id,
        },
        EmptyEffect::Move {
            source: PredicateHolder(1),
            destination: PredicateHolder(9),
            instance: id,
        },
        EmptyEffect::Refold {
            holder: PredicateHolder(1),
            instance: id,
            parameters: params.clone(),
            witnesses: vec![],
        },
    ] {
        assert_eq!(
            transfer_empty(&state, &f.memory, &d, 0, &effect),
            error(PredicateError::UnsupportedStorage)
        );
    }
    assert_eq!(
        run(
            &state,
            &f,
            &d,
            &StepEffect::Unfold {
                holder: PredicateHolder(1),
                instance: id,
                parameters: params,
                witnesses: vec![None, None],
                tail: PredicateHolder(9),
            }
        ),
        error(PredicateError::InvalidBinding)
    );
    assert!(state.inductive_opening(PredicateHolder(1)).is_none());
    assert!(state.inductive_direct_child(PredicateHolder(1)).is_none());
}

#[test]
fn entry_assumption_needs_real_unique_owner_and_well_typed_arguments() {
    let (f, d, original, params, head) = frame();
    for mode in 0..5 {
        let mut input = original.clone();
        let mut args = params.clone();
        match mode {
            0 => {
                input.values.remove(&head.permission);
            }
            1 => {
                input
                    .values
                    .insert(VirValueId::new(90), input.values[&head.permission]);
            }
            2 => {
                input.values.insert(
                    head.pointer,
                    AbstractValue::Pointer(AbstractPointer::null()),
                );
            }
            3 => {
                args.pop();
            }
            _ => {
                args[0] = f.parameters[0];
            }
        }
        let before = input.clone();
        assert!(
            assume_parameter(
                &input,
                &f.memory,
                &d,
                PredicateHolder(1),
                &args,
                head,
                &mut LogicBudget::default()
            )
            .is_err()
        );
        assert_eq!(input, before);
    }
}

#[test]
fn opaque_return_rejects_lost_changed_or_aliased_responsibility() {
    let (f, d, input, params, head) = frame();
    let (original, assumption) = assume(&f, &d, &input, &params, head);
    for mode in 0..7 {
        let mut state = original.clone();
        match mode {
            0 => {
                state.predicates.inductive.remove(&PredicateHolder(1));
            }
            1 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(1))
                    .unwrap()
                    .id = InductiveInstanceId(999);
            }
            2 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(1))
                    .unwrap()
                    .stale = true;
            }
            3 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(1))
                    .unwrap()
                    .arguments
                    .clear();
            }
            4 => {
                state.values.remove(&head.permission);
            }
            5 => {
                state
                    .values
                    .insert(VirValueId::new(90), input.values[&head.permission]);
            }
            _ => {
                state.predicates.inductive.insert(
                    PredicateHolder(9),
                    state.predicates.inductive[&PredicateHolder(1)].clone(),
                );
            }
        }
        assert!(return_tail(&state, &assumption, &params).is_err());
    }
    let mut changed_args = params.clone();
    changed_args[0] = f.parameters[0];
    assert_eq!(
        return_tail(&original, &assumption, &changed_args),
        error(PredicateError::InvalidBinding)
    );
}

#[test]
fn opaque_reserves_its_carrier_and_cannot_alias_a_new_head() {
    let (f, d, input, params, head) = frame();
    let (state, _) = assume(&f, &d, &input, &params, head);
    for instruction in [
        crate::VirInstruction::Free {
            pointer: head.pointer,
            permission: head.permission,
        },
        crate::VirInstruction::Load {
            result: VirValue {
                id: VirValueId::new(99),
                ty: VirType::U64,
            },
            pointer: head.pointer,
            permission: head.permission,
            access: f.node,
        },
    ] {
        let result = crate::verifier::transfer_instruction_with_memory(
            &state,
            &crate::SpannedVirInstruction {
                instruction,
                source_span: crate::ByteSpan::new(0, 1).unwrap(),
            },
            &f.memory,
        );
        assert!(result.is_err() || !result.unwrap().all_obligations_proven());
    }
    let mut forged = state.clone();
    forged
        .values
        .insert(head.permission, input.values[&head.permission]);
    assert!(
        run(
            &forged,
            &f,
            &d,
            &StepEffect::Fold {
                holder: PredicateHolder(9),
                parameters: params,
                witnesses: vec![None, None],
                head,
                tail: PredicateHolder(1),
                tail_instance: token(&forged, 1),
            }
        )
        .is_err()
    );
}

#[test]
fn opaque_entry_and_return_respect_shared_budget_without_partial_commit() {
    let (f, d, input, params, head) = frame();
    let (state, assumption) = assume(&f, &d, &input, &params, head);
    let mut budget = LogicBudget::default();
    while budget.charge(1).is_ok() {}
    let before = input.clone();
    assert!(
        assume_parameter(
            &input,
            &f.memory,
            &d,
            PredicateHolder(1),
            &params,
            head,
            &mut budget
        )
        .is_err()
    );
    assert_eq!(input, before);
    let before = state.clone();
    assert!(
        return_parameter(
            &state,
            &assumption,
            PredicateHolder(1),
            &params,
            &mut budget
        )
        .is_err()
    );
    assert_eq!(state, before);
}

#[test]
fn caller_check_requires_a_real_package_and_current_argument_identity() {
    use crate::verifier::resource::inductive::boundary::check_argument;
    let (f, d, original, _, _) = nested();
    let check = |state: &ResourceState, parameters: &[VirValue], head| {
        let before = state.clone();
        let result = check_argument(
            state,
            &f.memory,
            &d,
            PredicateHolder(0),
            parameters,
            head,
            &mut LogicBudget::default(),
        );
        assert_eq!(*state, before);
        result
    };
    assert_eq!(check(&original, &f.parameters, f.head), Ok(()));
    let mut raw_only = original.clone();
    raw_only.predicates = PredicateLedger::new();
    assert_eq!(
        check(&raw_only, &f.parameters, f.head),
        Err(InductiveCheckError::Resource(PredicateError::MissingHolder))
    );
    let mut parameters = f.parameters.clone();
    parameters[0] = parameters[1];
    assert!(check(&original, &parameters, f.head).is_err());
    let mut lost = original.clone();
    let hidden = lost
        .predicates
        .sealed_inductive
        .values_mut()
        .find(|i| i.construction.carrier().is_some())
        .unwrap();
    hidden.construction.carrier_mut().unwrap().binding = None;
    assert!(check(&lost, &f.parameters, f.head).is_err());
    let wrong_carrier = PredicateBinding {
        permission: VirValueId::new(999),
        ..f.head
    };
    assert!(check(&original, &f.parameters, wrong_carrier).is_err());
}

#[test]
fn opaque_parameter_moves_with_its_real_ssa_carrier_before_return() {
    let (f, d, input, params, head) = frame();
    let (state, assumption) = assume(&f, &d, &input, &params, head);
    let permission = VirValueId::new(99);
    let moved = crate::verifier::transfer_instruction_with_memory(
        &state,
        &crate::SpannedVirInstruction {
            instruction: crate::VirInstruction::PermissionMove {
                result: VirValue {
                    id: permission,
                    ty: VirType::Permission,
                },
                source: head.permission,
            },
            source_span: crate::ByteSpan::new(0, 1).unwrap(),
        },
        &f.memory,
    )
    .unwrap();
    assert!(moved.all_obligations_proven());
    let moved = run(
        moved.state(),
        &f,
        &d,
        &StepEffect::Move {
            source: PredicateHolder(1),
            destination: PredicateHolder(9),
            instance: token(&state, 1),
            head: PredicateBinding { permission, ..head },
        },
    )
    .unwrap();
    let returned = return_parameter(
        &moved,
        &assumption,
        PredicateHolder(9),
        &params,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(returned.values[&permission], input.values[&head.permission]);
    assert_eq!(
        returned.values[&head.permission],
        state.values[&head.permission]
    );
    assert!(returned.predicates.inductive.is_empty());
}

#[test]
fn opaque_assumption_does_not_invent_a_branch_or_endpoint_initialization() {
    let (f, d, mut input, mut params, head) = frame();
    params[1] = params[0]; // root == end: the abstract predicate may be empty.
    params[3] = params[2];
    input
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .mark_uninitialized(ByteRange::new(0, 24).unwrap())
        .unwrap();
    let (opaque, assumption) = assume(&f, &d, &input, &params, head);
    assert_eq!(
        opaque.predicates.inductive[&PredicateHolder(1)].branch(),
        None
    );
    assert_eq!(opaque.allocations, input.allocations);
    assert_eq!(
        return_tail(&opaque, &assumption, &params)
            .unwrap()
            .allocations,
        input.allocations
    );
}

#[test]
fn isolated_call_hides_concrete_tail_and_restores_the_suspended_caller() {
    use crate::verifier::resource::inductive::boundary::enter_call;
    let (f, _, caller, _, _) = nested();
    let before = caller.clone();
    let (frame, callee) = enter_call(
        &caller,
        crate::VirFunctionId::new(7),
        PredicateHolder(0),
        &f.parameters,
        f.head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(caller, before);
    assert_eq!(caller.allocations.len(), 2);
    assert_eq!(callee.allocations.len(), 1);
    assert_eq!(callee.predicates.inductive.len(), 1);
    assert!(callee.predicates.sealed_inductive.is_empty());
    let tail = &callee.predicates.inductive[&PredicateHolder(0)];
    assert_eq!(tail.branch(), None);
    assert!(tail.witnesses.is_empty());
    // Last names the caller's interior node. It is an address identity in the
    // new frame, not an allocation slot that a new local could accidentally reuse.
    let AbstractValue::Pointer(last) = callee.values[&f.parameters[3].id] else {
        panic!()
    };
    assert_eq!(last.provenance(), AbstractProvenance::Unknown);
    assert!(last.address_origin.is_some());
    assert!(callee.value(VirValueId::new(1)).is_none()); // hidden child's owner
    let restored = frame
        .resume(
            &callee,
            PredicateHolder(0),
            &f.parameters,
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(restored.allocations, caller.allocations);
    assert_eq!(restored.values, caller.values);
    assert_eq!(restored.predicates, caller.predicates);
    assert_eq!(restored.loans, caller.loans);
    assert!(restored.next_predicate_scope >= callee.next_predicate_scope);
}

#[test]
fn isolated_call_refuses_lost_tail_changed_root_or_unclean_body() {
    use crate::verifier::resource::inductive::boundary::enter_call;
    let (f, _, caller, _, _) = nested();
    for mode in 0..5 {
        let (frame, mut callee) = enter_call(
            &caller,
            crate::VirFunctionId::new(7),
            PredicateHolder(0),
            &f.parameters,
            f.head,
            &mut LogicBudget::default(),
        )
        .unwrap();
        let root = callee.predicates.inductive[&PredicateHolder(0)]
            .construction
            .carrier()
            .unwrap()
            .allocation;
        match mode {
            0 => {
                callee.predicates.inductive.remove(&PredicateHolder(0));
            }
            1 => {
                callee
                    .allocation_mut(root)
                    .unwrap()
                    .mark_uninitialized(ByteRange::new(0, 8).unwrap())
                    .unwrap();
            }
            2 => {
                callee.allocations.insert(
                    AbstractAllocationId::new(99),
                    callee.allocations[&root].clone(),
                );
            }
            3 => {
                // A source record of the right declaration is not the original
                // opaque input, even with the body input's ID substituted.
                let id = token(&callee, 0);
                let mut concrete = caller.predicates.inductive[&PredicateHolder(0)].clone();
                concrete.id = id;
                callee
                    .predicates
                    .inductive
                    .insert(PredicateHolder(0), concrete);
            }
            _ => {
                callee.predicates.inductive.insert(
                    PredicateHolder(9),
                    callee.predicates.inductive[&PredicateHolder(0)].clone(),
                );
            }
        }
        let before = callee.clone();
        assert!(
            frame
                .resume(
                    &callee,
                    PredicateHolder(0),
                    &f.parameters,
                    &mut LogicBudget::default()
                )
                .is_err()
        );
        assert_eq!(callee, before);
    }
}

#[test]
fn isolated_call_checks_suspended_boundaries_and_budget_before_entry() {
    use crate::verifier::resource::inductive::boundary::enter_call;
    let (f, d, caller, _, _) = nested();
    let opened = run(&caller, &f, &d, &unwrap(&f, &caller)).unwrap();
    let before = opened.clone();
    assert!(
        enter_call(
            &opened,
            crate::VirFunctionId::new(7),
            PredicateHolder(1),
            &f.parameters,
            f.head,
            &mut LogicBudget::default()
        )
        .is_err()
    );
    assert_eq!(opened, before);
    let mut budget = LogicBudget::default();
    while budget.charge(1).is_ok() {}
    let before = caller.clone();
    assert!(
        enter_call(
            &caller,
            crate::VirFunctionId::new(7),
            PredicateHolder(0),
            &f.parameters,
            f.head,
            &mut budget
        )
        .is_err()
    );
    assert_eq!(caller, before);
}

#[test]
fn isolated_body_allocates_wraps_opens_frees_and_returns_the_original_tail() {
    use crate::VirInstruction as I;
    use crate::verifier::resource::inductive::boundary::enter_call;
    let (mut f, mut d, _) = setup();
    // The forward-chain profile does not require changing an opaque node's prev.
    d.body.step.relations.clear();
    d.body.step.children[0][2] = InductiveTerm::Parameter(2);
    f.parameters[3] = f.parameters[2];
    let mut base = f.parameters.clone();
    base[0] = base[1];
    let input = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters: base,
            witnesses: vec![],
        },
    )
    .unwrap();
    let caller = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let parameters = f.parameters.clone();
    let (frame, mut callee) = enter_call(
        &caller,
        crate::VirFunctionId::new(7),
        PredicateHolder(1),
        &parameters,
        f.head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(callee.allocations.len(), 1);
    assert!(callee.predicates.sealed_inductive.is_empty());
    let execute = |state: &ResourceState, instruction| {
        let output = crate::verifier::transfer_instruction_with_memory(
            state,
            &crate::SpannedVirInstruction {
                instruction,
                source_span: crate::ByteSpan::new(0, 1).unwrap(),
            },
            &f.memory,
        )
        .unwrap();
        assert!(
            output.all_obligations_proven(),
            "{:?}",
            output.obligations()
        );
        output.state().clone()
    };
    callee
        .define_value(
            VirValueId::new(90),
            AbstractValue::U64(U64Interval::exact(24)),
        )
        .unwrap();
    let pointer = VirValue {
        id: VirValueId::new(10),
        ty: parameters[0].ty,
    };
    let permission = VirValueId::new(11);
    callee = execute(
        &callee,
        I::Allocate {
            pointer_result: pointer,
            permission_result: VirValue {
                id: permission,
                ty: VirType::Permission,
            },
            size_bytes: VirValueId::new(90),
            alignment: 8,
            region: crate::VirRegionId::new(0),
            element: f.node,
        },
    );
    let VirMemoryTypeKind::Struct { fields } = f.memory.kind(f.node.ty).unwrap() else {
        panic!()
    };
    for (index, field) in fields.iter().enumerate() {
        let ty = f.memory.field(*field).unwrap().ty;
        let access = VirMemoryAccess::new(ty, f.memory.types[ty.index()].layout);
        let result = VirValue {
            id: VirValueId::new(20 + index as u32),
            ty: VirType::Pointer { access },
        };
        callee = execute(
            &callee,
            I::FieldAddress {
                result,
                base: pointer.id,
                field: *field,
                owner: f.node,
                field_access: access,
                offset_bytes: index as u64 * 8,
            },
        );
        let value = match index {
            0 => parameters[4].id,
            1 => parameters[1].id,
            _ => parameters[0].id,
        };
        callee = execute(
            &callee,
            I::Initialize {
                pointer: result.id,
                value,
                permission,
                access,
            },
        );
    }
    f.parameters[0] = pointer;
    f.head = PredicateBinding {
        pointer: pointer.id,
        permission,
    };
    let folded = run(&callee, &f, &d, &wrap(&f, &callee)).unwrap();
    assert_eq!(folded.predicates.sealed_inductive.len(), 1);
    let opened = run(&folded, &f, &d, &unwrap(&f, &folded)).unwrap();
    let freed = super::lifecycle::free(&opened, &f, f.head);
    let finished = run(
        &freed,
        &f,
        &d,
        &StepEffect::Finish {
            holder: PredicateHolder(0),
            instance: token(&freed, 0),
            opening: freed.inductive_opening(PredicateHolder(0)).unwrap(),
            tail: TailDisposition::Retain {
                holder: PredicateHolder(1),
            },
        },
    )
    .unwrap();
    let restored = frame
        .resume(
            &finished,
            PredicateHolder(1),
            &parameters,
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(restored.allocations, caller.allocations);
    assert_eq!(restored.values, caller.values);
    assert_eq!(restored.predicates, caller.predicates);
}

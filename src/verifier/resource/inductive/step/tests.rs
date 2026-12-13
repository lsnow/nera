use super::super::tests::{Fixture, fixture};
use super::*;

fn setup() -> (Fixture, InductiveResourceDefinition, ResourceState) {
    setup_fixture(fixture())
}
fn setup_fixture(f: Fixture) -> (Fixture, InductiveResourceDefinition, ResourceState) {
    let d = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    let mut args = f.parameters.clone();
    args[0] = args[1];
    if args.len() > 2 {
        args[2] = args[3];
    }
    let state = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters: args,
            witnesses: vec![],
        },
    )
    .unwrap();
    (f, d, state)
}
fn token(s: &ResourceState, h: u32) -> InductiveInstanceId {
    s.inductive_predicate_instance(PredicateHolder(h))
        .unwrap()
        .id()
}
fn fold(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Fold {
        holder: PredicateHolder(1),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        head: f.head,
        tail: PredicateHolder(0),
        tail_instance: token(s, 0),
    }
}
fn open(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Unfold {
        holder: PredicateHolder(1),
        instance: token(s, 1),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    }
}
fn run(
    s: &ResourceState,
    f: &Fixture,
    d: &InductiveResourceDefinition,
    e: &StepEffect,
) -> Result<ResourceState, InductiveCheckError> {
    let before = s.clone();
    let result = transfer_step(s, &f.memory, d, 0, e);
    assert_eq!(*s, before, "including IDs, hidden children and permissions");
    if let Ok(output) = &result {
        assert_eq!(output.allocations(), s.allocations());
        assert_eq!(output.loans, s.loans);
    }
    result
}
fn error(e: PredicateError) -> Result<ResourceState, InductiveCheckError> {
    Err(InductiveCheckError::Resource(e))
}

#[test]
fn fold_consumes_real_head_and_tail_and_unfold_restores_one_layer() {
    let (f, d, input) = setup();
    let child = token(&input, 0);
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let parent = token(&closed, 1);
    assert_ne!(parent, child);
    assert_eq!(closed.predicate_instance_count(), 1);
    assert!(
        closed
            .inductive_predicate_instance(PredicateHolder(0))
            .is_none()
    );
    assert!(
        closed
            .empty_predicate_instance(PredicateHolder(1))
            .is_none()
    );
    assert_eq!(closed.predicates.sealed_inductive.len(), 1);
    let AbstractValue::Permission(p) = closed.values[&f.head.permission] else {
        panic!()
    };
    assert_eq!(p.availability(), PermissionAvailability::Consumed);
    assert_eq!(closed.inductive_direct_child(PredicateHolder(1)), None);
    let opened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    assert_eq!(
        opened.value(f.head.permission),
        input.value(f.head.permission)
    );
    assert_eq!(opened.predicate_instance_count(), 2);
    assert_eq!(token(&opened, 1), parent);
    assert_eq!(token(&opened, 2), child);
    assert_eq!(
        opened.inductive_direct_child(PredicateHolder(1)),
        Some(child)
    );
    assert!(opened.predicates.sealed_inductive.is_empty());
    assert_eq!(
        run(&opened, &f, &d, &open(&f, &opened)),
        error(PredicateError::AlreadyUnfolded)
    );
    for e in [
        EmptyEffect::Unfold {
            holder: PredicateHolder(1),
            instance: parent,
        },
        EmptyEffect::Finish {
            holder: PredicateHolder(1),
            instance: parent,
        },
        EmptyEffect::Refold {
            holder: PredicateHolder(1),
            instance: parent,
            parameters: f.parameters.clone(),
            witnesses: vec![],
        },
    ] {
        assert_eq!(
            transfer_empty(&opened, &f.memory, &d, 0, &e),
            error(PredicateError::UnsupportedStorage)
        );
    }
    let child_open = transfer_empty(
        &opened,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(2),
            instance: child,
        },
    )
    .unwrap();
    let child_done = transfer_empty(
        &child_open,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Finish {
            holder: PredicateHolder(2),
            instance: child,
        },
    )
    .unwrap();
    assert_eq!(child_done.predicate_instance_count(), 1);
    assert_eq!(child_done.inductive_direct_child(PredicateHolder(1)), None);
    assert_eq!(
        child_done.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
}

#[test]
fn tail_is_a_real_closed_token_with_matching_definition_and_arguments() {
    let (f, d, input) = setup();
    let effect = fold(&f, &input);
    let mut missing = input.clone();
    missing.predicates.inductive.clear();
    assert_eq!(
        run(&missing, &f, &d, &effect),
        error(PredicateError::MissingHolder)
    );
    let child = token(&input, 0);
    let opened = transfer_empty(
        &input,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: child,
        },
    )
    .unwrap();
    assert_eq!(
        run(&opened, &f, &d, &effect),
        error(PredicateError::OpenBoundary)
    );
    let mut wrong = d.clone();
    wrong.declaration = crate::VirPredicateId::new(8);
    assert_eq!(
        run(&input, &f, &wrong, &effect),
        error(PredicateError::WrongDeclaration)
    );
    let mut changed = effect.clone();
    let StepEffect::Fold { parameters, .. } = &mut changed else {
        panic!()
    };
    parameters[3] = parameters[1];
    assert_eq!(
        run(&input, &f, &d, &changed),
        error(PredicateError::InvalidBinding)
    );
    let mut wrong_id = effect.clone();
    let StepEffect::Fold { tail_instance, .. } = &mut wrong_id else {
        panic!()
    };
    *tail_instance = InductiveInstanceId(child.0 + 1);
    assert_eq!(
        run(&input, &f, &d, &wrong_id),
        error(PredicateError::InvalidBinding)
    );
    let mut overflow = input.clone();
    overflow.next_predicate_scope = u64::MAX;
    assert_eq!(
        run(&overflow, &f, &d, &effect),
        error(PredicateError::Budget)
    );
    assert_eq!(
        transfer_step(&input, &f.memory, &d, 1, &effect),
        error(PredicateError::PrivateRepresentation)
    );
}

#[test]
fn sealed_authority_cannot_be_reused_and_unfold_rechecks_current_memory() {
    let (f, d, input) = setup();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let id = AbstractAllocationId::new(0);
    assert!(closed.predicate_references_allocation(id));
    let mut forged = closed.clone();
    *forged.value_mut(f.head.permission).unwrap() = input.values[&f.head.permission];
    assert_eq!(
        check_head(&forged, &f.memory, f.node, f.head),
        Err(PredicateError::AliasedAuthority)
    );
    let finite = PredicateDefinition::new(
        crate::VirPredicateId::new(9),
        0,
        vec![PredicateResourceShape {
            size_bytes: 24,
            initialized: vec![ByteRange::new(0, 24).unwrap()],
        }],
    )
    .unwrap();
    assert_eq!(
        transfer_predicate(
            &forged,
            &finite,
            0,
            &PredicateEffect::Fold {
                holder: PredicateHolder(9),
                bindings: vec![f.head],
            }
        ),
        Err(PredicateError::AliasedAuthority)
    );
    let mut recycled = closed.clone();
    recycled.allocation_mut(id).unwrap().mark_dead();
    let before = recycled.clone();
    assert!(
        recycled
            .introduce_allocation_instance(id, input.allocations[&id].clone())
            .is_err()
    );
    assert_eq!(recycled, before);
    assert!(run(&recycled, &f, &d, &open(&f, &closed)).is_err());
    let mut written = closed.clone();
    written.allocation_mut(id).unwrap().record_address_content(
        ByteRange::new(16, 24).unwrap(),
        f.raw,
        match input.values[&f.head.pointer] {
            AbstractValue::Pointer(p) => p,
            _ => panic!(),
        },
    );
    assert!(run(&written, &f, &d, &open(&f, &closed)).is_err());
    let mut permission_lost = closed.clone();
    permission_lost.values.remove(&f.head.permission);
    assert_eq!(
        run(&permission_lost, &f, &d, &open(&f, &closed)),
        error(PredicateError::MissingAuthority)
    );
}

#[test]
fn opening_checks_shared_capacity_before_restoring_authority() {
    let (f, d, input) = setup();
    let mut state = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let mut args = f.parameters.clone();
    args[0] = args[1];
    args[2] = args[3];
    for i in 0..MAX_PREDICATE_INSTANCES - 1 {
        state = transfer_empty(
            &state,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Fold {
                holder: PredicateHolder(i as u32 + 10),
                parameters: args.clone(),
                witnesses: vec![],
            },
        )
        .unwrap();
    }
    assert_eq!(state.predicate_instance_count(), MAX_PREDICATE_INSTANCES);
    assert_eq!(
        run(&state, &f, &d, &open(&f, &state)),
        error(PredicateError::Budget)
    );
    let mut occupied = open(&f, &state);
    let StepEffect::Unfold { tail, .. } = &mut occupied else {
        panic!()
    };
    *tail = PredicateHolder(10);
    assert_eq!(
        run(&state, &f, &d, &occupied),
        error(PredicateError::HolderOccupied)
    );
    assert!(state.join(&state).is_err());
    assert!(enter_predicate_call(&state, &[]).is_err());
    assert_eq!(
        state.check_predicate_boundary(&[PredicateHolder(1)]),
        Err(PredicateError::OutstandingCleanup)
    );
    let projected = state.project_cfg_edge(&[]);
    assert_eq!(
        projected.predicate_instance_count(),
        state.predicate_instance_count()
    );
    assert_eq!(token(&projected, 1), token(&state, 1));
    assert!(
        projected.predicates.inductive[&PredicateHolder(1)]
            .construction
            .step()
            .unwrap()
            .binding
            .is_none()
    );
    assert_eq!(
        projected.predicates.sealed_inductive,
        state.predicates.sealed_inductive
    );
}

fn nested() -> (
    Fixture,
    InductiveResourceDefinition,
    ResourceState,
    Vec<VirValue>,
    PredicateBinding,
) {
    nested_with(setup(), false)
}
fn nested_with(
    (mut f, d, mut state): (Fixture, InductiveResourceDefinition, ResourceState),
    opaque_tail: bool,
) -> (
    Fixture,
    InductiveResourceDefinition,
    ResourceState,
    Vec<VirValue>,
    PredicateBinding,
) {
    let child_args_before = f.parameters.clone();
    let child_head = f.head;
    let root = VirValue {
        id: VirValueId::new(4),
        ty: f.parameters[0].ty,
    };
    let head = PredicateBinding {
        pointer: root.id,
        permission: VirValueId::new(5),
    };
    let id = AbstractAllocationId::new(1);
    let pointer = AbstractPointer::new(
        AbstractProvenance::Known(id),
        U64Interval::exact(0),
        GuaranteedAlignment::new(8).unwrap(),
    )
    .with_memory_access(Some(f.node));
    let mut allocation = state.allocations[&AbstractAllocationId::new(0)].clone();
    let AbstractValue::Pointer(old_root) = state.values[&child_head.pointer] else {
        panic!()
    };
    allocation.record_address_content(ByteRange::new(16, 24).unwrap(), f.raw, old_root);
    state.define_allocation(id, allocation).unwrap();
    state
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .record_address_content(ByteRange::new(8, 16).unwrap(), f.raw, pointer);
    state
        .define_value(root.id, AbstractValue::Pointer(pointer))
        .unwrap();
    state
        .define_value(
            head.permission,
            AbstractValue::Permission(AbstractPermission::new(
                AbstractProvenance::Known(id),
                AbstractByteRange::Exact(ByteRange::new(0, 24).unwrap()),
                AccessPermission::Write,
                FreeCapability::Yes,
            )),
        )
        .unwrap();
    f.parameters[2] = root;
    let child_args = f.parameters.clone();
    if opaque_tail {
        let id = token(&state, 0);
        state = transfer_empty(
            &state,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: id,
            },
        )
        .unwrap();
        state = transfer_empty(
            &state,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Finish {
                holder: PredicateHolder(0),
                instance: id,
            },
        )
        .unwrap();
        state = super::super::boundary::assume_parameter(
            &state,
            &f.memory,
            &d,
            PredicateHolder(1),
            &f.parameters,
            f.head,
            &mut LogicBudget::default(),
        )
        .unwrap()
        .0;
    } else {
        let mut effect = fold(&f, &state);
        if let StepEffect::Fold { witnesses, .. } = &mut effect {
            witnesses.truncate(d.body.step.witnesses.len());
        }
        state = run(&state, &f, &d, &effect).unwrap();
    }
    f.parameters = child_args_before;
    f.parameters[0] = root;
    f.head = head;
    let effect = StepEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![None; d.body.step.witnesses.len()],
        head,
        tail: PredicateHolder(1),
        tail_instance: token(&state, 1),
    };
    state = run(&state, &f, &d, &effect).unwrap();
    (f, d, state, child_args, child_head)
}

#[test]
fn nested_steps_preserve_tail_identity_and_open_only_the_direct_child() {
    let (f, d, closed, child_args, child_head) = nested();
    assert_eq!(closed.predicate_instance_count(), 1);
    assert_eq!(closed.predicates.sealed_inductive.len(), 2);
    assert!(closed.predicate_references_allocation(AbstractAllocationId::new(0)));
    let effect = StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(&closed, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    let opened = run(&closed, &f, &d, &effect).unwrap();
    assert_eq!(opened.predicate_instance_count(), 2);
    assert_eq!(opened.predicates.sealed_inductive.len(), 1);
    assert!(
        opened
            .inductive_predicate_instance(PredicateHolder(2))
            .unwrap()
            .is_folded()
    );
    let AbstractValue::Permission(p) = opened.values[&child_head.permission] else {
        panic!()
    };
    assert_eq!(p.availability(), PermissionAvailability::Consumed);
    let effect = StepEffect::Unfold {
        holder: PredicateHolder(2),
        instance: token(&opened, 2),
        parameters: child_args,
        witnesses: vec![None, None],
        tail: PredicateHolder(3),
    };
    let inner = run(&opened, &f, &d, &effect).unwrap();
    assert_eq!(inner.predicate_instance_count(), 3);
    assert!(inner.predicates.sealed_inductive.is_empty());
    let AbstractValue::Permission(p) = inner.values[&child_head.permission] else {
        panic!()
    };
    assert_eq!(p.availability(), PermissionAvailability::Available);
    assert_eq!(
        inner.inductive_direct_child(PredicateHolder(0)),
        Some(token(&inner, 2))
    );
    assert_eq!(
        inner.inductive_direct_child(PredicateHolder(2)),
        Some(token(&inner, 3))
    );
}

#[test]
fn ordinary_access_and_free_cannot_use_sealed_head_authority() {
    use crate::verifier::{
        ObligationStatus, ResourceObligationKind, transfer_instruction_with_memory,
    };
    use crate::{ByteSpan, SpannedVirInstruction, VirInstruction};
    let (f, d, input) = setup();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    for instruction in [
        VirInstruction::Load {
            result: VirValue {
                id: VirValueId::new(10),
                ty: VirType::U64,
            },
            pointer: f.head.pointer,
            permission: f.head.permission,
            access: VirMemoryAccess::core_u64(),
        },
        VirInstruction::Write {
            pointer: f.head.pointer,
            permission: f.head.permission,
            value: f.parameters[4].id,
            access: VirMemoryAccess::core_u64(),
        },
        VirInstruction::Free {
            pointer: f.head.pointer,
            permission: f.head.permission,
        },
    ] {
        let result = transfer_instruction_with_memory(
            &closed,
            &SpannedVirInstruction {
                instruction,
                source_span: ByteSpan::new(0, 1).unwrap(),
            },
            &f.memory,
        )
        .unwrap();
        assert!(result.obligations().iter().any(|o| matches!(o.kind(),ResourceObligationKind::PermissionAvailable { permission } if permission == f.head.permission) && o.status() == ObligationStatus::Refuted));
        assert!(!result.state().path_condition().is_reachable());
        assert!(
            closed
                .inductive_predicate_instance(PredicateHolder(1))
                .unwrap()
                .is_folded()
        );
    }
}

#[test]
fn nested_snapshot_invalidation_reaches_ancestors_without_losing_obligations() {
    let (f, d, mut state, _, _) = nested();
    // Model a lost/reintroduced slot: even an address appearing only in a
    // nested base snapshot cannot be rebound through an otherwise valid parent.
    let id = AbstractAllocationId::new(99);
    let base = state
        .predicates
        .sealed_inductive
        .values_mut()
        .find(|i| i.branch() == Some(BranchId::Base))
        .unwrap();
    base.arguments[2] = super::super::instance::Argument::Address(
        f.node,
        crate::predicate_logic::address::AddressValue::Location {
            allocation: id,
            offset: 0,
        },
    );
    state
        .define_allocation(
            id,
            AbstractAllocation::new(crate::VirRegionId::new(0), 24, 8).unwrap(),
        )
        .unwrap();
    assert!(state.predicates.inductive.values().all(|i| i.stale));
    assert!(state.predicates.sealed_inductive.values().all(|i| i.stale));
    let e = StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(&state, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    assert_eq!(
        run(&state, &f, &d, &e),
        error(PredicateError::InvalidBinding)
    );
    assert_eq!(state.predicate_instance_count(), 1);
    assert_eq!(state.predicates.sealed_inductive.len(), 2);
}

#[test]
fn explicit_holder_budget_is_not_a_chain_length_limit() {
    let mut f = fixture();
    f.definition.base.relations.clear();
    f.definition.step.relations.clear();
    f.definition.step.children[0][2] = InductiveTerm::Parameter(2);
    f.definition.step.children[0][3] = InductiveTerm::Parameter(3);
    let d = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(8),
        module: 0,
        body: f.definition.clone(),
    };
    f.parameters[0] = f.parameters[1];
    f.parameters[3] = f.parameters[1];
    let mut state = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters: f.parameters.clone(),
            witnesses: vec![],
        },
    )
    .unwrap();
    let template = f.state.allocations[&AbstractAllocationId::new(0)].clone();
    let mut previous = AbstractPointer::null();
    let mut holder = 0;
    for i in 1..=MAX_PREDICATE_INSTANCES + 1 {
        let id = AbstractAllocationId::new(i as u32);
        let pointer = AbstractPointer::new(
            AbstractProvenance::Known(id),
            U64Interval::exact(0),
            GuaranteedAlignment::new(8).unwrap(),
        )
        .with_memory_access(Some(f.node));
        let mut allocation = template.clone();
        allocation.record_address_content(ByteRange::new(16, 24).unwrap(), f.raw, previous);
        state.define_allocation(id, allocation).unwrap();
        let root = VirValue {
            id: VirValueId::new(i as u32 * 2 + 10),
            ty: f.parameters[0].ty,
        };
        let head = PredicateBinding {
            pointer: root.id,
            permission: VirValueId::new(i as u32 * 2 + 11),
        };
        state
            .define_value(root.id, AbstractValue::Pointer(pointer))
            .unwrap();
        state
            .define_value(
                head.permission,
                AbstractValue::Permission(AbstractPermission::new(
                    AbstractProvenance::Known(id),
                    AbstractByteRange::Exact(ByteRange::new(0, 24).unwrap()),
                    AccessPermission::Write,
                    FreeCapability::Yes,
                )),
            )
            .unwrap();
        f.parameters[0] = root;
        let e = StepEffect::Fold {
            holder: PredicateHolder(1 - holder),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            head,
            tail: PredicateHolder(holder),
            tail_instance: token(&state, holder),
        };
        state = run(&state, &f, &d, &e).unwrap();
        assert_eq!(state.predicate_instance_count(), 1);
        previous = pointer;
        holder = 1 - holder;
    }
    assert_eq!(
        state.predicates.sealed_inductive.len(),
        MAX_PREDICATE_INSTANCES + 1
    );
    let e = StepEffect::Unfold {
        holder: PredicateHolder(holder),
        instance: token(&state, holder),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    let opened = run(&state, &f, &d, &e).unwrap();
    assert_eq!(opened.predicate_instance_count(), 2);
    assert_eq!(
        opened.predicates.sealed_inductive.len(),
        MAX_PREDICATE_INSTANCES
    );

    // Iteratively dispose of a chain longer than the explicit-holder budget,
    // retaining the next tail rather than keeping every ancestor open.
    for i in (1..=MAX_PREDICATE_INSTANCES + 1).rev() {
        f.parameters[0].id = VirValueId::new(i as u32 * 2 + 10);
        let effect = StepEffect::Unfold {
            holder: PredicateHolder(holder),
            instance: token(&state, holder),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(1 - holder),
        };
        state = run(&state, &f, &d, &effect).unwrap();
        assert_eq!(state.predicate_instance_count(), 2);
        state = lifecycle::free(
            &state,
            &f,
            PredicateBinding {
                pointer: f.parameters[0].id,
                permission: VirValueId::new(i as u32 * 2 + 11),
            },
        );
        let finish = StepEffect::Finish {
            holder: PredicateHolder(holder),
            instance: token(&state, holder),
            opening: state.inductive_opening(PredicateHolder(holder)).unwrap(),
            tail: TailDisposition::Retain {
                holder: PredicateHolder(1 - holder),
            },
        };
        state = run(&state, &f, &d, &finish).unwrap();
        assert_eq!(state.predicate_instance_count(), 1);
        holder = 1 - holder;
    }
    let instance = token(&state, holder);
    for effect in [
        EmptyEffect::Unfold {
            holder: PredicateHolder(holder),
            instance,
        },
        EmptyEffect::Finish {
            holder: PredicateHolder(holder),
            instance,
        },
    ] {
        state = transfer_empty(&state, &f.memory, &d, 0, &effect).unwrap();
    }
    assert_eq!(state.predicate_instance_count(), 0);
    assert!(state.predicates.sealed_inductive.is_empty());
}

#[test]
fn retiring_opened_head_does_not_retire_parent_or_tail_responsibility() {
    use crate::{ByteSpan, SpannedVirInstruction, VirInstruction};
    let (f, d, input) = setup();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let opened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    let result = crate::verifier::transfer_instruction_with_memory(
        &opened,
        &SpannedVirInstruction {
            instruction: VirInstruction::Free {
                pointer: f.head.pointer,
                permission: f.head.permission,
            },
            source_span: ByteSpan::new(0, 1).unwrap(),
        },
        &f.memory,
    )
    .unwrap();
    assert!(
        result.obligations().iter().all(|o| o.status().is_proven()),
        "{:?}",
        result.obligations()
    );
    assert!(result.state().path_condition().is_reachable());
    assert_eq!(
        result
            .state()
            .allocation(AbstractAllocationId::new(0))
            .unwrap()
            .liveness(),
        LivenessState::Dead
    );
    assert_eq!(result.state().predicates, opened.predicates);
    assert_eq!(
        result.state().check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
}

mod carrier;
mod closed;
mod lifecycle;
mod opaque;
mod package;

#[test]
fn symbolic_tail_arguments_match_history_across_aliases_but_not_equal_ranges() {
    let mut f = fixture();
    let value = f.parameters[4];
    *f.state.value_mut(value.id).unwrap() = AbstractValue::U64(U64Interval::new(42, 100).unwrap());
    f.state
        .seed_parameter_origins(crate::VirFunctionId::new(0), &[value.id]);
    let d = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    let mut parameters = f.parameters.clone();
    parameters[0] = parameters[1];
    parameters[2] = parameters[3];
    let input = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters,
            witnesses: vec![],
        },
    )
    .unwrap();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let opened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    let refold = StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(&opened, 1),
        opening: opened.inductive_opening(PredicateHolder(1)).unwrap(),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    run(&opened, &f, &d, &refold).unwrap();
    let mut aliases = input.clone();
    let alias = VirValue {
        id: VirValueId::new(20),
        ty: VirType::U64,
    };
    aliases
        .define_value(alias.id, *aliases.value(value.id).unwrap())
        .unwrap();
    aliases.set_word_origin(alias.id, aliases.word_origin(value.id).unwrap());
    f.parameters[4] = alias;
    run(&aliases, &f, &d, &fold(&f, &aliases)).unwrap();
    *aliases.value_mut(alias.id).unwrap() = AbstractValue::U64(U64Interval::new(42, 100).unwrap());
    // A different immutable input with identical bounds still cannot substitute.
    aliases.seed_parameter_origins(crate::VirFunctionId::new(0), &[alias.id]);
    assert_eq!(
        run(&aliases, &f, &d, &fold(&f, &aliases)),
        error(PredicateError::InvalidBinding)
    );
}

#[test]
fn symbolic_predecessor_matches_current_raw_field_without_becoming_head_authority() {
    let mut f = fixture();
    let before = VirValue {
        id: VirValueId::new(30),
        ty: f.parameters[0].ty,
    };
    f.state
        .define_value(
            before.id,
            AbstractValue::Pointer(AbstractPointer::new(
                AbstractProvenance::Unknown,
                U64Interval::unknown(),
                GuaranteedAlignment::one(),
            )),
        )
        .unwrap();
    f.state
        .seed_address_origins(crate::VirFunctionId::new(0), &[before.id]);
    f.parameters[2] = before;
    let AbstractValue::Pointer(pointer) = *f.state.value(before.id).unwrap() else {
        panic!()
    };
    f.state
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .record_address_content(ByteRange::new(8, 16).unwrap(), f.raw, pointer);
    let d = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    let mut parameters = f.parameters.clone();
    parameters[0] = parameters[1];
    parameters[2] = parameters[3];
    let input = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters,
            witnesses: vec![],
        },
    )
    .unwrap();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let opened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    let refold = StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(&opened, 1),
        opening: opened.inductive_opening(PredicateHolder(1)).unwrap(),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    run(&opened, &f, &d, &refold).unwrap();
    let mut changed = opened.clone();
    changed
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .record_address_content(
            ByteRange::new(8, 16).unwrap(),
            f.raw,
            AbstractPointer::null(),
        );
    assert_eq!(
        run(&changed, &f, &d, &refold),
        Err(InductiveCheckError::Branch(BranchError::Relation(0)))
    );
    let mut missing_head = input.clone();
    *missing_head.value_mut(f.head.pointer).unwrap() = AbstractValue::Pointer(pointer);
    assert_eq!(
        run(&missing_head, &f, &d, &fold(&f, &missing_head)),
        error(PredicateError::MissingAuthority)
    );
}

mod decomposition;
mod transform;

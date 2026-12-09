use super::*;

fn opened() -> (Fixture, InductiveResourceDefinition, ResourceState) {
    let (f, d, input) = setup();
    let closed = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    let state = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    (f, d, state)
}
fn refold(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(s, 1),
        opening: s.inductive_opening(PredicateHolder(1)).unwrap(),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    }
}
fn finish(s: &ResourceState, holder: u32, tail: TailDisposition) -> StepEffect {
    StepEffect::Finish {
        holder: PredicateHolder(holder),
        instance: token(s, holder),
        opening: s.inductive_opening(PredicateHolder(holder)).unwrap(),
        tail,
    }
}
pub(super) fn free(s: &ResourceState, f: &Fixture, head: PredicateBinding) -> ResourceState {
    let result = crate::verifier::transfer_instruction_with_memory(
        s,
        &crate::SpannedVirInstruction {
            instruction: crate::VirInstruction::Free {
                pointer: head.pointer,
                permission: head.permission,
            },
            source_span: crate::ByteSpan::new(0, 1).unwrap(),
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
    result.state().clone()
}
fn finish_empty(
    s: &ResourceState,
    f: &Fixture,
    d: &InductiveResourceDefinition,
    holder: u32,
) -> ResourceState {
    let instance = token(s, holder);
    let state = transfer_empty(
        s,
        &f.memory,
        d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(holder),
            instance,
        },
    )
    .unwrap();
    transfer_empty(
        &state,
        &f.memory,
        d,
        0,
        &EmptyEffect::Finish {
            holder: PredicateHolder(holder),
            instance,
        },
    )
    .unwrap()
}

#[test]
fn refold_preserves_tokens_but_expires_the_opening_and_old_actions() {
    let (f, d, input) = opened();
    let parent = token(&input, 1);
    let child = token(&input, 2);
    let old_opening = input.inductive_opening(PredicateHolder(1)).unwrap();
    let effect = refold(&f, &input);
    let old_finish = finish(
        &input,
        1,
        TailDisposition::Retain {
            holder: PredicateHolder(2),
        },
    );
    let closed = run(&input, &f, &d, &effect).unwrap();
    assert_eq!(token(&closed, 1), parent);
    assert_eq!(closed.predicate_instance_count(), 1);
    assert_eq!(closed.inductive_opening(PredicateHolder(1)), None);
    assert_eq!(closed.inductive_direct_child(PredicateHolder(1)), None);
    assert_eq!(closed.predicates.sealed_inductive[&child].id(), child);
    assert_eq!(
        run(&closed, &f, &d, &effect),
        error(PredicateError::AlreadyFolded)
    );
    let reopened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    assert_eq!(token(&reopened, 2), child);
    assert_ne!(
        reopened.inductive_opening(PredicateHolder(1)),
        Some(old_opening)
    );
    assert_eq!(
        run(&reopened, &f, &d, &effect),
        error(PredicateError::InvalidBinding)
    );
    let freed = free(&reopened, &f, f.head);
    assert_eq!(
        run(&freed, &f, &d, &old_finish),
        error(PredicateError::InvalidBinding)
    );
    let mut exhausted = closed.clone();
    exhausted.next_predicate_scope = u64::MAX;
    assert_eq!(
        run(&exhausted, &f, &d, &open(&f, &closed)),
        error(PredicateError::Budget)
    );
}

#[test]
fn refold_rechecks_current_constraints_authority_and_exact_tail() {
    let (f, d, input) = opened();
    let effect = refold(&f, &input);
    let id = AbstractAllocationId::new(0);
    let mut written = input.clone();
    written.allocation_mut(id).unwrap().record_scalar_content(
        ByteRange::new(0, 8).unwrap(),
        VirMemoryAccess::core_u64(),
        AbstractValue::U64(U64Interval::exact(43)),
    );
    assert!(run(&written, &f, &d, &effect).is_err());
    written.allocation_mut(id).unwrap().record_scalar_content(
        ByteRange::new(0, 8).unwrap(),
        VirMemoryAccess::core_u64(),
        AbstractValue::U64(U64Interval::exact(41)),
    );
    assert!(
        run(&written, &f, &d, &effect).is_ok(),
        "existential values may change when the current branch still holds"
    );
    let mut link = input.clone();
    let AbstractValue::Pointer(root) = input.values[&f.head.pointer] else {
        panic!()
    };
    link.allocation_mut(id).unwrap().record_address_content(
        ByteRange::new(16, 24).unwrap(),
        f.raw,
        root,
    );
    assert!(run(&link, &f, &d, &effect).is_err());
    let mut missing = input.clone();
    missing.values.remove(&f.head.permission);
    assert_eq!(
        run(&missing, &f, &d, &effect),
        error(PredicateError::MissingAuthority)
    );
    let mut changed = effect.clone();
    let StepEffect::Refold { parameters, .. } = &mut changed else {
        panic!()
    };
    parameters[3] = parameters[1];
    assert_eq!(
        run(&input, &f, &d, &changed),
        error(PredicateError::InvalidBinding)
    );
    let mut args = f.parameters.clone();
    args[0] = args[1];
    args[2] = args[3];
    let duplicate = transfer_empty(
        &input,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(9),
            parameters: args,
            witnesses: vec![],
        },
    )
    .unwrap();
    let mut replaced = effect.clone();
    let StepEffect::Refold { tail, .. } = &mut replaced else {
        panic!()
    };
    *tail = PredicateHolder(9);
    assert_eq!(
        run(&duplicate, &f, &d, &replaced),
        error(PredicateError::InvalidBinding)
    );
    let child_open = transfer_empty(
        &input,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(2),
            instance: token(&input, 2),
        },
    )
    .unwrap();
    assert_eq!(
        run(&child_open, &f, &d, &effect),
        error(PredicateError::OpenBoundary)
    );
    let mut wrong = d.clone();
    wrong.declaration = crate::VirPredicateId::new(90);
    assert_eq!(
        run(&input, &f, &wrong, &effect),
        error(PredicateError::WrongDeclaration)
    );
    assert_eq!(
        transfer_step(&input, &f.memory, &d, 1, &effect),
        error(PredicateError::PrivateRepresentation)
    );
}

#[test]
fn finish_requires_actual_head_retirement_and_a_checked_child_finish() {
    let (f, d, input) = opened();
    let effect = finish(&input, 1, TailDisposition::Finished);
    let child_done = finish_empty(&input, &f, &d, 2);
    assert_eq!(
        run(&child_done, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let freed = free(&input, &f, f.head);
    assert_eq!(
        run(&freed, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let mut vanished = freed.clone();
    vanished.predicates.inductive.remove(&PredicateHolder(2));
    assert_eq!(
        run(&vanished, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup),
        "absence is not a disposition receipt"
    );
    let ready = finish_empty(&freed, &f, &d, 2);
    let mut unknown = ready.clone();
    unknown.allocations.remove(&AbstractAllocationId::new(0));
    assert_eq!(
        run(&unknown, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let before = unknown.clone();
    assert_eq!(
        unknown.define_allocation(
            AbstractAllocationId::new(0),
            f.state.allocations[&AbstractAllocationId::new(0)].clone()
        ),
        Err(
            ResourceStateDefinitionError::AllocationInstanceStillReferenced(
                AbstractAllocationId::new(0)
            )
        )
    );
    assert_eq!(unknown, before);
    let done = run(&ready, &f, &d, &effect).unwrap();
    assert_eq!(done.predicate_instance_count(), 0);
    assert!(done.predicates.sealed_inductive.is_empty());
    assert!(done.check_predicate_boundary(&[]).is_ok());
    assert_eq!(
        run(&done, &f, &d, &effect),
        error(PredicateError::MissingHolder)
    );
    let mut recycled = done;
    recycled
        .introduce_allocation_instance(
            AbstractAllocationId::new(0),
            f.state.allocations[&AbstractAllocationId::new(0)].clone(),
        )
        .unwrap();
    assert_eq!(
        run(&recycled, &f, &d, &effect),
        error(PredicateError::MissingHolder)
    );
}

#[test]
fn finish_can_keep_the_real_tail_independent_without_dropping_its_resources() {
    let (f, d, input) = opened();
    let effect = finish(
        &input,
        1,
        TailDisposition::Retain {
            holder: PredicateHolder(2),
        },
    );
    assert_eq!(
        run(&input, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let freed = free(&input, &f, f.head);
    let child = token(&freed, 2);
    let moved = transfer_empty(
        &freed,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Move {
            source: PredicateHolder(2),
            destination: PredicateHolder(9),
            instance: child,
        },
    )
    .unwrap();
    assert_eq!(
        run(&moved, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let effect = finish(
        &moved,
        1,
        TailDisposition::Retain {
            holder: PredicateHolder(9),
        },
    );
    let remaining = run(&moved, &f, &d, &effect).unwrap();
    assert_eq!(remaining.predicate_instance_count(), 1);
    assert_eq!(token(&remaining, 9), child);
    assert_eq!(
        remaining.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
    let done = finish_empty(&remaining, &f, &d, 9);
    assert!(done.check_predicate_boundary(&[]).is_ok());
}

#[test]
fn nested_cleanup_receipts_follow_finished_instances_and_preserve_survivors() {
    let (f, d, closed, child_args, child_head) = nested();
    let outer_open = StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(&closed, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    let outer = run(&closed, &f, &d, &outer_open).unwrap();
    let inner_open = StepEffect::Unfold {
        holder: PredicateHolder(2),
        instance: token(&outer, 2),
        parameters: child_args,
        witnesses: vec![None, None],
        tail: PredicateHolder(3),
    };
    let all = run(&outer, &f, &d, &inner_open).unwrap();
    let heads_dead = free(&free(&all, &f, f.head), &f, child_head);
    let outer_finish = finish(&heads_dead, 0, TailDisposition::Finished);
    assert_eq!(
        run(&heads_dead, &f, &d, &outer_finish),
        error(PredicateError::OutstandingCleanup)
    );
    // Retaining the inner child's empty tail discharges the inner instance,
    // but that survivor still has its own explicit boundary responsibility.
    let inner_finish = finish(
        &heads_dead,
        2,
        TailDisposition::Retain {
            holder: PredicateHolder(3),
        },
    );
    let inner_done = run(&heads_dead, &f, &d, &inner_finish).unwrap();
    let outer_done = run(&inner_done, &f, &d, &outer_finish).unwrap();
    assert_eq!(outer_done.predicate_instance_count(), 1);
    assert_eq!(
        outer_done.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
    let done = finish_empty(&outer_done, &f, &d, 3);
    assert_eq!(done.predicate_instance_count(), 0);
    assert!(done.predicates.sealed_inductive.is_empty());
}

#[test]
fn cleanup_rejects_remaining_loans_aliases_and_unknown_storage() {
    let (f, d, input) = opened();
    let ready = finish_empty(&free(&input, &f, f.head), &f, &d, 2);
    let effect = finish(&ready, 1, TailDisposition::Finished);
    let mut unknown_loans = ready.clone();
    unknown_loans
        .loan_precision_losses
        .insert(LoanPrecisionLoss::ActiveLoanBudget);
    assert_eq!(
        run(&unknown_loans, &f, &d, &effect),
        error(PredicateError::Borrowed)
    );
    for activity in [
        LoanActivity::Active,
        LoanActivity::Suspended,
        LoanActivity::Ended,
    ] {
        let mut borrowed = ready.clone();
        borrowed.loans.insert(
            crate::VirLoanId::new(99),
            AbstractLoan::new(
                AbstractProvenance::Known(AbstractAllocationId::new(0)),
                ByteRange::new(0, 24).unwrap(),
                crate::VirLoanKind::Shared,
                crate::VirBorrowRegionId::new(0),
                None,
                activity,
            )
            .with_authority(VirValueId::new(99)),
        );
        assert_eq!(
            run(&borrowed, &f, &d, &effect),
            error(PredicateError::Borrowed)
        );
    }
    let mut alias = ready.clone();
    alias
        .define_value(VirValueId::new(90), input.values[&f.head.permission])
        .unwrap();
    assert_eq!(
        run(&alias, &f, &d, &effect),
        error(PredicateError::AliasedAuthority)
    );
    let mut stored = ready.clone();
    stored
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .set_resource_payload(ResourcePayloadKey::new(0, f.node), MovePathState::Unknown)
        .unwrap();
    assert_eq!(
        run(&stored, &f, &d, &effect),
        error(PredicateError::UnsupportedStorage)
    );
    let mut lost_permission = ready.clone();
    lost_permission.values.remove(&f.head.permission);
    assert_eq!(
        run(&lost_permission, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    // Logical snapshots may be stale after destructive updates; cleanup must
    // remain possible without re-establishing the now-destroyed representation.
    let mut stale = ready.clone();
    stale
        .predicates
        .inductive
        .get_mut(&PredicateHolder(1))
        .unwrap()
        .stale = true;
    assert!(run(&stale, &f, &d, &effect).is_ok());
}

#[test]
fn nested_refold_closes_children_first_and_keeps_the_original_construction() {
    let (f, d, closed, child_args, _) = nested();
    let outer_open = StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(&closed, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    let outer = run(&closed, &f, &d, &outer_open).unwrap();
    let inner_open = StepEffect::Unfold {
        holder: PredicateHolder(2),
        instance: token(&outer, 2),
        parameters: child_args.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(3),
    };
    let all = run(&outer, &f, &d, &inner_open).unwrap();
    let outer_refold = StepEffect::Refold {
        holder: PredicateHolder(0),
        instance: token(&all, 0),
        opening: all.inductive_opening(PredicateHolder(0)).unwrap(),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    assert_eq!(
        run(&all, &f, &d, &outer_refold),
        error(PredicateError::OpenBoundary)
    );
    let inner_refold = StepEffect::Refold {
        holder: PredicateHolder(2),
        instance: token(&all, 2),
        opening: all.inductive_opening(PredicateHolder(2)).unwrap(),
        parameters: child_args,
        witnesses: vec![None, None],
        tail: PredicateHolder(3),
    };
    let inner = run(&all, &f, &d, &inner_refold).unwrap();
    let restored = run(&inner, &f, &d, &outer_refold).unwrap();
    assert_eq!(restored.predicates, closed.predicates);
    assert_eq!(restored.values(), closed.values());
    assert_eq!(restored.predicate_instance_count(), 1);
    assert!(restored.next_predicate_scope > closed.next_predicate_scope);
}

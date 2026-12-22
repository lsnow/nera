use super::*;

fn input() -> (
    ResourceState,
    VirMemorySchema,
    crate::VirLoanEffect,
    VirMemoryAccess,
) {
    checked_site(include_str!(
        "../../../../../spec/cases/verify/inductive-tail-read.nera"
    ))
}

fn checked_site(
    source: &str,
) -> (
    ResourceState,
    VirMemorySchema,
    crate::VirLoanEffect,
    VirMemoryAccess,
) {
    let output = crate::analyze(&crate::SourceFile::from_text("checked-child.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let function = &output.vir().unwrap().as_unit().runtime.functions[1];
    let (block, effect) = function
        .blocks
        .iter()
        .find_map(|b| match b.instructions.first()?.instruction {
            crate::VirInstruction::LoanBeginChecked { effect, .. } => Some((b.id, effect)),
            _ => None,
        })
        .unwrap();
    let cfg = crate::analyze_function_cfg(&program, function.id).unwrap();
    assert!(cfg.all_obligations_proven());
    let state = cfg.block(block).unwrap().entry_state().unwrap().clone();
    let memory = output.vir().unwrap().as_unit().memory.clone();
    let crate::VirMemoryTypeKind::Pointer { pointee, .. } =
        memory.kind(effect.reference.ty).unwrap()
    else {
        panic!()
    };
    let access = VirMemoryAccess::new(*pointee, memory.types[pointee.index()].layout);
    (state, memory, effect, access)
}

#[test]
fn cursor_view_requires_a_live_anchor_and_atomic_exact_restoration() {
    let (input, memory, effect, access) = checked_site(include_str!(
        "../../../../../spec/cases/verify/intrusive-walk.nera"
    ));
    let prepare = |s: &ResourceState, e, budget: &mut LogicBudget| {
        s.prepare_checked_child_borrow(&memory, e, access, budget)
    };
    let original = input.clone();
    let mut exhausted = LogicBudget::default();
    exhausted
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(prepare(&input, effect, &mut exhausted).is_err());
    let mut bad = effect;
    bad.source_permission = effect.source_pointer;
    assert!(prepare(&input, bad, &mut LogicBudget::default()).is_err());
    let mut stale = input.clone();
    stale
        .predicates
        .inductive
        .values_mut()
        .next()
        .unwrap()
        .stale = true;
    assert!(prepare(&stale, effect, &mut LogicBudget::default()).is_err());
    let (mut reserved, pointer) = prepare(&input, effect, &mut LogicBudget::default()).unwrap();
    assert_eq!(input, original);
    assert_eq!(reserved.predicates, input.predicates);
    assert_eq!(reserved.values, input.values);
    assert!(prepare(&reserved, effect, &mut LogicBudget::default()).is_err());
    let AbstractProvenance::Known(id) = pointer.provenance() else {
        panic!()
    };
    let reject = |mut bad: ResourceState| {
        let before = bad.clone();
        assert!(bad.finish_checked_child_borrow(effect.loan).is_err());
        assert_eq!(bad, before);
    };
    reject(reserved.clone());
    let range = ByteRange::new(0, reserved.allocation(id).unwrap().size_bytes()).unwrap();
    reserved.loans.insert(
        effect.loan,
        AbstractLoan::new(
            pointer.provenance(),
            range,
            effect.kind,
            effect.region,
            None,
            LoanActivity::Ended,
        ),
    );
    let mut active = reserved.clone();
    active
        .loan_mut(effect.loan)
        .unwrap()
        .set_activity(LoanActivity::Active);
    reject(active);
    let mut changed = reserved.clone();
    changed.allocation_mut(id).unwrap().clear_address_contents();
    reject(changed);
    let mut changed = reserved.clone();
    changed
        .allocation_mut(id)
        .unwrap()
        .set_liveness(LivenessState::Dead);
    reject(changed);
    let mut stale = reserved.clone();
    stale
        .predicates
        .inductive
        .values_mut()
        .next()
        .unwrap()
        .stale = true;
    reject(stale);
    reserved.finish_checked_child_borrow(effect.loan).unwrap();
    assert_eq!(reserved.allocations, input.allocations);
    assert_eq!(reserved.predicates, input.predicates);
    reject(reserved);
}

#[test]
fn child_reservation_creates_no_owner_and_restores_only_after_loan_end() {
    for kind in [crate::VirLoanKind::Shared, crate::VirLoanKind::Mutable] {
        let (state, memory, mut effect, access) = input();
        effect.kind = kind;
        let (mut reserved, pointer) = state
            .prepare_checked_child_borrow(&memory, effect, access, &mut LogicBudget::default())
            .unwrap();
        let AbstractProvenance::Known(id) = pointer.provenance() else {
            panic!()
        };
        assert_eq!(reserved.allocations.len(), state.allocations.len() + 1);
        assert_eq!(
            reserved.allocation(id).unwrap().ownership(),
            OwnershipState::Unowned
        );
        assert_eq!(
            reserved.values, state.values,
            "the adapter grants no permission by itself"
        );
        assert!(
            reserved
                .prepare_checked_child_borrow(&memory, effect, access, &mut LogicBudget::default())
                .is_err()
        );
        let snapshot = reserved.clone();
        assert!(reserved.finish_checked_child_borrow(effect.loan).is_err());
        assert_eq!(reserved, snapshot);
        reserved.loans.insert(
            effect.loan,
            AbstractLoan::new(
                pointer.provenance(),
                ByteRange::new(0, 16).unwrap(),
                effect.kind,
                effect.region,
                None,
                LoanActivity::Ended,
            ),
        );
        let mut active = reserved.clone();
        active
            .loan_mut(effect.loan)
            .unwrap()
            .set_activity(LoanActivity::Active);
        let before = active.clone();
        assert!(active.finish_checked_child_borrow(effect.loan).is_err());
        assert_eq!(active, before);
        let mut stale = reserved.clone();
        stale
            .predicates
            .inductive
            .values_mut()
            .find(|p| matches!(p.construction, Construction::OpaqueOpen(_)))
            .unwrap()
            .stale = true;
        let before = stale.clone();
        assert!(stale.finish_checked_child_borrow(effect.loan).is_err());
        assert_eq!(stale, before);
        let mut changed = reserved.clone();
        changed
            .allocation_mut(id)
            .unwrap()
            .set_liveness(LivenessState::Dead);
        let before = changed.clone();
        assert!(changed.finish_checked_child_borrow(effect.loan).is_err());
        assert_eq!(changed, before);
        reserved.finish_checked_child_borrow(effect.loan).unwrap();
        assert_eq!(reserved.allocations, state.allocations);
        assert_eq!(reserved.predicates, state.predicates);
        assert_eq!(reserved.values, state.values);
    }
}

#[test]
fn authorization_failures_and_budget_exhaustion_leave_the_original_ledger_unchanged() {
    let (state, memory, effect, access) = input();
    for fault in 0..6 {
        let mut bad = state.clone();
        let mut request = effect;
        let parent = *bad
            .predicates
            .inductive
            .iter()
            .find(|(_, p)| matches!(p.construction, Construction::OpaqueOpen(_)))
            .unwrap()
            .0;
        match fault {
            0 => bad.forget_path_condition(),
            1 => bad.predicates.inductive.get_mut(&parent).unwrap().stale = true,
            2 => {
                bad.predicates
                    .inductive
                    .get_mut(&parent)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .id = InductiveOpeningId(u64::MAX)
            }
            3 => {
                bad.values.remove(&effect.source_permission);
            }
            4 => request.parent = Some(effect.loan),
            _ => request.range.end_bytes = 1,
        }
        let before = bad.clone();
        assert!(
            bad.prepare_checked_child_borrow(&memory, request, access, &mut LogicBudget::default())
                .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, before);
    }
    let mut exhausted = LogicBudget::default();
    exhausted
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    let before = state.clone();
    assert_eq!(
        state.prepare_checked_child_borrow(&memory, effect, access, &mut exhausted),
        Err(InductiveCheckError::Branch(BranchError::Logic(
            LogicError::Budget
        )))
    );
    assert_eq!(state, before);
}

#[test]
fn writable_child_snapshot_requires_complete_capacity_and_a_fresh_epoch() {
    let (mut state, memory, mut effect, access) = input();
    effect.kind = crate::VirLoanKind::Mutable;
    let before = state.clone();
    // Exhaustion can happen at any point, including in field snapshot capture.
    for remaining in 0..80 {
        let mut budget = LogicBudget::default();
        budget
            .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
            .unwrap();
        let result = state.prepare_checked_child_borrow(&memory, effect, access, &mut budget);
        if let Ok((reserved, _)) = result {
            assert_eq!(
                reserved.next_predicate_scope,
                state.next_predicate_scope + 1
            );
        }
        assert_eq!(state, before);
    }
    state.next_predicate_scope = u64::MAX;
    let before = state.clone();
    assert!(
        state
            .prepare_checked_child_borrow(&memory, effect, access, &mut LogicBudget::default())
            .is_err()
    );
    assert_eq!(state, before);
}

#[test]
fn deep_reservation_audits_all_ancestors_and_the_actual_owner_atomically() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-deep-borrow.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("deep", source));
    let unit = output.vir().unwrap();
    let function = &unit.as_unit().runtime.functions[1];
    let (block, effect) = function
        .blocks
        .iter()
        .filter_map(|b| match b.instructions.first()?.instruction {
            crate::VirInstruction::LoanBeginChecked { effect, .. } => Some((b.id, effect)),
            _ => None,
        })
        .next_back()
        .unwrap();
    let cfg = crate::analyze_function_cfg(&unit.resolve().unwrap(), function.id).unwrap();
    assert!(cfg.all_obligations_proven());
    let state = cfg.block(block).unwrap().entry_state().unwrap().clone();
    let memory = &unit.as_unit().memory;
    let crate::VirMemoryTypeKind::Pointer { pointee, .. } =
        memory.kind(effect.reference.ty).unwrap()
    else {
        panic!()
    };
    let access = VirMemoryAccess::new(*pointee, memory.types[pointee.index()].layout);
    let (&parent_holder, parent) = state
        .predicates
        .inductive
        .iter()
        .find(|(_, p)| matches!(p.construction, Construction::BorrowedTail(_)))
        .unwrap();
    let Construction::BorrowedTail(view) = &parent.construction else {
        panic!()
    };
    let parent_loan = view.loan;
    let outer = view.parent;
    state
        .prepare_checked_child_borrow(memory, effect, access, &mut LogicBudget::default())
        .unwrap();
    for fault in 0..7 {
        let mut bad = state.clone();
        let mut request = effect;
        match fault {
            0 => bad
                .loan_mut(parent_loan)
                .unwrap()
                .set_activity(LoanActivity::Ended),
            1 => {
                bad.predicates
                    .inductive
                    .get_mut(&parent_holder)
                    .unwrap()
                    .stale = true
            }
            2 => {
                bad.predicates
                    .inductive
                    .values_mut()
                    .find(|p| p.id == outer)
                    .unwrap()
                    .stale = true
            }
            3 => {
                bad.predicates.inductive.remove(&parent_holder);
            }
            4 => {
                bad.predicates
                    .inductive
                    .get_mut(&parent_holder)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .id = InductiveOpeningId(u64::MAX)
            }
            5 => request.source_permission = VirValueId::new(u32::MAX),
            _ => bad
                .allocation_mut(view.allocation)
                .unwrap()
                .set_liveness(LivenessState::Dead),
        }
        let before = bad.clone();
        assert!(
            bad.prepare_checked_child_borrow(memory, request, access, &mut LogicBudget::default())
                .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, before);
    }
    for remaining in [0, 1, 16, 64] {
        let mut budget = LogicBudget::default();
        budget
            .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
            .unwrap();
        let before = state.clone();
        assert!(
            state
                .prepare_checked_child_borrow(memory, effect, access, &mut budget)
                .is_err()
        );
        assert_eq!(state, before);
    }
}

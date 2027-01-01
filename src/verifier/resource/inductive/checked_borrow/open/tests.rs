use super::*;

fn opened() -> (ResourceState, InductiveAction) {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-child-open.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("child-open", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = crate::analyze_function_cfg(&program, crate::VirFunctionId::new(1)).unwrap();
    assert!(cfg.all_obligations_proven());
    let state =
        cfg.blocks()
            .values()
            .flat_map(|b| b.instruction_states().unwrap())
            .find(|s| {
                s.predicates.inductive.values().any(|p|
            matches!(&p.construction, Construction::BorrowedTail(v) if v.opened.is_some()))
            })
            .unwrap()
            .clone();
    let (&holder, parent) = state
        .predicates
        .inductive
        .iter()
        .find(|(_, p)| matches!(&p.construction, Construction::BorrowedTail(_)))
        .unwrap();
    let Construction::BorrowedTail(view) = &parent.construction else {
        panic!()
    };
    let opened = view.opened.as_ref().unwrap();
    let request = output
        .vir()
        .unwrap()
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .find_map(|a| {
            let crate::VirPredicateActionKind::Inductive(r) = &a.kind else {
                return None;
            };
            (a.location.function() == crate::VirFunctionId::new(1) && r.holder == holder.0)
                .then_some(r)
        })
        .unwrap();
    let action = InductiveAction {
        holder,
        parameters: request
            .parameters
            .iter()
            .zip(&parent.definition.body.parameters)
            .map(|(id, p)| VirValue {
                id: *id,
                ty: match p.ty {
                    LogicType::Address(access) => VirType::Pointer { access },
                    LogicType::Bool => VirType::Bool,
                    _ => VirType::U64,
                },
            })
            .collect(),
        kind: InductiveActionKind::Fold {
            carrier: ActionCarrier::Opaque {
                head: opened.binding,
                tail: Some(opened.tail.holder),
            },
            witnesses: vec![],
        },
    };
    (state, action)
}

#[test]
fn opened_child_pins_the_loan_and_recovers_the_exact_tail_before_ending() {
    let (state, action) = opened();
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::BorrowedTail(view) = &parent.construction else {
        panic!()
    };
    let mut ended = state.clone();
    assert!(ended.finish_checked_child_borrow(view.loan).is_err());
    assert_eq!(ended, state);
    let restored = transfer(&state, parent, &action, &mut LogicBudget::default()).unwrap();
    assert_eq!(
        restored.values, state.values,
        "fold creates no runtime authority"
    );
    assert_eq!(restored.allocations, state.allocations);
    assert_eq!(
        restored.loans, state.loans,
        "refold alone does not end the loan"
    );
    let Construction::BorrowedTail(view) =
        &restored.predicates.inductive[&action.holder].construction
    else {
        panic!()
    };
    assert!(view.opened.is_none());
    assert_eq!(restored.predicates.len() + 1, state.predicates.len());
}

#[test]
fn forged_anchor_tail_or_authority_fails_without_partial_restoration() {
    let (state, action) = opened();
    let Construction::BorrowedTail(view) = &state.predicates.inductive[&action.holder].construction
    else {
        panic!()
    };
    let opened = view.opened.as_ref().unwrap();
    for fault in 0..8 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.predicates.inductive.remove(&opened.tail.holder);
            }
            1 => {
                bad.predicates
                    .inductive
                    .get_mut(&opened.tail.holder)
                    .unwrap()
                    .id = InductiveInstanceId(u64::MAX);
            }
            2 => {
                let duplicate = bad.predicates.inductive[&opened.tail.holder].clone();
                bad.predicates
                    .inductive
                    .insert(PredicateHolder(12345), duplicate);
            }
            3 => {
                bad.predicates
                    .inductive
                    .values_mut()
                    .find(|p| p.id == view.parent)
                    .unwrap()
                    .stale = true;
            }
            4 => {
                bad.loan_mut(view.loan)
                    .unwrap()
                    .set_activity(LoanActivity::Ended);
            }
            5 => {
                let value = *bad.value(opened.binding.permission).unwrap();
                bad.values.insert(VirValueId::new(12345), value);
            }
            6 => {
                bad.predicates
                    .inductive
                    .get_mut(&action.holder)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .id = InductiveOpeningId(u64::MAX);
            }
            _ => {
                bad.allocation_mut(view.allocation)
                    .unwrap()
                    .set_liveness(LivenessState::Dead);
            }
        }
        let before = bad.clone();
        let parent = &bad.predicates.inductive[&action.holder];
        assert!(
            transfer(&bad, parent, &action, &mut LogicBudget::default()).is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, before);
    }
}

#[test]
fn child_opening_and_refold_share_the_bounded_atomic_resource_protocol() {
    let (state, mut action) = opened();
    let parent = &state.predicates.inductive[&action.holder];
    let closed = transfer(&state, parent, &action, &mut LogicBudget::default()).unwrap();
    let InductiveActionKind::Fold { carrier, witnesses } = action.kind else {
        panic!()
    };
    action.kind = InductiveActionKind::Unfold { carrier, witnesses };
    let before = closed.clone();
    let parent = &closed.predicates.inductive[&action.holder];
    let reopened = transfer(&closed, parent, &action, &mut LogicBudget::default()).unwrap();
    assert_eq!(reopened.allocations, state.allocations);
    assert_ne!(
        reopened.predicates, state.predicates,
        "fresh opening and child identities"
    );
    for remaining in 0..100 {
        let mut budget = LogicBudget::default();
        budget
            .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
            .unwrap();
        let _ = transfer(&closed, parent, &action, &mut budget);
        assert_eq!(closed, before);
    }
}

#[test]
fn cyclic_reservation_is_rejected_without_recursion_or_ledger_mutation() {
    let (mut state, action) = opened();
    let parent = state.predicates.inductive.get_mut(&action.holder).unwrap();
    let Construction::BorrowedTail(view) = &mut parent.construction else {
        panic!()
    };
    // Every local edge check is internally consistent, but it points back to
    // itself. Only ancestor-cycle detection rejects this forged ledger.
    view.parent = parent.id;
    view.opening = parent.opening.as_ref().unwrap().id;
    let opened = view.opened.as_mut().unwrap();
    opened.tail.id = parent.id;
    opened.tail.arguments = parent.arguments.clone();
    let before = state.clone();
    let reserved = reservation(&state.predicates.inductive[&action.holder]).unwrap();
    assert_eq!(
        opaque::tail::check(&state, &reserved, &mut LogicBudget::default()),
        Err(invalid())
    );
    assert_eq!(state, before);
}

#[test]
fn branch_projection_requires_unique_live_reference_bindings() {
    let (state, action) = opened();
    let original = state.predicates.inductive[&action.holder].clone();
    let mut same = original.clone();
    let identities = || state.values().keys().map(|&id| (id, id));
    let exact = Coordinates::new(identities());
    project(&state, &mut same, &exact);
    assert_eq!(same, original);
    let Construction::BorrowedTail(view) = &original.construction else {
        panic!()
    };
    let binding = view.opened.as_ref().unwrap().binding;
    for missing in [binding.pointer, binding.permission] {
        let mut bad = original.clone();
        let partial = Coordinates::new(identities().filter(|&(id, _)| id != missing));
        project(&state, &mut bad, &partial);
        assert!(bad.stale);
        let duplicate = Coordinates::new(identities().chain([(missing, VirValueId::new(98000))]));
        let mut bad = original.clone();
        project(&state, &mut bad, &duplicate);
        assert!(bad.stale);
    }
    let mut stale = state.clone();
    stale
        .loan_mut(view.loan)
        .unwrap()
        .set_activity(LoanActivity::Ended);
    let mut bad = original.clone();
    project(&stale, &mut bad, &exact);
    assert!(bad.stale);
}

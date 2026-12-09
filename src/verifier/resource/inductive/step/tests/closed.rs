use super::super::super::closed as audit;
use super::*;

fn unfold_outer(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Unfold {
        holder: PredicateHolder(0),
        instance: token(s, 0),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    }
}

fn audit(s: &ResourceState) -> Result<(), InductiveCheckError> {
    let before = s.clone();
    let result = audit::check(
        s,
        &s.predicates.inductive[&PredicateHolder(0)],
        &mut LogicBudget::default(),
    );
    assert_eq!(*s, before);
    result
}

#[test]
fn lost_tail_carrier_rejects_fold_unfold_and_refold_atomically() {
    let (f, d, closed, _, _) = nested();
    let unfolded = run(&closed, &f, &d, &unfold_outer(&f, &closed)).unwrap();
    for mode in 0..3 {
        let mut state = if mode == 0 {
            closed.clone()
        } else {
            unfolded.clone()
        };
        let effect = match mode {
            0 => unfold_outer(&f, &state),
            1 => StepEffect::Refold {
                holder: PredicateHolder(0),
                instance: token(&state, 0),
                opening: state.inductive_opening(PredicateHolder(0)).unwrap(),
                parameters: f.parameters.clone(),
                witnesses: vec![None, None],
                tail: PredicateHolder(2),
            },
            _ => {
                // The same resources before constructing a new outer package.
                state.predicates.inductive.remove(&PredicateHolder(0));
                StepEffect::Fold {
                    holder: PredicateHolder(0),
                    parameters: f.parameters.clone(),
                    witnesses: vec![None, None],
                    head: f.head,
                    tail: PredicateHolder(2),
                    tail_instance: token(&state, 2),
                }
            }
        };
        let child = if mode == 0 {
            state
                .predicates
                .sealed_inductive
                .values_mut()
                .find(|i| i.branch() == Some(BranchId::Step))
                .unwrap()
        } else {
            state
                .predicates
                .inductive
                .get_mut(&PredicateHolder(2))
                .unwrap()
        };
        // A projection may retain the responsibility but lose its unique SSA carrier.
        child.construction.step_mut().unwrap().binding = None;
        assert_eq!(
            run(&state, &f, &d, &effect),
            error(PredicateError::MissingAuthority)
        );
    }
}

#[test]
fn closed_audit_checks_deep_records_not_only_the_visible_root() {
    let (_, _, original, _, child_head) = nested();
    assert_eq!(audit(&original), Ok(()));
    for mode in 0..5 {
        let mut s = original.clone();
        let expected = match mode {
            0 => {
                s.values.remove(&child_head.permission);
                PredicateError::MissingAuthority
            }
            1 => {
                *s.value_mut(child_head.pointer).unwrap() =
                    AbstractValue::Pointer(AbstractPointer::null());
                PredicateError::MissingAuthority
            }
            2 => {
                s.allocation_mut(AbstractAllocationId::new(0))
                    .unwrap()
                    .set_liveness(LivenessState::Dead);
                PredicateError::UnprovedRepresentation
            }
            3 => {
                s.allocation_mut(AbstractAllocationId::new(0))
                    .unwrap()
                    .mark_uninitialized(ByteRange::new(0, 8).unwrap())
                    .unwrap();
                PredicateError::UnprovedRepresentation
            }
            _ => {
                s.predicates
                    .sealed_inductive
                    .values_mut()
                    .find(|i| i.branch() == Some(BranchId::Base))
                    .unwrap()
                    .stale = true;
                PredicateError::InvalidBinding
            }
        };
        assert_eq!(audit(&s), Err(InductiveCheckError::Resource(expected)));
    }
}

#[test]
fn closed_audit_rejects_missing_cyclic_and_duplicate_child_identities() {
    let (_, _, original, _, _) = nested();
    let child_id = original.predicates.inductive[&PredicateHolder(0)]
        .construction
        .step()
        .unwrap()
        .tail;
    let base_id = original.predicates.sealed_inductive[&child_id]
        .construction
        .step()
        .unwrap()
        .tail;
    for mode in 0..4 {
        let mut s = original.clone();
        let expected = match mode {
            0 => {
                s.predicates.sealed_inductive.remove(&base_id);
                PredicateError::InvalidBinding
            }
            1 => {
                s.predicates
                    .sealed_inductive
                    .get_mut(&child_id)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .tail = child_id;
                PredicateError::AliasedAuthority
            }
            2 => {
                s.predicates.inductive.insert(
                    PredicateHolder(99),
                    s.predicates.sealed_inductive[&base_id].clone(),
                );
                PredicateError::AliasedAuthority
            }
            _ => {
                let mut other = s.predicates.inductive[&PredicateHolder(0)].clone();
                other.id = InductiveInstanceId(999);
                let head = other.construction.step_mut().unwrap();
                head.allocation = AbstractAllocationId::new(999);
                head.binding = None;
                head.tail = base_id;
                s.predicates.inductive.insert(PredicateHolder(99), other);
                PredicateError::AliasedAuthority
            }
        };
        assert_eq!(audit(&s), Err(InductiveCheckError::Resource(expected)));
    }
}

#[test]
fn closed_audit_rejects_available_alias_but_allows_consumed_copies() {
    let (_, _, mut s, _, child_head) = nested();
    let AbstractValue::Permission(consumed) = s.values[&child_head.permission] else {
        panic!()
    };
    s.define_value(VirValueId::new(99), AbstractValue::Permission(consumed))
        .unwrap();
    assert_eq!(audit(&s), Ok(()));
    *s.value_mut(VirValueId::new(99)).unwrap() =
        AbstractValue::Permission(consumed.with_availability(PermissionAvailability::Available));
    assert_eq!(
        audit(&s),
        Err(InductiveCheckError::Resource(
            PredicateError::AliasedAuthority
        ))
    );
}

#[test]
fn closed_audit_uses_the_callers_remaining_budget_without_mutating_state() {
    let (_, _, s, _, _) = nested();
    let before = s.clone();
    let root = &s.predicates.inductive[&PredicateHolder(0)];
    let mut budget = LogicBudget::default();
    // Leave enough for the declaration, then exhaust during the responsibility audit.
    root.definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&root.memory),
            &mut budget,
        )
        .unwrap();
    let mut remaining = 0;
    while budget.charge(1).is_ok() {
        remaining += 1;
    }
    let mut budget = LogicBudget::default();
    budget.charge(remaining - 1).unwrap();
    assert_eq!(
        audit::check(&s, root, &mut budget),
        Err(InductiveCheckError::Branch(BranchError::Logic(
            LogicError::Budget
        )))
    );
    assert_eq!(s, before);
}

#[test]
fn closed_audit_authenticates_the_record_and_hidden_key_not_only_the_id() {
    let (_, _, input, _, _) = nested();
    let root = input.predicates.inductive[&PredicateHolder(0)].clone();
    // Same ID and authority, different logical snapshot. The audit must not
    // authenticate a record that is not the one registered in this state.
    let mut detached = root.clone();
    detached.arguments.clear();
    let before = input.clone();
    assert_eq!(
        audit::check(&input, &detached, &mut LogicBudget::default()),
        Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding
        ))
    );
    assert_eq!(input, before);

    let mut hidden = input.clone();
    hidden.predicates.inductive.remove(&PredicateHolder(0));
    hidden
        .predicates
        .sealed_inductive
        .insert(InductiveInstanceId(999), root.clone());
    let before = hidden.clone();
    assert_eq!(
        audit::check(&hidden, &root, &mut LogicBudget::default()),
        Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding
        ))
    );
    assert_eq!(hidden, before);
}

use super::*;
const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/inductive-branch.nera"
));

fn constructed() -> ResourceState {
    let output = crate::analyze(&crate::SourceFile::from_text("branch.nera", SOURCE));
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = crate::analyze_function_cfg(&program, crate::VirFunctionId::new(0)).unwrap();
    cfg.blocks()
        .values()
        .flat_map(|block| block.instruction_states().unwrap())
        .find(|state| state.predicates.sealed_inductive.len() == 2)
        .unwrap()
        .clone()
}

#[test]
fn inductive_join_preserves_complete_identity_and_reaudits_both_sides() {
    let state = constructed();
    assert_eq!(state.join(&state).unwrap(), state);
    assert!(
        state.widen(&state).is_err(),
        "loop invariant support stays gated"
    );
    let holder = *state.predicates.inductive.keys().next().unwrap();
    let head = state.predicates.inductive[&holder]
        .construction
        .carrier()
        .unwrap();
    let binding = head.binding.unwrap();
    let mut later = state.clone();
    later.next_predicate_scope += 1;
    let joined = state.join(&later).unwrap();
    assert_eq!(joined.predicates, state.predicates);
    assert_eq!(joined.next_predicate_scope, later.next_predicate_scope);
    assert_eq!(joined, later.join(&state).unwrap());
    for fault in 0..8 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.predicates.sealed_inductive.pop_first();
            }
            1 => {
                bad.predicates.inductive.get_mut(&holder).unwrap().id = InductiveInstanceId(999);
            }
            2 => {
                bad.predicates.inductive.get_mut(&holder).unwrap().stale = true;
            }
            3 => {
                bad.predicates.inductive.insert(
                    PredicateHolder(999),
                    bad.predicates.inductive[&holder].clone(),
                );
            }
            4 => {
                bad.values.insert(
                    VirValueId::new(999),
                    AbstractValue::Permission(head.permission),
                );
            }
            5 => {
                bad.values.remove(&binding.permission);
            }
            6 => {
                let mut orphan = bad
                    .predicates
                    .sealed_inductive
                    .values()
                    .find(|i| i.branch() == Some(BranchId::Base))
                    .unwrap()
                    .clone();
                orphan.id = InductiveInstanceId(999);
                bad.predicates.sealed_inductive.insert(orphan.id, orphan);
            }
            7 => {
                bad.predicates.inductive.get_mut(&holder).unwrap().folded = false;
            }
            _ => unreachable!(),
        }
        let snapshot = bad.clone();
        assert!(state.join(&bad).is_err(), "fault {fault}");
        assert!(bad.join(&state).is_err(), "fault {fault}");
        // Equal ledgers alone are insufficient: audit the actual authority and
        // hidden graph even when both inputs carry the same corruption.
        if fault != 1 {
            assert!(bad.join(&bad).is_err(), "self fault {fault}");
        }
        assert_eq!(bad, snapshot);
    }
}

#[test]
fn source_branch_merge_has_a_valid_single_state_and_all_return_worlds() {
    let output = crate::analyze(&crate::SourceFile::from_text("branch.nera", SOURCE));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let function = &program.runtime().functions[1];
    let analysis = report.functions()[&function.id].cfg();
    let returned = function
        .blocks
        .iter()
        .find(|b| matches!(b.terminator.terminator, crate::VirTerminator::Return { .. }))
        .unwrap();
    let merged = analysis.blocks()[&returned.id].entry_state().unwrap();
    assert_eq!(merged.predicates.inductive.len(), 1);
    assert!(merged.predicates.sealed_inductive.is_empty());
    merged.check_joined_inductive().unwrap();
    let summary = report.functions()[&function.id].summary();
    assert_eq!(
        summary.inductive.as_ref().unwrap().returns.len(),
        analysis.returns().len()
    );
}

#[test]
fn branch_local_child_loans_return_one_opaque_identity_before_reopening_at_join() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-branch-close.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("branch-close", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let cfg = report.functions()[&crate::VirFunctionId::new(1)].cfg();
    let original = cfg
        .function_entry_state()
        .predicates
        .inductive
        .values()
        .next()
        .unwrap()
        .id;
    let targets = program.runtime().functions[1]
        .blocks
        .iter()
        .filter_map(|b| {
            if !b
                .instructions
                .iter()
                .any(|i| matches!(i.instruction, crate::VirInstruction::LoanEnd { .. }))
            {
                return None;
            }
            let crate::VirTerminator::Jump { target } = &b.terminator.terminator else {
                panic!()
            };
            Some(target.block)
        })
        .collect::<Vec<_>>();
    assert_eq!(targets.len(), 2);
    assert_eq!(targets[0], targets[1]);
    let merged = cfg.blocks()[&targets[0]].entry_state().unwrap();
    assert_eq!(merged.predicates.inductive.len(), 1);
    assert!(
        merged
            .predicates
            .inductive
            .values()
            .all(|p| matches!(p.construction, instance::Construction::Opaque(_)))
    );
    assert!(
        merged
            .loans
            .values()
            .all(|loan| loan.activity() == LoanActivity::Ended && loan.authorities().is_empty())
    );
    assert!(
        merged
            .allocations
            .keys()
            .all(|id| !matches!(id, AbstractAllocationId::InductiveLoan { .. }))
    );
    let (&holder, root) = merged.predicates.inductive.iter().next().unwrap();
    assert_eq!(root.id, original);
    assert!(merged.predicates.sealed_inductive.is_empty());
    assert_eq!(merged.join(merged).unwrap(), *merged);
    for fault in 0..3 {
        let mut bad = merged.clone();
        match fault {
            0 => bad.predicates.inductive.get_mut(&holder).unwrap().stale = true,
            1 => bad.predicates.inductive.get_mut(&holder).unwrap().folded = false,
            _ => {
                bad.values.remove(
                    &root
                        .construction
                        .carrier()
                        .unwrap()
                        .binding
                        .unwrap()
                        .permission,
                );
            }
        }
        let before = bad.clone();
        assert!(merged.join(&bad).is_err());
        assert!(bad.join(merged).is_err());
        assert!(
            bad.join(&bad).is_err(),
            "equal ledgers do not bypass current authority checks"
        );
        assert_eq!(bad, before);
    }
}

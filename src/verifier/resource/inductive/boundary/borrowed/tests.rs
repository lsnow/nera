use super::*;
const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/inductive-borrow-call.nera"
));

#[test]
fn borrowed_entry_and_exit_retain_actual_loan_and_reject_partial_return_atomically() {
    let output = crate::analyze(&crate::SourceFile::from_text("borrow-call.nera", SOURCE));
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = crate::analyze_function_cfg(&program, crate::VirFunctionId::new(1)).unwrap();
    let entry = cfg.function_entry_state();
    let holder = entry.inductive_predicate_holders().next().unwrap();
    let p = &entry.predicates.inductive[&holder];
    let head = p.construction.carrier().unwrap();
    let binding = head.binding.unwrap();
    let PermissionAuthority::Loan(id) = head.permission.authority() else {
        panic!();
    };
    assert!(entry.predicate_references_loan(id));
    let snapshot = entry.clone();
    let exported = export(entry, entry, holder, binding).unwrap();
    assert_eq!(entry, &snapshot);
    assert_eq!(exported.loan(id), entry.loan(id));
    assert_eq!(exported.predicate_instance_count(), 0);
    assert_eq!(
        exported.value(binding.permission),
        Some(&AbstractValue::Permission(head.permission))
    );
    assert!(
        closed::check_transport(entry, p, &mut LogicBudget::default()).is_err(),
        "borrowed view cannot become an owned tail"
    );
    for fault in 0..9 {
        let mut state = entry.clone();
        match fault {
            0 => {
                state.predicates.inductive.remove(&holder);
            }
            1 => state
                .loan_mut(id)
                .unwrap()
                .set_activity(LoanActivity::Ended),
            2 => {
                state
                    .loan_mut(id)
                    .unwrap()
                    .remove_authority(binding.permission);
            }
            3 => {
                state
                    .loan_mut(id)
                    .unwrap()
                    .add_authority(VirValueId::new(999));
            }
            4 => {
                state.loan_mut(id).unwrap().region = crate::VirBorrowRegionId::new(999);
            }
            5 => {
                state.values.insert(
                    VirValueId::new(999),
                    AbstractValue::Permission(head.permission),
                );
            }
            6 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .arguments
                    .clear();
            }
            7 => {
                state.predicates.inductive.get_mut(&holder).unwrap().id = InductiveInstanceId(999);
            }
            8 => {
                state.predicates.inductive.get_mut(&holder).unwrap().stale = true;
            }
            _ => unreachable!(),
        }
        let before = state.clone();
        assert!(
            export(&state, entry, holder, binding).is_err(),
            "fault {fault}"
        );
        assert_eq!(
            state, before,
            "fault {fault} must retain all input responsibility"
        );
    }
}

#[test]
fn entry_snapshot_and_interface_identity_are_checked_again_at_export() {
    let output = crate::analyze(&crate::SourceFile::from_text("borrow-call.nera", SOURCE));
    let program = output.vir().unwrap().resolve().unwrap();
    let id = crate::VirFunctionId::new(1);
    let cfg = crate::analyze_function_cfg(&program, id).unwrap();
    let function = &program.as_unit().runtime.functions[1];
    let inputs: Vec<_> = function.blocks[0].parameters.iter().map(|p| p.id).collect();
    let crate::VirTerminator::Return { values } = &function.blocks[0].terminator.terminator else {
        panic!();
    };
    let interface =
        crate::verifier::contract::inductive::Interface::instantiate(program.as_unit(), id)
            .unwrap()
            .unwrap();
    let before = cfg.returns()[0].observation_state();
    let mut state = before.clone();
    interface
        .export_post(&mut state, cfg.function_entry_state(), &inputs, values)
        .unwrap();
    let mut wrong = cfg.function_entry_state().clone();
    let holder = wrong.inductive_predicate_holders().next().unwrap();
    wrong
        .predicates
        .inductive
        .get_mut(&holder)
        .unwrap()
        .definition
        .declaration = crate::VirPredicateId::new(999);
    let mut state = before.clone();
    assert!(
        interface
            .export_post(&mut state, &wrong, &inputs, values)
            .is_err()
    );
    assert_eq!(&state, before);
    assert!(interface.entry_abi_view(&wrong, &inputs).is_err());
}

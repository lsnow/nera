#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-branch-close.nera");
#[test]
fn restored_child_loans_join_as_the_original_closed_owner() {
    frontend_checks::checked("inductive-branch-close", SOURCE, 42);
}

#[test]
fn both_arms_repeated_calls_and_empty_child_rejoin_without_leaking_loans() {
    let start = SOURCE.find("fn main").unwrap();
    let end = SOURCE.find("fn branch_restore").unwrap();
    let single = format!(
        "{}{}{}",
        &SOURCE[..start],
        r#"fn main()->u64 {
        let end=null<Node>(); let n=42; let choose=false;
        let mut outer=alloc<Node>(1); outer.value=n; outer.next=end;
        fold Chain(end,end,n); fold Chain(outer,end,n);
        outer=branch_restore(outer,end,n,choose);
        unfold Chain(outer,end,n); let answer=outer.value; free(outer);
        unfold Chain(end,end,n); finish Chain(end,end,n); finish Chain(outer,end,n);
        return answer;
    }
    "#,
        &SOURCE[end..]
    );
    for source in [
        SOURCE.replace("let choose=true;", "let choose=false;"),
        SOURCE.replace("outer=branch_restore(outer,end,n,choose);", "outer=branch_restore(outer,end,n,choose); let opposite=false; outer=branch_restore(outer,end,n,opposite);"),
        single,
    ] {
        frontend_checks::checked("branch-close-variants", &source, 42);
    }
}

#[test]
fn a_changed_field_in_either_arm_cannot_be_hidden_by_the_join() {
    for source in [
        SOURCE.replace("view.value=saved;", ""),
        SOURCE.replace("other.next=saved;", ""),
    ] {
        let out = frontend_checks::accepted("invalid-branch-close", &source);
        let report =
            nera::verify_program(&out.vir().unwrap().resolve().unwrap(), Default::default())
                .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report.functions()[&nera::VirFunctionId::new(1)]
                .cfg()
                .obligations()
                .iter()
                .any(|o| !o.obligation().is_proven()
                    && matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::PredicateActionValid { .. }
                    ))
        );
    }
}

#[test]
fn missing_refold_in_either_arm_does_not_select_a_closed_candidate_after_join() {
    for source in [
        SOURCE.replacen("                fold Chain(tail,end,limit);", "", 1),
        SOURCE.replace("                fold Chain(other,end,limit);", ""),
        SOURCE.replace("                fold Chain(tail,end,limit);", ""),
    ] {
        let out = nera::analyze(&nera::SourceFile::from_text("open-branch", &source));
        assert_ne!(out.status(), nera::FrontendStatus::AcceptedProposal);
        assert!(
            out.issues()
                .iter()
                .any(|i| i.diagnostic().message().contains("inductive")
                    || i.diagnostic().message().contains("refold")),
            "{:?}",
            out.issues()
        );
    }
}

#[test]
fn independent_vir_checks_refold_and_loan_end_before_the_common_successor() {
    use nera::{
        InductivePredicateActionKind as K, InductivePredicateCarrier as C, VirInstruction as I,
        VirPredicateActionKind as A,
    };
    let out = frontend_checks::accepted("independent-branch-close", SOURCE);
    for fault in 0..2 {
        let mut unit = out.vir().unwrap().as_unit().clone();
        if fault == 0 {
            let request = unit
                .specs
                .predicate_actions_mut()
                .iter_mut()
                .find_map(|a| {
                    let A::Inductive(r) = &mut a.kind else {
                        return None;
                    };
                    (a.location.function() == nera::VirFunctionId::new(1)
                        && r.holder == 0
                        && matches!(
                            r.kind,
                            K::Fold {
                                carrier: C::Opaque { .. },
                                ..
                            }
                        ))
                    .then_some(r)
                })
                .unwrap();
            let K::Fold { carrier, .. } = request.kind else {
                unreachable!()
            };
            request.kind = K::Unfold {
                carrier,
                witnesses: vec![],
            };
        } else {
            let block = unit.runtime.functions[1]
                .blocks
                .iter_mut()
                .find(|b| {
                    b.instructions
                        .iter()
                        .any(|i| matches!(i.instruction, I::LoanEnd { .. }))
                })
                .unwrap();
            let owner_permission = block
                .instructions
                .iter()
                .find_map(|i| match i.instruction {
                    I::LoanBeginChecked { effect, .. } => Some(effect.source_permission),
                    _ => None,
                })
                .unwrap();
            let end = block
                .instructions
                .iter_mut()
                .find_map(|i| match &mut i.instruction {
                    I::LoanEnd { effect } => Some(effect),
                    _ => None,
                })
                .unwrap();
            end.source_permission = owner_permission;
        }
        let unit = unit.into_validated().unwrap();
        let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "fault {fault}");
        assert!(
            report.functions()[&nera::VirFunctionId::new(1)]
                .cfg()
                .obligations()
                .iter()
                .any(|o| !o.obligation().is_proven()
                    && matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::PredicateActionValid { .. }
                            | nera::ResourceObligationKind::LoanEndedExactlyOnce { .. }
                    )),
            "fault {fault}: {:?}",
            report.functions()[&nera::VirFunctionId::new(1)]
                .cfg()
                .obligations()
                .iter()
                .filter(|o| !o.obligation().is_proven())
                .map(|o| o.obligation().kind())
                .collect::<Vec<_>>()
        );
    }
}

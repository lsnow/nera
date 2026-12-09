#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-deep-borrow.nera");
#[test]
fn deep_child_read_write_restores_before_ancestor_refold() {
    frontend_checks::checked("inductive-deep-borrow", SOURCE, 42);
}

#[test]
fn deep_updates_require_exact_value_and_link_restoration() {
    for source in [
        SOURCE.replace("deep.value=saved_value;", ""),
        SOURCE.replace("deep.next=saved_link;", ""),
        SOURCE.replace("deep.value=saved_value;", "deep.value=limit;"),
    ] {
        rejected(&source, |kind| {
            matches!(
                kind,
                nera::ResourceObligationKind::LoanEndedExactlyOnce { .. }
            )
        });
    }
}

fn rejected(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("invalid-deep-borrow", source);
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&nera::VirFunctionId::new(1)]
            .cfg()
            .obligations()
            .iter()
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{:?}",
        report.diagnostics()
    );
}

#[test]
fn deep_access_requires_a_nonempty_held_child_and_live_ancestor() {
    for source in [
        SOURCE.replace("if (child_next != null<Node>())", "if (limit != 0)"),
        SOURCE.replace("let deep=&mut *child_next;", "let deep=&mut *end;"),
        SOURCE.replace("let deep=&mut *child_next;", "let deep=&mut *next;"),
    ] {
        rejected(&source, |kind| {
            matches!(kind, nera::ResourceObligationKind::LoanCompatible { .. })
        });
    }
}

#[test]
fn repeated_calls_and_empty_suffix_restore_each_ancestor() {
    for source in [
        SOURCE.replace(
            "outer=deep_restore(outer,end,n);",
            "outer=deep_restore(outer,end,n); outer=deep_restore(outer,end,n);",
        ),
        SOURCE
            .replace(
                "let saved_value=deep.value;",
                "unfold Chain(deep,end,limit); let saved_value=deep.value;",
            )
            .replace(
                "deep.next=saved_link;",
                "deep.next=saved_link; fold Chain(deep,end,limit);",
            ),
        SOURCE
            .replace(
                "    let last=alloc<Node>(1); last.value=77; last.next=end;",
                "",
            )
            .replace("    fold Chain(last,end,n);", "")
            .replace("node.next=&raw mut *last;", "node.next=end;")
            .replace("    unfold Chain(last,end,n);", "")
            .replace("    assert last.value == 77;", "")
            .replace("    free(last);", "")
            .replace("    finish Chain(last,end,n);", ""),
    ] {
        frontend_checks::checked("repeated-deep-borrow", &source, 42);
    }
}

#[test]
fn independent_vir_cannot_end_an_ancestor_early_or_substitute_its_loan_permission() {
    let output = frontend_checks::accepted("independent-deep", SOURCE);
    for fault in 0..2 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let block = unit.runtime.functions[1]
            .blocks
            .iter_mut()
            .rev()
            .find(|b| {
                b.instructions
                    .iter()
                    .filter(|i| matches!(i.instruction, nera::VirInstruction::LoanEnd { .. }))
                    .count()
                    == 2
            })
            .unwrap();
        let ancestor = block
            .instructions
            .iter()
            .find_map(|i| match i.instruction {
                nera::VirInstruction::LoanEnd { effect }
                    if block
                        .parameters
                        .iter()
                        .any(|p| p.id == effect.source_permission) =>
                {
                    Some(effect)
                }
                _ => None,
            })
            .unwrap();
        if fault == 0 {
            // Reuse a well-typed instruction slot; independent resource checks
            // must reject the still-open ancestor even without source planning.
            let end = block
                .instructions
                .iter_mut()
                .find(|i| matches!(i.instruction, nera::VirInstruction::LoanEnd { .. }))
                .unwrap();
            end.instruction = nera::VirInstruction::LoanEnd { effect: ancestor };
        } else {
            let begin = block
                .instructions
                .iter_mut()
                .find_map(|i| match &mut i.instruction {
                    nera::VirInstruction::LoanBeginChecked { effect, .. } => Some(effect),
                    _ => None,
                })
                .unwrap();
            begin.source_permission = ancestor.source_permission;
        }
        let validated = unit.into_validated().unwrap();
        let report =
            nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "fault {fault}");
        assert!(
            report.functions()[&nera::VirFunctionId::new(1)]
                .cfg()
                .obligations()
                .iter()
                .any(|o| {
                    !o.obligation().is_proven()
                        && matches!(
                            o.obligation().kind(),
                            nera::ResourceObligationKind::LoanEndedExactlyOnce { .. }
                                | nera::ResourceObligationKind::LoanCompatible { .. }
                        )
                }),
            "fault {fault}"
        );
    }
}

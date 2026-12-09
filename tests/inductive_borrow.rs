#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-borrow.nera");

#[test]
fn closed_package_borrows_end_before_owner_use_and_real_cleanup() {
    frontend_checks::checked("inductive-borrow.nera", SOURCE, 42);
    frontend_checks::checked("borrow-again.nera", &SOURCE.replacen(
        "    let moved=outer;", "    let again=&mut *outer; let seen=&raw mut *again; assert seen == address;\n    let moved=outer;", 1), 42);
}

#[test]
fn live_borrows_keep_the_whole_package_sealed_and_cannot_be_forged_from_a_head_loan() {
    use nera::ResourceObligationKind as K;
    type Case = (&'static str, String, fn(K) -> bool);
    let cases: Vec<Case> = vec![
        ("owner-unfold-during-borrow", SOURCE.replacen("    let address=&raw mut *view;", "    unfold Chain(outer,end,n); fold Chain(outer,end,n);\n    let address=&raw mut *view;", 1), |k| matches!(k,K::PredicateActionValid { .. })),
        ("owner-free-during-borrow", SOURCE.replacen("    let address=&raw mut *view;", "    free(outer);\n    let address=&raw mut *view;",1), |k| matches!(k,K::PermissionAvailable { .. })),
        ("owner-move-during-borrow", SOURCE.replace("let outer=alloc", "let mut outer=alloc").replacen("    let address=&raw mut *view;", "    let stolen=outer; outer=stolen;\n    let address=&raw mut *view;",1), |k| matches!(k,K::PredicateCarrierMovable { .. })),
        ("borrowed-field-read", SOURCE.replace("let address=&raw mut *view;", "let value=view.value; let address=&raw mut *view;"), |k| matches!(k,K::PermissionAvailable { .. })),
        ("borrowed-field-write", SOURCE.replace("let address=&raw mut *view;", "view.value=7; let address=&raw mut *view;"), |k| matches!(k,K::PermissionAvailable { .. })),
        ("hidden-child-borrow", SOURCE.replacen("    let address=&raw mut *view;", "    let child=&mut *node; let bad=&raw mut *child; assert bad != end;\n    let address=&raw mut *view;",1), |k| matches!(k,K::PermissionAvailable { .. })),
        ("second-borrow", SOURCE.replacen("    let address=&raw mut *view;", "    let other=&mut *outer; let bad=&raw mut *other; assert bad != end;\n    let address=&raw mut *view;",1), |k| matches!(k,K::PermissionAvailable { .. })),
        ("head-loan-is-not-a-package", SOURCE.replacen("    let view=&mut *outer;", "    unfold Chain(outer,end,n); let view=&mut *outer; fold Chain(outer,end,n);",1), |k| matches!(k,K::PredicateActionValid { .. })),
    ];
    for (name, source, expected) in cases {
        let output = frontend_checks::accepted(name, &source);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report.functions().values().any(|f| f
                .cfg()
                .obligations()
                .iter()
                .chain(f.cfg().summary_pending())
                .any(|o| expected(o.obligation().kind()) && !o.obligation().is_proven())),
            "{name}: {:?}",
            report
                .diagnostics()
                .iter()
                .map(|d| d.message())
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn independent_end_cannot_reuse_a_previous_borrow_to_release_the_next() {
    let source = SOURCE.replacen("    let moved=outer;", "    let again=&mut *outer; let seen=&raw mut *again; assert seen == address;\n    let moved=outer;", 1);
    let output = frontend_checks::accepted("borrow.nera", &source);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let instructions = &mut unit.runtime.functions[0].blocks[0].instructions;
    let mut first = None;
    let mut replaced = false;
    for i in instructions {
        if let nera::VirInstruction::LoanEnd { effect } = &mut i.instruction {
            if let Some(previous) = first {
                // End the first loan again, leaving the next reservation live.
                // Preserve source origins and all instruction/action locations.
                *effect = nera::VirLoanEffect {
                    origin: effect.origin,
                    ..previous
                };
                replaced = true;
                break;
            }
            first = Some(*effect);
        }
    }
    assert!(replaced);
    let unit = unit.into_validated().unwrap();
    let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(report.functions().values().any(|f| {
        f.cfg()
            .obligations()
            .iter()
            .chain(f.cfg().summary_pending())
            .any(|o| {
                !o.obligation().is_proven()
                    && matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::LoanEndedExactlyOnce { .. }
                    )
            })
    }));
}

#[test]
fn borrow_specs_erase_without_changing_runtime_loans_calls_or_cleanup() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Chain").next().unwrap(),
        &SOURCE[SOURCE.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|line| {
            !["fold ", "unfold ", "finish ", "requires "]
                .iter()
                .any(|prefix| line.trim_start().starts_with(prefix))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("borrow.nera", SOURCE);
    let erased = frontend_checks::accepted("borrow-erased.nera", &ordinary);
    let a = checked.vir().unwrap().as_unit();
    let b = erased.vir().unwrap().as_unit();
    assert_eq!(a.runtime.abis, b.runtime.abis);
    assert_eq!(a.runtime.functions.len(), b.runtime.functions.len());
    for (a, b) in a.runtime.functions.iter().zip(&b.runtime.functions) {
        assert_eq!(a.signature, b.signature);
        assert_eq!(a.blocks.len(), b.blocks.len());
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.instructions
                    .iter()
                    .map(|i| without_origin(&i.instruction))
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| without_origin(&i.instruction))
                    .collect::<Vec<_>>()
            );
            assert_eq!(a.terminator.terminator, b.terminator.terminator);
        }
    }
}

// Origins locate erased source text; they are not executable loan semantics.
fn without_origin(instruction: &nera::VirInstruction) -> nera::VirInstruction {
    let mut instruction = instruction.clone();
    match &mut instruction {
        nera::VirInstruction::LoanBegin { effect, .. }
        | nera::VirInstruction::LoanEnd { effect } => effect.origin = nera::VirOriginId::new(0),
        nera::VirInstruction::LoanEndAuthority { effect } => {
            effect.origin = nera::VirOriginId::new(0)
        }
        _ => {}
    }
    instruction
}

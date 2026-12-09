#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-branch.nera");

#[test]
fn guarded_unknown_endpoint_returns_the_original_package() {
    frontend_checks::checked("inductive-branch.nera", SOURCE, 42);
}

const BRANCH: &str = "if (address != end) {
        fold Chain(head,end,limit);
        unfold Chain(head,end,limit);
        free(head);
        finish Chain(head,end,limit);
    } else {
        free(head);
    }";

#[test]
fn both_guard_directions_and_repeated_calls_preserve_hidden_cleanup() {
    let reversed = SOURCE.replace(
        BRANCH,
        "if (address == end) { free(head); } else {
        fold Chain(head,end,limit);
        unfold Chain(head,end,limit);
        free(head);
        finish Chain(head,end,limit);
    }",
    );
    assert_ne!(reversed, SOURCE);
    frontend_checks::checked("reversed-guard.nera", &reversed, 42);
    frontend_checks::checked(
        "twice.nera",
        &SOURCE.replace(
            "outer=wrap(outer,end,n);",
            "outer=wrap(outer,end,n); outer=wrap(outer,end,n);",
        ),
        42,
    );
    frontend_checks::checked(
        "closed-branch.nera",
        &SOURCE.replace(
            "    unfold Chain(outer,end,n);",
            "    if (n == 42) { let address=&raw mut *outer; assert address == address; }
    unfold Chain(outer,end,n);",
        ),
        42,
    );
    frontend_checks::checked(
        "guard-assert.nera",
        &SOURCE.replace(
            "        fold Chain(head,end,limit);",
            "        assert address != end;
        fold Chain(head,end,limit);",
        ),
        42,
    );
}

fn rejected_at(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-branch.nera", source);
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = nera::analyze_function_cfg(&program, nera::VirFunctionId::new(1)).unwrap();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{source}\n{:#?} pending {:#?}",
        cfg.obligations()
            .iter()
            .filter(|o| !o.obligation().is_proven())
            .collect::<Vec<_>>(),
        cfg.summary_pending()
    );
    assert!(
        !nera::verify_program(&program, Default::default())
            .is_ok_and(|report| report.is_memory_checked_core0())
    );
}

#[test]
fn wrong_unrelated_and_forgotten_guards_do_not_establish_a_constructor() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE.replace("if (address != end)", "if (address == end)"),
        SOURCE.replace("if (address != end)", "if (limit == 0)"),
        SOURCE.replace("let address=&raw mut *head;", "let address=&raw mut *tail;"),
        SOURCE.replace(
            BRANCH,
            "if (address != end) { assert address != end; }
        fold Chain(head,end,limit);
        unfold Chain(head,end,limit);
        free(head);
        finish Chain(head,end,limit);",
        ),
    ] {
        rejected_at(&source, |k| matches!(k, K::PredicateActionValid { .. }));
    }
}

#[test]
fn branches_cannot_free_sealed_inputs_or_leave_a_sealed_temporary() {
    use nera::ResourceObligationKind as K;
    rejected_at(
        &SOURCE.replace(
            "    } else {
        free(head);",
            "    } else {
        free(tail); free(head);",
        ),
        |k| matches!(k, K::PermissionAvailable { .. }),
    );
    rejected_at(
        &SOURCE.replace(
            "        unfold Chain(head,end,limit);
        free(head);
        finish Chain(head,end,limit);",
            "",
        ),
        |k| matches!(k, K::PermissionAvailable { .. }),
    );
}

#[test]
fn independent_vir_admission_still_rejects_cycles() {
    let output = frontend_checks::accepted("cycle.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let function = &mut unit.runtime.functions[1];
    let entry = function.entry;
    let parameters = function.blocks[0].parameters.iter().map(|p| p.id).collect();
    let nera::VirTerminator::Branch { then_target, .. } =
        &mut function.blocks[0].terminator.terminator
    else {
        panic!()
    };
    then_target.block = entry;
    then_target.arguments = parameters;
    assert!(unit.validate().is_err());
}

#[test]
fn branch_contracts_and_actions_erase_without_changing_runtime_control_flow() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Chain").next().unwrap(),
        &SOURCE[SOURCE.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !["fold ", "unfold ", "finish ", "requires "]
                .iter()
                .any(|prefix| line.starts_with(prefix))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("checked-call.nera", SOURCE);
    let erased = frontend_checks::accepted("erased-call.nera", &ordinary);
    frontend_checks::checked("erased-branch.nera", &ordinary, 42);
    let left = checked.vir().unwrap().as_unit();
    let right = erased.vir().unwrap().as_unit();
    assert_eq!(left.runtime.abis, right.runtime.abis);
    assert_eq!(left.runtime.functions.len(), right.runtime.functions.len());
    for (a, b) in left.runtime.functions.iter().zip(&right.runtime.functions) {
        assert_eq!(a.signature, b.signature);
        assert_eq!(a.blocks.len(), b.blocks.len());
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.instructions
                    .iter()
                    .map(|i| std::mem::discriminant(&i.instruction))
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| std::mem::discriminant(&i.instruction))
                    .collect::<Vec<_>>()
            );
            // Specification uses can keep extra scalar block arguments alive.
            // They add no executable operations; compare CFG edges separately
            // from those SSA names and check the erased program's execution.
            let edges = |t: &nera::VirTerminator| match t {
                nera::VirTerminator::Jump { target } => vec![target.block],
                nera::VirTerminator::Branch {
                    then_target,
                    else_target,
                    ..
                } => vec![then_target.block, else_target.block],
                nera::VirTerminator::Return { .. } => vec![],
            };
            assert_eq!(
                std::mem::discriminant(&a.terminator.terminator),
                std::mem::discriminant(&b.terminator.terminator)
            );
            assert_eq!(
                edges(&a.terminator.terminator),
                edges(&b.terminator.terminator)
            );
        }
    }
}

#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-empty-call.nera");

#[test]
fn empty_and_nonempty_packages_use_the_same_owner_interface() {
    frontend_checks::checked("inductive-empty-call.nera", SOURCE, 42);
}

#[test]
fn empty_owner_and_package_survive_repeated_calls_and_a_new_result_local() {
    frontend_checks::checked(
        "twice-empty.nera",
        &SOURCE.replace(
            "empty=observe(empty,endpoint,n);",
            "empty=observe(empty,endpoint,n); empty=observe(empty,endpoint,n);",
        ),
        42,
    );
    frontend_checks::checked(
        "moved-empty.nera",
        &SOURCE
            .replace(
                "empty=observe(empty,endpoint,n);",
                "let received=observe(empty,endpoint,n);",
            )
            .replace(
                "unfold Chain(empty,empty,n);",
                "unfold Chain(received,received,n);",
            )
            .replace(
                "finish Chain(empty,empty,n);",
                "finish Chain(received,received,n);",
            )
            .replace("free(empty);", "free(received);"),
        42,
    );
}

fn rejected(source: &str, function: u32, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-empty.nera", source);
    let program = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&program, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0(), "{source}");
    let cfg = report.functions()[&nera::VirFunctionId::new(function)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{source}\n{:?}",
        report.diagnostics()
    );
}

#[test]
fn empty_opening_grants_no_endpoint_read_write_or_free_authority() {
    use nera::ResourceObligationKind as K;
    for operation in ["let forbidden=tail.value;", "tail.value=42;", "free(tail);"] {
        rejected(
            &SOURCE.replace(
                "    } else {\n        unfold Chain(tail,end,limit);",
                &format!("    }} else {{\n        unfold Chain(tail,end,limit); {operation}"),
            ),
            1,
            |k| matches!(k, K::PermissionAvailable { .. }),
        );
    }
}

#[test]
fn missing_package_wrong_endpoint_and_unsealed_return_are_rejected() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE
            .replace("    fold Chain(empty,empty,n);\n", "")
            .replace("    unfold Chain(empty,empty,n);\n", "")
            .replace("    finish Chain(empty,empty,n);\n", ""),
        SOURCE.replace("observe(empty,endpoint,n)", "observe(empty,end,n)"),
    ] {
        rejected(&source, 0, |k| {
            matches!(k, K::PredicateInterfaceValid { ensures: false, .. })
        });
    }
    rejected(&SOURCE.replace(
        "    } else {\n        unfold Chain(tail,end,limit);\n        assert address == end;\n        fold Chain(tail,end,limit);",
        "    } else {\n        unfold Chain(tail,end,limit);"),
        1, |k| matches!(k, K::PredicateInterfaceValid { ensures: true, .. } | K::PredicateCarrierMovable { .. }));
}

#[test]
fn empty_return_does_not_initialize_the_separate_endpoint_owner() {
    use nera::ResourceObligationKind as K;
    rejected(
        &SOURCE.replace(
            "    free(empty);",
            "    let forbidden=empty.value; free(empty);",
        ),
        0,
        |k| matches!(k, K::MemoryInitialized { .. }),
    );
}

#[test]
fn empty_branch_actions_erase_without_changing_runtime_control_flow() {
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
    // Erasure preserves execution, not the strength of inferred contracts.
    // Without Chain the ordinary inference requires an initialized input for
    // the conditional reads, so it cannot prove this uninitialized empty call.
    // The annotated source above must still pass the public verifier.
    let erased_program = erased.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(erased_program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(42)]
    );
    nera::backend::X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(erased_program.runtime())
        .unwrap();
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

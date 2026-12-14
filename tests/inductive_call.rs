#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-call.nera");

#[test]
fn unknown_tail_call_uses_the_public_compiler_and_summary_pipeline() {
    let output = frontend_checks::accepted("inductive-call.nera", SOURCE);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let callee = report
        .functions()
        .get(&nera::VirFunctionId::new(1))
        .unwrap();
    assert_eq!(
        callee.summary().state,
        nera::verifier::summary::SummaryState::Closed
    );
    let boundary = callee.summary().inductive.as_ref().unwrap();
    assert_eq!(boundary.inputs.len(), 1);
    assert_eq!(boundary.returns.len(), 1);
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report
            .diagnostics()
            .iter()
            .map(|d| d.message())
            .collect::<Vec<_>>()
    );
    frontend_checks::checked("inductive-call.nera", SOURCE, 42);
    frontend_checks::checked(
        "inductive-call-twice.nera",
        &SOURCE.replace(
            "node=wrap(node,end,n);",
            "node=wrap(node,end,n); node=wrap(node,end,n);",
        ),
        42,
    );
}

#[test]
fn call_contracts_and_actions_erase_without_changing_runtime_instructions() {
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
                    .map(|i| &i.instruction)
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| &i.instruction)
                    .collect::<Vec<_>>()
            );
            assert_eq!(a.terminator.terminator, b.terminator.terminator);
        }
    }
}

#[test]
fn invalid_unknown_tail_calls_fail_resource_obligations() {
    use nera::ResourceObligationKind as K;
    type Case = (&'static str, String, fn(K) -> bool);
    let cases: Vec<Case> = vec![
        (
            "unknown-endpoint-guard",
            SOURCE.replace("root == null<Node>()", "root == end"),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "wrong-link",
            SOURCE.replace("head.next=&raw mut *tail;", "head.next=end;"),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "fabricated-input",
            SOURCE.replace(
                "fold Chain(node,end,n);\n    node=wrap(node,end,n);",
                "node=wrap(node,end,n);\n    fold Chain(node,end,n);",
            ),
            |k| matches!(k, K::PredicateInterfaceValid { ensures: false, .. }),
        ),
        (
            "sealed-read",
            SOURCE.replace(
                "head.next=&raw mut *tail;",
                "head.next=&raw mut *tail; let bad=tail.value;",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "sealed-free",
            SOURCE.replace(
                "head.next=&raw mut *tail;",
                "head.next=&raw mut *tail; free(tail);",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "hidden-address",
            SOURCE.replace(
                "    fold Chain(head,end,limit);",
                "    fold Chain(head,end,limit); let bad=&raw mut *tail;",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "overlapping-head",
            // Direct local moves now retain the opaque candidate and reject
            // fold before execution. Field transport keeps this negative at
            // the resource layer: head still owns the tail's actual carrier.
            SOURCE
                .replace("fn main", "struct Carrier { item:Own<Node>, } fn main")
                .replace(
                    "let head=alloc<Node>(1); head.value=limit; head.next=&raw mut *tail;",
                    "let box=alloc<Carrier>(1); box.item=tail; let head=box.item; free(box);",
                ),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "lost-tail",
            SOURCE
                .replace("    free(head);", "")
                .replace("    finish Chain(head,end,limit);", "")
                .replace("    return tail;", "    return head;"),
            |k| matches!(k, K::PredicateInterfaceValid { ensures: true, .. }),
        ),
        (
            "double-use",
            SOURCE.replace("    free(node);", "    free(node); free(node);"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
    ];
    for (name, source, expected) in cases {
        let output = frontend_checks::accepted(name, &source);
        let program = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report.functions().values().any(|f| {
                f.cfg()
                    .obligations()
                    .iter()
                    .chain(f.cfg().summary_pending())
                    .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind()))
            }),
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
fn broader_function_profiles_remain_explicitly_gated() {
    for source in [
        SOURCE.replace("return tail;", "return wrap(tail,end,limit);"),
        SOURCE.replace("return tail;", "while false {} return tail;"),
        SOURCE.replace(" ensures Chain(result,end,limit);", ""),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text("gated-call.nera", source));
        assert!(output.vir().is_none());
        assert!(
            output.issues().iter().any(|i| i
                .diagnostic()
                .message()
                .contains("recursive resource validation")),
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn old_call_carrier_cannot_be_reused_by_well_typed_vir() {
    let text = SOURCE.replace(
        "node=wrap(node,end,n);",
        "node=wrap(node,end,n); node=wrap(node,end,n);",
    );
    let output = frontend_checks::accepted("old-carrier.nera", &text);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let mut previous: Option<Vec<nera::VirValueId>> = None;
    for instruction in &mut unit.runtime.functions[0].blocks[0].instructions {
        if let nera::VirInstruction::Call { arguments, .. } = &mut instruction.instruction {
            if let Some(old) = &previous {
                *arguments = old.clone();
            } else {
                previous = Some(arguments.clone());
            }
        }
    }
    let validated = unit.into_validated().unwrap();
    let report = nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&nera::VirFunctionId::new(0)]
            .cfg()
            .summary_pending()
            .iter()
            .any(|o| matches!(
                o.obligation().kind(),
                nera::ResourceObligationKind::PredicateInterfaceValid { ensures: false, .. }
            ) && o.obligation().status() == nera::ObligationStatus::Refuted
                && o.obligation().failure()
                    == Some(nera::ResourceFailure::Predicate(
                        nera::verifier::PredicateError::NoMatchingCarrier
                    )))
    );
}

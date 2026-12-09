#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-move.nera");

#[test]
fn source_moves_preserve_the_package_and_hidden_tail_across_a_real_call() {
    frontend_checks::checked("inductive-move.nera", SOURCE, 42);
    // Assignment retires ordinary destination storage and uses the same path
    // as let-initialization; moving back keeps the original holder ID.
    frontend_checks::checked(
        "move-assignment.nera",
        &SOURCE
            .replace(
                "let returned=wrap(moved,end,n);",
                "let mut returned=alloc<Node>(1); returned=wrap(moved,end,n);",
            )
            .replace(
                "let received=returned;",
                "let mut received=alloc<Node>(1); received=returned;",
            ),
        42,
    );
    frontend_checks::checked(
        "move-back.nera",
        &SOURCE
            .replace("let outer=alloc", "let mut outer=alloc")
            .replace(
                "let returned=wrap(moved,end,n);",
                "outer=moved; let returned=wrap(outer,end,n);",
            ),
        42,
    );
}

#[test]
fn moved_or_hidden_carriers_cannot_be_reused_and_cleanup_responsibility_is_retained() {
    use nera::ResourceObligationKind as K;
    type Case = (&'static str, String, fn(K) -> bool);
    let cases: Vec<Case> = vec![
        (
            "old-owner-free",
            SOURCE.replace("let moved=outer;", "let moved=outer; free(outer);"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "old-owner-move",
            SOURCE.replace(
                "let moved=outer;",
                "let moved=outer; let duplicate=outer; free(duplicate);",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "old-owner-call",
            SOURCE.replace(
                "let moved=outer;",
                "let moved=outer; let duplicate=wrap(outer,end,n);",
            ),
            // Argument evaluation already attempts to move the consumed owner.
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "old-call-input-free",
            SOURCE.replace(
                "let returned=wrap(moved,end,n);",
                "let returned=wrap(moved,end,n); free(moved);",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "old-callee-input-free",
            SOURCE.replace("let moved_tail=tail;", "let moved_tail=tail; free(tail);"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "hidden-child-move",
            SOURCE.replace(
                "let moved=outer;",
                "let moved=outer; let stolen=node; free(stolen);",
            ),
            |k| matches!(k, K::PredicateCarrierMovable { .. }),
        ),
        (
            "missing-head-cleanup",
            SOURCE.replace("    free(received);", ""),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "missing-tail-cleanup",
            SOURCE.replace("    free(node);", ""),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
    ];
    for (name, text, expected) in cases {
        let output = frontend_checks::accepted(name, &text);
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
fn move_requests_keep_original_holders_and_independent_vir_rejects_old_permissions() {
    let output = frontend_checks::accepted("move.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let actions: Vec<_> = unit
        .specs
        .predicate_actions()
        .iter()
        .filter_map(|a| {
            if let nera::VirPredicateActionKind::Inductive(request) = &a.kind {
                Some(request)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        actions[2].holder, actions[3].holder,
        "outer package survives moves and call"
    );
    let old = actions[2].head().unwrap();
    assert_ne!(old.permission, actions[3].head().unwrap().permission);
    let nera::VirPredicateActionKind::Inductive(request) =
        &mut unit.specs.predicate_actions_mut()[3].kind
    else {
        panic!()
    };
    let nera::InductivePredicateActionKind::Unfold {
        carrier: nera::InductivePredicateCarrier::Step { head, .. },
        ..
    } = &mut request.kind
    else {
        panic!()
    };
    *head = old;
    request.parameters[0] = old.pointer;
    let validated = unit.into_validated().unwrap();
    let report = nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| o.obligation().kind()
                == nera::ResourceObligationKind::PredicateActionValid { action: 3 }
                && !o.obligation().is_proven())
    );
}

#[test]
fn move_specs_erase_without_changing_runtime_moves_calls_or_cleanup() {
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
    let checked = frontend_checks::accepted("move.nera", SOURCE);
    let erased = frontend_checks::accepted("move-erased.nera", &ordinary);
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

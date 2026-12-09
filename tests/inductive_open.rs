#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-open.nera");
#[test]
fn opaque_head_is_read_and_refolded_before_original_package_cleanup() {
    frontend_checks::checked("inductive-open.nera", SOURCE, 42);
}

#[test]
fn repeated_openings_and_calls_restore_the_same_hidden_package() {
    frontend_checks::checked("twice-open.nera", &SOURCE.replace(
        "        fold Chain(tail,end,limit);",
        "        fold Chain(tail,end,limit); unfold Chain(tail,end,limit); let again=tail.value; assert again == again; fold Chain(tail,end,limit);"),42);
    frontend_checks::checked(
        "twice-call.nera",
        &SOURCE.replace(
            "outer=observe(outer,end,n);",
            "outer=observe(outer,end,n); outer=observe(outer,end,n);",
        ),
        42,
    );
    frontend_checks::checked(
        "null-guard.nera",
        &SOURCE.replace("root == end", "root == null<Node>()"),
        42,
    );
}

fn fails(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-open.nera", source);
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = nera::analyze_function_cfg(&program, nera::VirFunctionId::new(1)).unwrap();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{source}\n{:?}",
        cfg.obligations()
            .iter()
            .filter(|o| !o.obligation().is_proven())
            .collect::<Vec<_>>()
    );
    assert!(
        !nera::verify_program(&program, Default::default())
            .is_ok_and(|r| r.is_memory_checked_core0())
    );
}

#[test]
fn unknown_or_wrong_constructor_guards_never_expose_head_authority() {
    use nera::ResourceObligationKind as K;
    // An equality guard now opens the empty constructor successfully, but
    // provides no endpoint authority for the following field read.
    fails(&SOURCE.replace("address != end", "address == end"), |k| {
        matches!(k, K::PermissionAvailable { .. })
    });
    fails(&SOURCE.replace("address != end", "limit == 0"), |k| {
        matches!(k, K::PredicateActionValid { .. })
    });
    fails(
        &SOURCE.replace(
            "        unfold Chain(tail,end,limit);",
            "        let forbidden=tail.value; unfold Chain(tail,end,limit);",
        ),
        |k| matches!(k, K::PermissionAvailable { .. }),
    );
}

#[test]
fn opened_head_cannot_be_changed_freed_moved_or_left_unsealed() {
    use nera::ResourceObligationKind as K;
    for (extra, kind) in [
        ("tail.value=0;", 0),
        ("tail.next=end;", 0),
        ("free(tail);", 1),
        ("let stolen=tail;", 2),
    ] {
        let source = SOURCE.replace(
            "        let value=tail.value;",
            &format!("        {extra} let value=tail.value;"),
        );
        match kind {
            0 => fails(&source, |k| matches!(k, K::PredicateActionValid { .. })),
            1 => fails(&source, |k| matches!(k, K::PermissionCanFree { .. })),
            _ => fails(&source, |k| matches!(k, K::PredicateCarrierMovable { .. })),
        }
    }
    fails(
        &SOURCE.replace("        fold Chain(tail,end,limit);", ""),
        |k| {
            matches!(
                k,
                K::PredicateCarrierMovable { .. }
                    | K::PredicateInterfaceValid { ensures: true, .. }
            )
        },
    );
}

#[test]
fn opaque_requests_do_not_export_witnesses_or_manufacture_a_concrete_input() {
    for replacement in [
        "unfold Chain(tail,end,limit) as(next);",
        "finish Chain(tail,end,limit);",
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text(
            "bad-source.nera",
            SOURCE.replace("unfold Chain(tail,end,limit);", replacement),
        ));
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message().contains("opaque"))
        );
    }
    let output = frontend_checks::accepted("mutated.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let action=unit.specs.predicate_actions_mut().iter_mut().find(|a|
        a.location.function()==nera::VirFunctionId::new(0) && matches!(&a.kind,
            nera::VirPredicateActionKind::Inductive(r) if matches!(r.kind,nera::InductivePredicateActionKind::Unfold{carrier:nera::InductivePredicateCarrier::Step{..},..}))).unwrap();
    let nera::VirPredicateActionKind::Inductive(r) = &mut action.kind else {
        panic!()
    };
    let head = r.head().unwrap();
    r.kind = nera::InductivePredicateActionKind::Unfold {
        carrier: nera::InductivePredicateCarrier::Opaque { head, tail: None },
        witnesses: vec![],
    };
    let mut malformed = unit.clone();
    let request = malformed
        .specs
        .predicate_actions_mut()
        .iter_mut()
        .find_map(|a| {
            let nera::VirPredicateActionKind::Inductive(r) = &mut a.kind else {
                return None;
            };
            match &mut r.kind {
                nera::InductivePredicateActionKind::Unfold {
                    carrier: nera::InductivePredicateCarrier::Opaque { .. },
                    witnesses,
                } => Some(witnesses),
                _ => None,
            }
        })
        .unwrap();
    request.push(None);
    assert!(
        malformed.validate().is_err(),
        "opaque views cannot inject witnesses"
    );
    let validated = unit.into_validated().unwrap();
    let report = nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&nera::VirFunctionId::new(0)]
            .cfg()
            .obligations()
            .iter()
            .any(|o| matches!(
                o.obligation().kind(),
                nera::ResourceObligationKind::PredicateActionValid { .. }
            ) && !o.obligation().is_proven())
    );
}

#[test]
fn opaque_head_actions_erase_without_changing_runtime_control_flow() {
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
    frontend_checks::checked("erased-open.nera", &ordinary, 42);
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

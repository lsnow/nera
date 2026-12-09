#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-tail.nera");
#[test]
fn independent_tail_is_wrapped_returned_and_the_original_chain_is_cleaned() {
    frontend_checks::checked("inductive-tail.nera", SOURCE, 42);
}

fn rejected(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-tail.nera", source);
    let program = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&program, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0(), "{source}");
    let cfg = report.functions()[&nera::VirFunctionId::new(1)].cfg();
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
fn independent_tail_can_be_returned_repeatedly_and_the_whole_package_called_again() {
    let start = SOURCE.find("        let scratch=").unwrap();
    let end = SOURCE.find("        fold Chain(tail,end,limit);").unwrap();
    let operation = &SOURCE[start..end];
    let source = SOURCE
        .replace(
            operation,
            &format!("{operation}{}", operation.replace("scratch", "again")),
        )
        .replace(
            "outer=detach_restore(outer,end,n);",
            "outer=detach_restore(outer,end,n); outer=detach_restore(outer,end,n);",
        );
    frontend_checks::checked("repeat-tail.nera", &source, 42);
}

#[test]
fn wrong_link_duplicate_tail_and_unreturned_parent_fail_resource_obligations() {
    use nera::ResourceObligationKind as K;
    rejected(
        &SOURCE.replace("scratch.next=next;", "scratch.next=end;"),
        |k| matches!(k, K::PredicateActionValid { .. }),
    );
    rejected(&SOURCE.replace("        unfold Chain(scratch,end,limit);",
        "        let duplicate=alloc<Node>(1); duplicate.value=0; duplicate.next=next; fold Chain(duplicate,end,limit); unfold Chain(duplicate,end,limit); free(duplicate); finish Chain(duplicate,end,limit);\n        unfold Chain(scratch,end,limit);"),
        |k| matches!(k,K::PredicateActionValid {..}));
    rejected(
        &SOURCE.replace("        fold Chain(tail,end,limit);", ""),
        |k| {
            matches!(
                k,
                K::PredicateInterfaceValid { ensures: true, .. }
                    | K::PredicateCarrierMovable { .. }
            )
        },
    );
    rejected(
        &SOURCE.replace("        let scratch=", "        free(tail); let scratch="),
        |k| matches!(k, K::PermissionCanFree { .. }),
    );
}

#[test]
fn wrong_tail_destination_is_independently_rejected_in_vir() {
    let output = frontend_checks::accepted("tail.nera", SOURCE);
    for self_alias in [false, true] {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let action=unit.specs.predicate_actions_mut().iter_mut().find(|a|
            a.location.function()==nera::VirFunctionId::new(1) && matches!(&a.kind,
                nera::VirPredicateActionKind::Inductive(r) if matches!(r.kind,
                    nera::InductivePredicateActionKind::Unfold {carrier:nera::InductivePredicateCarrier::Opaque {..},..}))).unwrap();
        let nera::VirPredicateActionKind::Inductive(request) = &mut action.kind else {
            panic!()
        };
        let nera::InductivePredicateActionKind::Unfold {
            carrier: nera::InductivePredicateCarrier::Opaque { tail, .. },
            ..
        } = &mut request.kind
        else {
            panic!()
        };
        *tail = if self_alias {
            Some(request.holder)
        } else {
            None
        };
        if self_alias {
            assert!(unit.validate().is_err());
        } else {
            let validated = unit.into_validated().unwrap();
            let report =
                nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
            assert!(!report.is_memory_checked_core0());
            assert!(
                report.functions()[&nera::VirFunctionId::new(1)]
                    .cfg()
                    .obligations()
                    .iter()
                    .any(|o| matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::PredicateActionValid { .. }
                    ) && !o.obligation().is_proven())
            );
        }
    }
}

#[test]
fn independent_tail_erases_without_a_runtime_owner_or_link_destructor() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Chain").next().unwrap(),
        &SOURCE[SOURCE.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|l| {
            !["fold ", "unfold ", "finish ", "requires "]
                .iter()
                .any(|p| l.trim_start().starts_with(p))
        })
        .collect::<Vec<_>>()
        .join("\n");
    // Erasure preserves execution, not the address-history precision supplied
    // by a verified unfold. Keep every runtime assert in the erased program.
    let checked = frontend_checks::accepted("tail.nera", SOURCE);
    let erased = frontend_checks::accepted("erased-tail.nera", &ordinary);
    let program = erased.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(42)]
    );
    nera::backend::X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(program.runtime())
        .unwrap();
    let left = &checked.vir().unwrap().as_unit().runtime;
    let right = &erased.vir().unwrap().as_unit().runtime;
    assert_eq!(left.abis, right.abis);
    assert_eq!(left.functions.len(), right.functions.len());
    for (a, b) in left.functions.iter().zip(&right.functions) {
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

#[test]
fn tail_transfer_also_handles_a_concretely_empty_child() {
    frontend_checks::checked(
        "empty-child.nera",
        &SOURCE
            .replace("let node=alloc<Node>", "let mut node=alloc<Node>")
            .replace(
                "    fold Chain(node,end,n);",
                "    fold Chain(node,end,n); node=detach_restore(node,end,n);",
            ),
        42,
    );
}

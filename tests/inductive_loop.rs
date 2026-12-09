#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-loop.nera");
#[test]
fn stable_opaque_owner_survives_entry_backedge_and_exit() {
    frontend_checks::checked("inductive-loop", SOURCE, 42);
}

#[test]
fn zero_one_and_many_iterations_preserve_both_empty_and_nonempty_inputs() {
    for count in [0, 1, 7] {
        let source = SOURCE
            .replace("i<3", &format!("i<{count}"))
            .replace("i<=3", &format!("i<={count}"));
        frontend_checks::checked("inductive-loop-count", &source, 42);
    }
}

#[test]
fn failed_restoration_or_scalar_preservation_cannot_publish_a_loop_summary() {
    for (source, invariant_edge) in [
        (SOURCE.replace("tail.value=value;", ""), None),
        (SOURCE.replace("tail.next=next;", ""), None),
        (
            SOURCE.replace("invariant i<=3;", "invariant i<=2;"),
            Some(true),
        ),
        // The loop is skipped at runtime, but its entry premise must still hold.
        (SOURCE.replace("let mut i=0;", "let mut i=4;"), Some(false)),
    ] {
        let out = frontend_checks::accepted("invalid-loop", &source);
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
                    && match (invariant_edge, o.obligation().kind()) {
                        (
                            Some(expected),
                            nera::ResourceObligationKind::LoopInvariantEstablished {
                                back_edge,
                                ..
                            },
                        ) => back_edge == expected,
                        (None, nera::ResourceObligationKind::PredicateActionValid { .. }) => true,
                        _ => false,
                    }),
            "wrong failure boundary for {invariant_edge:?}"
        );
    }
}

#[test]
fn missing_refold_and_unannotated_cycles_remain_rejected() {
    for source in [
        SOURCE.replace("fold Chain(tail,end,limit);", ""),
        SOURCE.replace("        invariant i<=3;", ""),
    ] {
        let out = nera::analyze(&nera::SourceFile::from_text("unsupported-loop", &source));
        assert_ne!(
            out.status(),
            nera::FrontendStatus::AcceptedProposal,
            "{:?}",
            out.issues()
        );
    }
}

#[test]
fn independent_vir_cannot_replace_a_backedge_refold_with_an_opening() {
    use nera::{InductivePredicateActionKind as K, VirPredicateActionKind as A};
    let out = frontend_checks::accepted("loop-vir", SOURCE);
    let mut unit = out.vir().unwrap().as_unit().clone();
    let boundary = unit.specs.loop_invariants()[0].boundary.clone().unwrap();
    let request = unit
        .specs
        .predicate_actions_mut()
        .iter_mut()
        .find_map(|a| {
            let A::Inductive(r) = &mut a.kind else {
                return None;
            };
            (a.location.function() == nera::VirFunctionId::new(1)
                && a.location
                    .block()
                    .is_some_and(|b| boundary.blocks.contains(&b))
                && matches!(r.kind, K::Fold { .. }))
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
    let unit = unit.into_validated().unwrap();
    let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&nera::VirFunctionId::new(1)]
            .cfg()
            .obligations()
            .iter()
            .any(|o| !o.obligation().is_proven()
                && matches!(
                    o.obligation().kind(),
                    nera::ResourceObligationKind::LoopResourcesPreserved { .. }
                ))
    );
}

#[test]
fn loop_proofs_erase_without_changing_runtime_control_flow_or_writes() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Chain").next().unwrap(),
        &SOURCE[SOURCE.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|line| {
            !["fold ", "unfold ", "finish ", "requires ", "invariant "]
                .iter()
                .any(|p| line.trim_start().starts_with(p))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("loop-proof", SOURCE);
    let erased = frontend_checks::accepted("loop-erased", &ordinary);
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
            // Proof-only scalar uses can keep an otherwise dead SSA argument.
            // Compare runtime operations and successor edges, not SSA numbering.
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

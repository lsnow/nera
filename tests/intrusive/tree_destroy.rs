//! Client shape is concrete; the consuming SCC has only immediate positions.
use super::{
    parent_tree::{DESTROY as SRC, destroy_path, destroy_reassembled, reverse_destroy},
    stream_tests::owners,
    *,
};
use VirInstruction as I;
use nera::verifier::summary::{Knowledge, SccOutcome};

fn check(src: &str, nodes: usize, width: usize, mask: usize) -> (usize, usize, u64) {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.frontend_issues(),
        v.diagnostics().and_then(|d| d.first())
    );
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let [main, _, drain] = u.runtime().functions else {
        panic!()
    };
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    for (&id, f) in report.functions() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.summary().audit_complete && f.cfg().all_obligations_proven());
        f.summary()
            .validate_structure(&u, id, Default::default())
            .unwrap();
    }
    let f = &report.functions()[&drain.id];
    let s = f.summary();
    let p = s.drain.as_ref().unwrap();
    let r = s.recursion.as_ref().unwrap();
    assert_eq!(r.outcome, SccOutcome::Closed);
    let cases = 1usize << width;
    assert!(r.final_recheck && r.body_analyses == 3 && r.peak_worlds == cases);
    assert!(s.inductive.is_none() && s.extraction.is_none());
    assert_eq!(p.fields.len(), width);
    assert_eq!(p.descents.len(), width);
    assert_eq!(s.call_uses.len(), width);
    assert!(matches!(&s.effects.may_free,Knowledge::Known(rs) if rs.len()==2));
    for step in &s.call_uses {
        assert_eq!(step.outcome, CallSummaryOutcome::Inductive);
        assert_eq!(step.observation.worlds.len(), cases);
    }
    let cfg = f.cfg();
    assert_eq!(cfg.returns().len(), cases);
    for (i, exit) in cfg.returns().iter().enumerate() {
        assert_eq!(p.orders[i].len(), i.count_ones() as usize);
        let state = exit.state();
        assert_eq!(state.allocations().len(), 1 + p.orders[i].len());
        assert!(state.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
    }
    let client = &report.functions()[&main.id];
    let [make, release] = client.summary().call_uses.as_slice() else {
        panic!()
    };
    let all = owners(make, true);
    assert_eq!(all.len(), nodes);
    assert_eq!(owners(release, false), all);
    assert_eq!(release.observation.worlds[0].return_evidence, mask);
    let [exit] = client.cfg().returns() else {
        panic!()
    };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    for id in all {
        let a = exit.state().allocation(id).unwrap();
        assert_eq!(
            (a.liveness(), a.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    }
    let run = interpret(u.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let mut observed = [0; 3];
    for e in run.trace().iter().filter(|e| e.function == drain.id) {
        let VirTracePoint::Instruction(i) = e.point else {
            continue;
        };
        let b = drain.blocks.iter().find(|b| b.id == e.block).unwrap();
        match b.instructions[i as usize].instruction {
            I::PermissionDetachAt { .. } => observed[0] += 1,
            I::Call { .. } => observed[1] += 1,
            I::Free { .. } => observed[2] += 1,
            _ => {}
        }
    }
    assert_eq!(observed, [nodes - 1, nodes - 1, nodes]);
    (
        cfg.obligations().len(),
        cfg.relation_queries().len(),
        cfg.block_visits(),
    )
}

#[test]
fn one_structural_induction_consumes_leaves_either_side_and_both_children() {
    assert!(!SRC.contains("attach_owner") && !SRC.contains("detach_owner"));
    let cost = check(SRC, 5, 2, 3);
    for (side, mask) in [("left", 1), ("right", 2)] {
        for depth in [0, 1, 4, 9, 13] {
            assert_eq!(
                check(
                    &destroy_path(&vec![side; depth]),
                    depth + 1,
                    2,
                    if depth == 0 { 0 } else { mask }
                ),
                cost
            );
        }
    }
    assert_eq!(check(&reverse_destroy(), 5, 2, 3), cost);
}

#[test]
fn fields_choose_positions_independently_of_order_layout_and_arity() {
    let src = SRC
        .replace(
            "Tree(l,end,root);\n        Tree(r,end,root);",
            "Tree(r,end,root); Tree(l,end,root);",
        )
        .replace(
            "key:u64, parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>,",
            "right:ptr<Node>, left:ptr<Node>, key:u64, parent:ptr<Node>,",
        )
        .replace("Tree", "Branch")
        .replace("destroy", "dispose")
        .replace("left", "small")
        .replace("right", "large");
    check(&src, 5, 2, 3);
    let mut third = SRC
        .replace("right:ptr<Node>,", "right:ptr<Node>, extra:ptr<Node>,")
        .replace("exists r:", "exists e:ptr<Node>=root.extra; exists r:")
        .replace("Tree(r,end,root);", "Tree(r,end,root); Tree(e,end,root);")
        .replace(
            "free(root);",
            "let last=root.extra; if last!=nil { let done=destroy(last); } free(root);",
        );
    for id in ["root", "a", "b", "c", "d"] {
        third = third.replace(
            &format!("    {id}.key="),
            &format!("    {id}.extra=nil; {id}.key="),
        );
    }
    check(
        &third
            .replace("root.extra=nil;", "root.extra=r;")
            .replace("root.right=r;", "root.right=nil;"),
        5,
        3,
        5,
    );
}

#[test]
fn post_transfer_reader_and_both_releases_use_the_new_packages_and_old_storage() {
    let src = destroy_reassembled();
    let v = preview(&src);
    assert!(
        v.is_checked(),
        "{:?}",
        v.diagnostics().and_then(|d| d.first())
    );
    let r = v.verification().unwrap();
    let f = &r.functions()[&VirFunctionId::new(0)];
    let [first, second, read, short, whole] = f.summary().call_uses.as_slice() else {
        panic!()
    };
    let a = owners(first, true);
    let b = owners(second, true);
    assert_eq!(owners(short, false), [a[0], a[3]]);
    let joined = [b[0], b[1], b[2], b[3], a[1], a[2]];
    assert_eq!(owners(read, false), joined);
    assert_eq!(owners(whole, false), joined);
    let exit = f.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    assert_eq!(exit.allocations().len(), 8);
    assert!(
        exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    assert_eq!(run(v.validated_unit().unwrap()), 42);
}

#[test]
fn reassembled_path_observes_the_transferred_grandchild_before_destruction() {
    // Keys only choose the path: 1 < 42, 60 > 42, 2 < 42. The fourth
    // observation is the original leaf under the moved subtree.
    let src = destroy_reassembled().replace("right.key=3;", "right.key=60;");
    let v = preview(&src);
    assert!(v.is_checked());
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let [_, _, walk, _] = u.runtime().functions else {
        panic!()
    };
    let execution = interpret(u.runtime()).unwrap();
    let views = execution
        .trace()
        .iter()
        .filter(|e| {
            let VirTracePoint::Instruction(i) = e.point else {
                return false;
            };
            e.function == walk.id
                && walk
                    .blocks
                    .iter()
                    .find(|b| b.id == e.block)
                    .is_some_and(|b| {
                        matches!(
                            b.instructions[i as usize].instruction,
                            I::LoanBeginChecked { .. }
                        )
                    })
        })
        .count();
    assert_eq!(views, 4);
    assert_eq!(execution.values(), [VirRuntimeValue::U64(42)]);
}

#[test]
fn a_loan_on_one_child_blocks_the_entire_consuming_call() {
    let src = SRC.replace(
        "let value=destroy(first);",
        "let a=first.left; let view=&*a; let value=destroy(first); assert view.key==10;",
    );
    let v = preview(&src);
    let r = v.verification().unwrap();
    let at = src.rfind("first").unwrap();
    assert!(r.diagnostics().iter().any(|d| {
        d.source_span().start() == at && d.status() == Unknown
            && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), K::PredicateCarrierMovable { .. }))
    }));
    let s = r.functions()[&VirFunctionId::new(0)].summary();
    assert_eq!(s.call_uses[1].outcome, CallSummaryOutcome::Preconditions);
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let e = interpret(u.runtime()).unwrap_err();
    assert_eq!(e.source_span().start(), at);
    assert!(matches!(
        e.kind(),
        VirExecutionErrorKind::LoanAccessConflict { .. }
    ));
}

#[test]
fn no_missing_child_repeated_descent_or_double_free_can_close_the_scc() {
    for (old, new) in [
        ("if high!=nil { let right_done=destroy(high); }", ""),
        ("if low!=nil { let left_done=destroy(low); }", ""),
        ("let high=root.right;", "let high=root.left;"),
        ("free(root);", "free(root);free(root);"),
    ] {
        let src = SRC.replace(old, new);
        let v = preview(&src);
        let r = v.verification().unwrap();
        let s = r.functions()[&VirFunctionId::new(2)].summary();
        assert!(s.drain.is_none() && s.state != SummaryState::Closed);
        assert_eq!(
            r.functions()[&VirFunctionId::new(0)].summary().call_uses[1].outcome,
            CallSummaryOutcome::NotClosed
        );
        assert!(r.diagnostics().iter().any(|d| {
            d.status()==Unknown && d.source_span().start()==src.find("destroy(first)").unwrap()
                && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CallContractAvailable{..}))
        }));
        let u = v.validated_unit().unwrap().resolve().unwrap();
        let e = interpret(u.runtime()).unwrap_err();
        assert_eq!(e.source_span().start(), src.rfind("free(root)").unwrap());
        if old == "free(root);" {
            assert!(matches!(
                e.kind(),
                VirExecutionErrorKind::PermissionAlreadyConsumed(_)
            ));
        } else {
            assert!(matches!(
                e.kind(),
                VirExecutionErrorKind::AllocationContainsResourcePayload { .. }
            ));
        }
    }
    for (old, new, site) in [
        ("let high=root.right;", "let high=root.parent;", "high);"),
        ("destroy(high)", "destroy(low)", "low);"),
        ("free(root);", "", "return 42;"),
    ] {
        let src = SRC.replace(old, new);
        let v = preview(&src);
        assert!(v.validated_unit().is_none());
        let msg = if old == "free(root);" {
            "recursive disposal requires explicit release of the parent"
        } else {
            "direct call argument type does not match the callee signature"
        };
        assert!(
            v.frontend_issues().iter().any(|i| {
                let d = i.diagnostic();
                d.primary_span().unwrap().start() == src.rfind(site).unwrap() && d.message() == msg
            }),
            "{:?}",
            v.frontend_issues()
        );
    }
}

#[test]
fn the_runtime_leaf_does_not_excuse_omitting_an_unobserved_subtree() {
    let src = destroy_path(&[]).replace("if high!=nil { let right_done=destroy(high); }", "");
    let v = preview(&src);
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    let report = v.verification().unwrap();
    assert!(
        report.functions()[&VirFunctionId::new(2)]
            .summary()
            .drain
            .is_none()
    );
    assert_eq!(
        report.functions()[&VirFunctionId::new(0)]
            .summary()
            .call_uses[1]
            .outcome,
        CallSummaryOutcome::NotClosed
    );
    assert!(report.diagnostics().iter().any(|d| {
        d.source_span().start()==src.find("destroy(first)").unwrap() && d.status()==Unknown
            && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CallContractAvailable{..}))
    }));
}

#[test]
fn branch_evidence_and_permissions_are_not_exchangeable() {
    let v = preview(SRC);
    let mut raw = v.validated_unit().unwrap().as_unit().clone();
    let op = raw.runtime.functions[2]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.instructions)
        .find(|i| matches!(i.instruction, I::PermissionDetachAt { .. }))
        .unwrap();
    let I::PermissionDetachAt { field, .. } = &mut op.instruction else {
        panic!()
    };
    assert_eq!(*field, 2);
    *field = 3;
    let bad = raw.into_validated().unwrap();
    let unit = bad.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    let at = SRC.find("low);").unwrap();
    assert!(report.diagnostics().iter().any(|d| {
        d.source_span().start()==at && d.status()==Unknown
            && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))
    }));
    let e = interpret(unit.runtime()).unwrap_err();
    assert_eq!(e.source_span().start(), at);
    assert!(matches!(
        e.kind(),
        VirExecutionErrorKind::PermissionMismatch { .. }
    ));
    for suffix in ["let again=destroy(first);", "assert value==42;"] {
        let src = SRC.replace("return value;", &format!("{suffix}return value;"));
        let v = preview(&src);
        assert!(v.diagnostics().unwrap().iter().any(|d| match d.check() {
            DiagnosticCheck::Resource(o) => match o.kind() {
                K::CheckTrue { .. } =>
                    d.status() == Unknown && d.source_span().start() == src.find("assert").unwrap(),
                K::PermissionAvailable { .. } =>
                    d.status() == Refuted && d.source_span().start() == src.rfind("first").unwrap(),
                _ => false,
            },
            _ => false,
        }));
    }
}

#[test]
fn every_constructor_and_the_frozen_recheck_are_mandatory() {
    let v = preview(SRC);
    let u = v.validated_unit().unwrap().resolve().unwrap();
    for limit in 0..5 {
        let mut cfg = CfgAnalysisConfig::default();
        match limit {
            0 => cfg.summary_limits.max_worlds = 3,
            1 => cfg.summary_limits.max_body_analyses = 2,
            2 => cfg.summary_limits.max_candidate_bytes = 1,
            3 => cfg.max_guarded_cases_per_block = 3,
            _ => cfg.max_summary_evidence = 1,
        }
        let r = verify_program(&u, cfg).unwrap();
        let s = r.functions()[&VirFunctionId::new(2)].summary();
        assert!(
            !r.is_memory_checked_core0() && s.state != SummaryState::Closed && s.drain.is_none(),
            "{limit}"
        );
        assert!(s.recursion.as_ref().unwrap().final_candidates.is_empty());
    }
}

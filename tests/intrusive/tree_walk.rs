//! Two real back edges, one symbolic path cut. The reader is verified
//! independently of the shape/keys that the entry point happens to supply.
use super::{
    parent_tree::{WALK as SRC, walk_path},
    stream_tests::owners,
    *,
};
use VirInstruction as I;

fn check(src: &str, nodes: usize, views: usize) -> (usize, usize, usize) {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?} {:?}",
        v.outcome(),
        v.frontend_issues(),
        v.diagnostics().and_then(|d| d.first())
    );
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let [main, _, reader] = u.runtime().functions else {
        panic!()
    };
    for f in report.functions().values() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.summary().audit_complete && f.cfg().all_obligations_proven());
    }
    let client = &report.functions()[&main.id];
    let (make, calls) = client.summary().call_uses.split_first().unwrap();
    let all = owners(make, true);
    assert_eq!(all.len(), nodes);
    assert!(!calls.is_empty());
    for call in calls {
        assert_eq!(owners(call, false), all);
        assert!(call.observation.worlds.iter().all(|w| w.results.len() == 2));
    }
    let [exit] = client.cfg().returns() else {
        panic!()
    };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    assert_eq!(exit.state().allocations().len(), nodes);
    for id in all {
        let a = exit.state().allocation(id).unwrap();
        assert_eq!(
            (a.liveness(), a.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    }
    let f = &report.functions()[&reader.id];
    assert!(f.summary().inductive.as_ref().unwrap().branching);
    let cfg = f.cfg();
    assert!(cfg.closure_audited());
    assert_eq!(
        cfg.obligations()
            .iter()
            .filter(|o| matches!(
                o.obligation().kind(),
                K::LoopInvariantEstablished {
                    back_edge: true,
                    ..
                }
            ))
            .count(),
        2
    );
    assert_eq!(
        cfg.obligations()
            .iter()
            .filter(|o| matches!(o.obligation().kind(), K::LoopResourcesPreserved { .. }))
            .count(),
        2
    );
    assert_eq!(cfg.returns().len(), 3);
    for exit in cfg.returns() {
        let [AbstractValue::Pointer(p), AbstractValue::Permission(token)] = exit.values() else {
            panic!()
        };
        assert_eq!(p.provenance(), token.provenance());
        assert!(matches!(
            p.provenance(),
            AbstractProvenance::Known(AbstractAllocationId::External(_))
        ));
        assert_eq!(exit.state().allocations().len(), 1);
        assert_eq!(exit.state().predicate_instance_count(), 0);
        assert!(
            exit.state()
                .loans()
                .values()
                .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
        );
    }
    let run = interpret(u.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let mut observed = [0; 2];
    for e in run.trace().iter().filter(|e| e.function == reader.id) {
        let VirTracePoint::Instruction(i) = e.point else {
            continue;
        };
        let b = reader.blocks.iter().find(|b| b.id == e.block).unwrap();
        match b.instructions[i as usize].instruction {
            I::LoanBeginChecked { effect, .. } => {
                assert_eq!(effect.kind, VirLoanKind::Shared);
                observed[0] += 1;
            }
            I::LoanEnd { .. } => observed[1] += 1,
            I::Free { .. }
            | I::PermissionDetachAt { .. }
            | I::PermissionAttachAt { .. }
            | I::Write { .. }
            | I::Store { .. } => panic!(),
            _ => {}
        }
    }
    assert_eq!(observed, [views, views]);
    (
        cfg.obligations().len(),
        cfg.relation_queries().len(),
        cfg.block_visits() as usize,
    )
}

#[test]
fn the_same_cut_handles_either_child_and_both_early_returns_without_a_height_bound() {
    let cost = check(SRC, 5, 7);
    for (s, n) in [
        (SRC.replace("42,8", "60,8").replace("11,8", "70,8"), 3),
        (SRC.replace("42,8", "42,0").replace("11,8", "11,0"), 0),
        (SRC.replace("42,8", "42,1").replace("11,8", "11,2"), 3),
        (SRC.replace("11,8", "99,8"), 5),
    ] {
        assert_eq!(check(&s, 5, n), cost);
    }
    for n in [0, 1, 4, 9, 13] {
        for (side, key) in [("left", 1), ("right", 99)] {
            assert_eq!(check(&walk_path(&vec![side; n], key), n + 1, n + 1), cost);
        }
    }
}

#[test]
fn positions_not_names_layout_or_order_select_the_real_descent() {
    let reordered = SRC
        .replace(
            "Tree(l,end,root);\n        Tree(r,end,root);",
            "Tree(r,end,root);\n        Tree(l,end,root);",
        )
        .replace("as (left,right)", "as (right,left)")
        .replace("as (_,middle)", "as (middle,_)")
        .replace("as (leaf,_)", "as (_,leaf)")
        .replace(
            "key:u64, parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>,",
            "right:ptr<Node>, left:ptr<Node>, key:u64, parent:ptr<Node>,",
        )
        .replace("Tree", "Family")
        .replace("walk", "visit")
        .replace("left", "small")
        .replace("right", "large");
    check(&reordered, 5, 7);
    let mut third = SRC
        .replace("right:ptr<Node>,", "right:ptr<Node>, extra:ptr<Node>,")
        .replace("exists r:", "exists e:ptr<Node>=root.extra; exists r:")
        .replace("Tree(r,end,root);", "Tree(r,end,root); Tree(e,end,root);")
        .replace("view.right;", "view.extra;");
    for id in ["root", "a", "b", "c", "d"] {
        third = third.replace(
            &format!("    {id}.key="),
            &format!("    {id}.extra=nil; {id}.key="),
        );
    }
    for pair in ["left,right", "_,middle", "leaf,_"] {
        third = third.replace(&format!("as ({pair})"), &format!("as ({pair},_)"));
    }
    check(&third, 5, 4);
}

#[test]
fn neither_a_backlink_an_unrelated_address_nor_a_skipped_step_can_close_an_edge() {
    let inv = "invariant seen<=limit;";
    for (old, new, site) in [
        ("cursor=low;", "cursor=cursor;", inv),
        ("cursor=high;", "cursor=end;", inv),
        ("let high=view.right;", "let high=view.parent;", inv),
        ("prior=cursor;", "prior=low;", inv),
        ("seen=seen+1;", "seen=seen+2;", inv),
        (
            "view.parent==prior",
            "view.parent==end",
            "assert view.parent",
        ),
        ("while cursor!=end", "while cursor!=before", "&*cursor"),
    ] {
        let s = SRC.replace(old, new);
        let v = preview(&s);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved, "{new}");
        assert!(
            v.diagnostics().unwrap().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == s.find(site).unwrap()
                    && if site == "&*cursor" {
                        d.status() == Refuted && matches!(o.kind(), K::PermissionAvailable { .. })
                    } else {
                        d.status() == Unknown
                            && match old {
                                "seen=seen+1;" => matches!(
                                    o.kind(),
                                    K::LoopInvariantEstablished {
                                        back_edge: true,
                                        ..
                                    }
                                ),
                                "view.parent==prior" => matches!(o.kind(), K::CheckTrue { .. }),
                                _ => matches!(o.kind(), K::LoopResourcesPreserved { .. }),
                            }
                    }
            }),
            "{new} {:?}",
            v.diagnostics().unwrap().first()
        );
    }
}

#[test]
fn the_unobserved_hit_and_absent_sibling_are_not_assumptions() {
    for (condition, status) in [
        ("false", Refuted),
        ("low==high", Unknown),
        ("low!=high", Unknown),
    ] {
        let s = SRC.replace("42,8", "11,8").replace(
            "if value==key { return root; }",
            &format!("if value==key {{ assert {condition}; return root; }}"),
        );
        let v = preview(&s);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==s.find(&format!("assert {condition}")).unwrap() && d.status()==status && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
        assert_eq!(run(v.validated_unit().unwrap()), 42);
    }
}

#[test]
fn reader_requires_shared_views_and_the_real_end_and_predecessor() {
    let s = SRC.replace("=&*cursor;", "=&mut *cursor;");
    let v = preview(&s);
    assert!(v.validated_unit().is_none());
    assert!(
        v.frontend_issues()
            .iter()
            .any(|i| i.diagnostic().primary_span().unwrap().start()
                == s.find("&mut *cursor").unwrap()
                && i.diagnostic().message().contains("requires a shared view"))
    );
    for args in ["nil,alien", "alien,nil"] {
        let s = SRC
            .replace(
                "let original=make();",
                "let original=make(); let alien=original.left;",
            )
            .replace("walk(original,nil,nil", &format!("walk(original,{args}"));
        let v = preview(&s);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
        let report = v.verification().unwrap();
        assert!(report.diagnostics().iter().any(|d|d.status()==Unknown && d.source_span().start()==s.find("walk(original").unwrap() && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{..}))));
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::Preconditions)
        );
    }
}

//! Inference can select operands, never discharge the resulting obligations.
use super::*;
use VirInstruction as I;
use fixture::inferred_drain as inferred;
use segment_drain::SOURCE;
const LOCAL: &str = include_str!("../../spec/cases/verify/intrusive-compose.nera");

#[test]
fn no_raw_fallback_for_wrong_field_guard_or_tail_argument() {
    let src = inferred(SOURCE);
    for (old, new, operand) in [
        ("let saved=root.next;", "let saved=root.prev;", "saved"),
        ("if saved!=end", "if saved==end", "saved"),
        ("destroy(saved,end", "destroy(address,end", "address"),
        ("let saved=", "let mut saved=", "saved"),
        ("free(root);", "", "saved"),
    ] {
        let bad = src.replacen(old, new, 1);
        let v = preview(&bad);
        let [issue] = v.frontend_issues() else {
            panic!("{new}: {:?}", v.outcome())
        };
        assert_eq!(
            issue.diagnostic().message(),
            "direct call argument type does not match the callee signature"
        );
        assert_eq!(
            issue.diagnostic().primary_span().unwrap().start(),
            bad.find(&format!("return destroy({operand},")).unwrap() + "return destroy(".len()
        );
        assert!(v.validated_unit().is_none());
    }
}

#[test]
fn inferred_deliveries_check_the_real_chain_cut_and_spent_aliases() {
    let src = inferred(SOURCE);
    for (old, new, site, status) in [
        (
            "first.next=b",
            "first.next=c",
            "fold Segment(first",
            Unknown,
        ),
        (
            "middle.prev=a",
            "middle.prev=end",
            "fold Segment(middle",
            Unknown,
        ),
        (
            "destroy(saved,end,address",
            "destroy(saved,end,before",
            "return destroy(saved",
            Unknown,
        ),
        (
            "return destroy(first,end,end,c);",
            "let answer=destroy(first,end,end,c); free(last); return answer;",
            "free(last)",
            Refuted,
        ),
    ] {
        let bad = src.replace(old, new);
        let v = preview(&bad);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved, "{new}");
        assert!(
            v.diagnostics()
                .unwrap()
                .iter()
                .any(|d| d.source_span().start() == bad.find(site).unwrap()
                    && d.status() == status
                    && matches!(d.check(),DiagnosticCheck::Resource(o) if match o.kind(){
                        K::PredicateActionValid{..}=>site.starts_with("fold"),
                        K::PredicateInterfaceValid{ensures:false,..}=>site.starts_with("return"),
                        K::PermissionAvailable{..}=>site.starts_with("free"),
                        _=>false,
                    })),
            "{new}"
        );
    }
}

#[test]
fn local_nested_delivery_selects_declared_fields_and_reuses_only_recovered_ssa() {
    let renamed = LOCAL
        .replace(
            "parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>",
            "right:ptr<Node>, parent:ptr<Node>, left:ptr<Node>",
        )
        .replace("Tree", "Hierarchy")
        .replace("parent", "up")
        .replace("left", "low")
        .replace("right", "high");
    let triple = LOCAL
        .replace("right:ptr<Node>,", "right:ptr<Node>, extra:ptr<Node>,")
        .replace(
            "Tree(r,end,root);",
            "Tree(r,end,root); Tree(root.extra,end,root);",
        )
        .replace(
            "outer.parent=nil;",
            "outer.extra=nil; head.extra=nil; left.extra=nil; right.extra=nil; outer.parent=nil;",
        )
        .replace("head.left=a;", "head.left=nil; head.extra=a;")
        .replace("head.left=b;", "head.extra=nil; head.left=b;");
    for (src, fields) in [
        (LOCAL, [1, 2, 1, 2]),
        (renamed.as_str(), [2, 0, 2, 0]),
        (triple.as_str(), [2, 3, 1, 2]),
    ] {
        let v = preview(src);
        assert!(
            v.is_checked(),
            "{:?} {:?}",
            v.outcome(),
            v.frontend_issues()
        );
        let unit = v.validated_unit().unwrap();
        assert_eq!(run(unit), 42);
        let f = &unit.as_unit().runtime.functions[0];
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        let function = &report.functions()[&f.id];
        assert_eq!(function.summary().state, SummaryState::Closed);
        let state = function.cfg().returns()[0].state();
        assert_eq!(
            (state.predicate_instance_count(), state.allocations().len()),
            (0, 4)
        );
        assert!(state.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
        let mut put = Vec::new();
        let mut take = Vec::new();
        for op in &f.blocks[0].instructions {
            match op.instruction {
                I::PermissionAttachAt {
                    parent,
                    field,
                    child,
                } => put.push((parent, field, child)),
                I::PermissionDetachAt {
                    parent,
                    field,
                    result,
                    ..
                } => take.push((parent, field, result.id)),
                I::PermissionAttach { .. } | I::PermissionDetach { .. } => panic!("mixed slots"),
                _ => {}
            }
        }
        assert_eq!(put.iter().map(|p| p.1).collect::<Vec<_>>(), fields);
        assert_eq!(take.iter().map(|p| p.1).collect::<Vec<_>>(), fields);
        assert!(put.iter().chain(&take).all(|p| p.0 == put[0].0));
        let next = if src == triple { [0, 1] } else { [1, 0] };
        for i in 0..2 {
            assert_ne!(put[i].2, take[i].2);
            assert_eq!(put[2 + i].2, take[next[i]].2);
        }
    }
}

#[test]
fn a_generated_move_is_not_authorized_by_its_source_or_by_allocation_identity() {
    let v = preview(LOCAL);
    let mut raw = v.validated_unit().unwrap().as_unit().clone();
    let mut puts = raw.runtime.functions[0].blocks[0]
        .instructions
        .iter_mut()
        .filter(|op| matches!(op.instruction, I::PermissionAttachAt { .. }));
    // Same right child, same physical allocation, spent before the first
    // opening. The second parent construction needs the recovered SSA.
    let I::PermissionAttachAt { child: old, .. } = puts.nth(1).unwrap().instruction else {
        panic!()
    };
    let op = puts.next().unwrap();
    let at = op.source_span;
    assert_eq!(at.start(), LOCAL.rfind("    fold Tree(outer").unwrap() + 4);
    let I::PermissionAttachAt { child, .. } = &mut op.instruction else {
        panic!()
    };
    assert_ne!(*child, old);
    *child = old;
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    let f = &report.functions()[&unit.runtime().functions[0].id];
    assert!(
        f.cfg()
            .obligations()
            .iter()
            .any(|o| o.obligation().source_span() == at
                && o.obligation().status() == Unknown
                && matches!(o.obligation().kind(), K::PredicateCarrierMovable { .. }))
    );
    let error = interpret(unit.runtime()).unwrap_err();
    assert_eq!(error.source_span(), at);
    assert_eq!(
        error.kind(),
        &VirExecutionErrorKind::PermissionAlreadyConsumed(old)
    );
}

#[test]
fn no_transport_for_local_root_or_for_a_nonowning_backlink() {
    let src = LOCAL.replace(
        "    fold Tree(outer,nil,nil);\n    unfold Tree(outer,nil,nil);\n",
        "",
    );
    let v = preview(&src);
    assert!(v.is_checked());
    let unit = v.validated_unit().unwrap();
    assert!(
        !unit.as_unit().runtime.functions[0].blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(
                i.instruction,
                I::PermissionAttachAt { .. } | I::PermissionDetachAt { .. }
            ))
    );
    assert_eq!(run(unit), 42);
}

#[test]
fn no_base_by_default_no_borrow_from_address_and_no_inferred_release() {
    for (old, new, site) in [
        ("left.parent=h", "left.parent=o", "fold Tree(left,nil,h)"),
        ("head.right=a", "head.right=b", "fold Tree(head,nil,o)"),
        (
            "head.right=a",
            "let alias=a; head.right=alias",
            "fold Tree(head,nil,o)",
        ),
        (
            "unfold Tree(outer,nil,nil);",
            "free(left); unfold Tree(outer,nil,nil);",
            "free(left)",
        ),
    ] {
        let bad = LOCAL.replacen(old, new, 1);
        let v = preview(&bad);
        let at = if site.starts_with("free") {
            bad.find(site)
        } else {
            bad.rfind(&format!("    {site}")).map(|n| n + 4)
        }
        .unwrap();
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved, "{new}");
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==at && matches!(d.check(),DiagnosticCheck::Resource(o) if match o.kind(){
            K::PredicateActionValid{..}=>d.status()==Unknown && site.starts_with("fold"),
            K::PermissionAvailable{..}=>d.status()==Refuted && site.starts_with("free"),
            _=>false,
        })),"{new}");
    }
    let unpaid = LOCAL.replace("free(right);", "");
    let v = preview(&unpaid);
    let [issue] = v.frontend_issues() else {
        panic!()
    };
    assert_eq!(
        issue.diagnostic().message(),
        "local composition requires explicit release of every allocation"
    );
    assert_eq!(
        issue.diagnostic().primary_span().unwrap().start(),
        unpaid.find("return 42;").unwrap()
    );
}

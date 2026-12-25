//! A real call returns just one owner. Hidden positions must be mapped
//! from the private substitution and recovered from the selected root.
use super::{
    parent_tree::{FACTORY as SRC, factory_path},
    stream_tests::owners,
    *,
};
use VirInstruction as I;
use std::collections::BTreeSet;

fn check(src: &str, calls: usize, n: usize, width: usize) {
    assert!(!src.contains("attach_owner") && !src.contains("detach_owner"));
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?} {:?}",
        v.outcome(),
        v.frontend_issues(),
        v.diagnostics().and_then(|d| d.first())
    );
    let vir = v.validated_unit().unwrap();
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(report.functions().len(), 2);
    for f in report.functions().values() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.cfg().all_obligations_proven() && f.summary().audit_complete);
    }
    let [entry, make] = vir.as_unit().runtime.functions.as_slice() else {
        panic!()
    };
    assert!(matches!(
        make.signature.results.as_slice(),
        [VirType::Pointer { .. }, VirType::Permission]
    ));
    assert_eq!(
        make.blocks[0]
            .instructions
            .iter()
            .filter(|op| matches!(op.instruction, I::PermissionAttachAt { .. }))
            .count(),
        n - 1
    );
    assert!(!entry.blocks[0].instructions.iter().any(|op| matches!(
        op.instruction,
        I::Allocate { .. } | I::PermissionAttach { .. } | I::PermissionDetach { .. }
    )));
    let f = &report.functions()[&entry.id];
    assert_eq!(f.summary().call_uses.len(), calls);
    let mut all = BTreeSet::new();
    for call in &f.summary().call_uses {
        let ids = owners(call, true);
        assert_eq!(ids.len(), n);
        let [world] = call.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(world.exit_links.len(), n * (width + 1));
        assert_eq!(world.results.len(), 2);
        for (resource, id) in ids.into_iter().enumerate() {
            assert_eq!(
                id,
                AbstractAllocationId::SummaryInstance {
                    call_site: call.observation.instance_site,
                    resource: resource as u32
                }
            );
            assert!(all.insert(id));
        }
    }
    let [exit] = f.cfg().returns() else { panic!() };
    let state = exit.state();
    assert_eq!(state.predicate_instance_count(), 0);
    assert_eq!(state.allocations().len(), all.len());
    for id in all {
        let a = state.allocation(id).unwrap();
        assert_eq!(a.liveness(), LivenessState::Dead);
        assert_eq!(a.ownership(), OwnershipState::Unowned);
    }
    assert_eq!(run(vir), 42);
}

#[test]
fn two_fresh_forests_survive_reassembly_and_keep_each_physical_owner() {
    check(SRC, 2, 4, 2);
    let reordered = SRC
        .replace(
            "key:u64, parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>,",
            "right:ptr<Node>, key:u64, left:ptr<Node>, parent:ptr<Node>,",
        )
        .replace("left", "low")
        .replace("right", "high")
        .replace("Tree", "Family")
        .replace("make", "build");
    check(&reordered, 2, 4, 2);
    let mut third = SRC
        .replace("right:ptr<Node>,", "right:ptr<Node>, extra:ptr<Node>,")
        .replace("exists r:", "exists e:ptr<Node>=root.extra; exists r:")
        .replace("Tree(r,end,root);", "Tree(r,end,root); Tree(e,end,root);");
    for id in ["root", "left", "right", "leaf"] {
        third = third.replace(&format!("{id}.key="), &format!("{id}.extra=nil; {id}.key="));
    }
    for pair in ["branch,sibling", "_,leaf", "other,kept", "_,last"] {
        third = third.replace(&format!("as ({pair})"), &format!("as ({pair},_)"));
    }
    check(&third, 2, 4, 3);
    let reordered = third
        .replace(
            "Tree(r,end,root); Tree(e,end,root);",
            "Tree(e,end,root); Tree(r,end,root);",
        )
        .replace("as (branch,sibling,_)", "as (branch,_,sibling)")
        .replace("as (other,kept,_)", "as (other,_,kept)")
        .replace("as (_,leaf,_)", "as (_,_,leaf)")
        .replace("as (_,last,_)", "as (_,_,last)");
    check(&reordered, 2, 4, 3);
}

#[test]
fn caller_opens_a_leaf_left_right_and_deeper_results_without_private_locals() {
    for edges in [
        &[][..],
        &["left"],
        &["right"],
        &["left", "right", "right", "left"],
        &["right", "right", "left", "left", "right", "left"],
    ] {
        check(&factory_path(edges), 1, edges.len() + 1, 2);
    }
}

#[test]
fn an_empty_position_is_a_proof_request_not_discard_or_null_authority() {
    let src = factory_path(&["right"]);
    let at = src.find("unfold Tree(n0").unwrap();
    for (replacement, take) in [("(n1,_)", true), ("(_,_)", false)] {
        let mut bad = src.replace("(_,n1)", replacement);
        if !take {
            bad = bad
                .replace("unfold Tree(n1,nil,p0);", "")
                .replace("free(n1);", "");
        }
        let v = preview(&bad);
        assert_eq!(
            v.outcome(),
            verification::PreviewOutcome::Unproved,
            "{:?}",
            v.frontend_issues()
        );
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if match o.kind(){K::PredicateCarrierMovable{..}=>take,K::PredicateActionValid{..}=>!take,_=>false})),"{:?}",v.diagnostics().unwrap().first());
        let error =
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime()).unwrap_err();
        if take {
            assert_eq!(error.source_span().start(), at);
            assert!(matches!(
                error.kind(),
                VirExecutionErrorKind::PermissionAttachmentMissing { .. }
            ));
        } else {
            assert_eq!(error.source_span().start(), bad.find("free(n0)").unwrap());
            assert!(matches!(
                error.kind(),
                VirExecutionErrorKind::AllocationContainsResourcePayload { .. }
            ));
        }
    }
}

#[test]
fn imported_positions_require_the_exact_parent_binding_and_backlink() {
    for (old, new, site) in [
        (
            "Tree(branch,nil,h)",
            "Tree(branch,nil,nil)",
            "unfold Tree(branch,nil,nil)",
        ),
        (
            "moving.parent=k;",
            "moving.parent=nil;",
            "fold Tree(moving,nil,k)",
        ),
        (
            "left.parent=a;",
            "left.parent=nil;",
            "fold Tree(left,nil,a)",
        ),
        ("left.left=nil;", "left.left=c;", "fold Tree(left,nil,a)"),
    ] {
        let bad = SRC.replace(old, new);
        let v = preview(&bad);
        assert_eq!(
            v.outcome(),
            verification::PreviewOutcome::Unproved,
            "{old} {:?}",
            v.frontend_issues()
        );
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==bad.find(site).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))),"{old} {:?}",v.diagnostics().unwrap().first());
    }
    let local = SRC.replace(
        "unfold Tree(joined,nil,nil);",
        "unfold Tree(joined,nil,nil) as (_,_);",
    );
    let v = preview(&local);
    let [issue] = v.frontend_issues() else {
        panic!()
    };
    assert_eq!(
        issue.diagnostic().primary_span().unwrap().start(),
        local.find("unfold Tree(joined").unwrap()
    );
    assert!(v.validated_unit().is_none());
    let orphan = SRC.replace("root.right=c;", "root.right=b;");
    let v = preview(&orphan);
    let [issue] = v.frontend_issues() else {
        panic!()
    };
    assert_eq!(
        issue.diagnostic().primary_span().unwrap().start(),
        orphan.find("return root;").unwrap()
    );
    assert!(v.validated_unit().is_none());
    for pair in ["branch,branch", "other", "first,sibling", "nil,sibling"] {
        let bad = SRC.replace("as (branch,sibling)", &format!("as ({pair})"));
        let v = preview(&bad);
        let [issue] = v.frontend_issues() else {
            panic!()
        };
        assert_eq!(
            issue.diagnostic().primary_span().unwrap().start(),
            bad.find("unfold Tree(first").unwrap()
        );
        assert!(v.validated_unit().is_none());
    }
}

#[test]
fn a_locally_consistent_backlink_is_not_a_valid_root_boundary() {
    // The root predicate agrees with memory, but the public-facing end of
    // this zero-input constructor must not carry an internal predecessor.
    let bad = SRC
        .replace("root.parent=nil;", "root.parent=b;")
        .replace("fold Tree(root,nil,nil);", "fold Tree(root,nil,b);");
    let v = preview(&bad);
    assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
    let report = v.verification().unwrap();
    let [main, make] = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .as_slice()
    else {
        panic!()
    };
    let cfg = report.functions()[&make.id].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .filter(|o| matches!(o.obligation().kind(), K::PredicateActionValid { .. }))
            .all(|o| o.obligation().is_proven())
    );
    assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==bad.find("return root;").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:true,..}))));
    let calls = &report.functions()[&main.id].summary().call_uses;
    assert_eq!(calls.len(), 2);
    assert!(
        calls
            .iter()
            .all(|c| c.outcome == CallSummaryOutcome::NotClosed)
    );
}

#[test]
fn a_pre_move_read_of_the_same_allocation_is_not_a_current_slot_receipt() {
    let src = SRC.replace(
        "let first=make();",
        "let temp=make(); let old=temp.left; let first=temp;",
    );
    let v = preview(&src);
    assert!(v.is_checked());
    let mut raw = v.validated_unit().unwrap().as_unit().clone();
    let ops = &mut raw.runtime.functions[0].blocks[0].instructions;
    let old = ops
        .iter()
        .find_map(|op| match op.instruction {
            I::Load { result, .. } => Some(result.id),
            _ => None,
        })
        .unwrap();
    let op = ops
        .iter_mut()
        .find(|op| matches!(op.instruction, I::PermissionDetachAt { .. }))
        .unwrap();
    let I::PermissionDetachAt { pointer, .. } = &mut op.instruction else {
        panic!()
    };
    assert_ne!(*pointer, old);
    *pointer = old;
    let vir = raw.into_validated().unwrap();
    let u = vir.resolve().unwrap();
    let report = verify_program(&u, Default::default()).unwrap();
    let at = src.find("unfold Tree(first").unwrap();
    assert!(report.diagnostics().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))));
    // Dynamic addresses and the slot agree. Only the static route was lost.
    assert_eq!(run(&vir), 42);
}

#[test]
fn no_root_sibling_or_missing_export_can_be_substituted_by_the_lowerer() {
    let v = preview(SRC);
    for fault in 0..3 {
        let mut raw = v.validated_unit().unwrap().as_unit().clone();
        let [entry, make] = raw.runtime.functions.as_mut_slice() else {
            panic!()
        };
        let ops = &mut entry.blocks[0].instructions;
        let second = ops
            .iter()
            .filter_map(|op| {
                if let I::Call { results, .. } = &op.instruction {
                    Some(results[1].id)
                } else {
                    None
                }
            })
            .nth(1)
            .unwrap();
        let at = if fault == 2 {
            let op = make.blocks[0]
                .instructions
                .iter_mut()
                .rev()
                .find(|op| matches!(op.instruction, I::PermissionAttachAt { .. }))
                .unwrap();
            let I::PermissionAttachAt { field, .. } = &mut op.instruction else {
                panic!()
            };
            *field = 2;
            SRC.find("return root;").unwrap()
        } else {
            let op = ops
                .iter_mut()
                .find(|op| matches!(op.instruction, I::PermissionDetachAt { .. }))
                .unwrap();
            let I::PermissionDetachAt { parent, field, .. } = &mut op.instruction else {
                panic!()
            };
            if fault == 0 {
                *parent = second;
            } else {
                *field = 3;
            }
            SRC.find("unfold Tree(first").unwrap()
        };
        let vir = raw.into_validated().unwrap();
        let u = vir.resolve().unwrap();
        let report = verify_program(&u, Default::default()).unwrap();
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))),"{fault} {:?}",report.diagnostics().first());
        if fault == 2 {
            let calls = &report.functions()[&vir.as_unit().runtime.entry]
                .summary()
                .call_uses;
            assert_eq!(calls[0].outcome, CallSummaryOutcome::NotClosed);
        }
        let e = interpret(u.runtime()).unwrap_err();
        assert_eq!(e.source_span().start(), at);
        assert!(matches!(
            (fault, e.kind()),
            (
                2,
                VirExecutionErrorKind::PermissionAttachmentOccupied { .. }
            ) | (0 | 1, VirExecutionErrorKind::PermissionMismatch { .. })
        ));
    }
}

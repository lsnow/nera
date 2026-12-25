//! Concrete forest operations. All views must follow actual loads from the
//! current root; despite the same addresses, old observations are not paths.
use super::{
    parent_tree::{TRANSPLANT as SRC, path},
    *,
};
use VirInstruction as I;

fn check(src: &str, n: usize, moves: usize, views: usize, edges: usize) {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?} {:?}",
        v.outcome(),
        v.frontend_issues(),
        v.diagnostics().and_then(|ds| ds.first())
    );
    let unit = v.validated_unit().unwrap();
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let f = &unit.as_unit().runtime.functions[0];
    let body = &report.functions()[&f.id];
    assert_eq!(body.summary().state, SummaryState::Closed);
    let [exit] = body.cfg().returns() else {
        panic!()
    };
    let state = exit.state();
    assert_eq!(state.allocations().len(), n);
    assert_eq!(state.predicate_instance_count(), 0);
    assert!(
        state.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    assert!(
        state
            .loans()
            .values()
            .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
    );
    let mut counts = [0; 6];
    for op in &f.blocks[0].instructions {
        match op.instruction {
            I::PermissionMove { .. } => counts[0] += 1,
            I::LoanBeginChecked { effect, .. } => {
                assert_eq!(effect.kind, VirLoanKind::Shared);
                counts[1] += 1;
            }
            I::LoanEnd { .. } => counts[2] += 1,
            I::PermissionAttachAt { .. } => counts[3] += 1,
            I::PermissionDetachAt { .. } => counts[4] += 1,
            I::Free { .. } => counts[5] += 1,
            I::PermissionAttach { .. } | I::PermissionDetach { .. } => panic!("single slot"),
            _ => {}
        }
    }
    assert_eq!(counts, [moves, views, views, edges, edges, n]);
    assert_eq!(run(unit), 42);
}

#[test]
fn the_entire_moved_subtree_is_read_through_the_new_root_then_released_once() {
    assert!(!SRC.contains("attach_owner") && !SRC.contains("detach_owner"));
    check(SRC, 7, 5, 5, 10);
    let other = SRC
        .replace(
            "key:u64, parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>,",
            "right:ptr<Node>, key:u64, left:ptr<Node>, parent:ptr<Node>,",
        )
        .replace("Tree", "Family")
        .replace("parent", "up")
        .replace("left", "low")
        .replace("right", "high");
    check(&other, 7, 5, 5, 10);
}

#[test]
fn root_moves_neither_repack_children_nor_consume_the_unvisited_suffix() {
    for route in [
        &[][..],
        &["left"],
        &["right"],
        &["left", "right", "right", "left"],
        &["right", "left", "right", "left", "left", "right"],
    ] {
        for stop in [0, route.len() / 2, route.len()] {
            check(&path(route, stop), route.len() + 1, 2, stop, route.len());
        }
    }
}

#[test]
fn no_cycle_or_independent_move_of_a_hidden_owner_and_no_missing_cleanup() {
    for (old, new, site, reason) in [
        (
            "second.right=b;",
            "second.right=b; moving.left=t;",
            "fold Tree(moving,nil,t);",
            "a nonempty descent requires an already folded child",
        ),
        (
            "first.left=nil;",
            "first.right=nil;",
            "fold Tree(first,nil,nil);",
            "a nonempty descent requires an already folded child",
        ),
        (
            "let second=target;",
            "let second=target; let stolen=branch;",
            "let stolen=branch;",
            "only a visible composition root may move",
        ),
        (
            "free(other);",
            "",
            "return value;",
            "local composition requires explicit release of every allocation",
        ),
    ] {
        let bad = SRC.replace(old, new);
        let v = preview(&bad);
        let [issue] = v.frontend_issues() else {
            panic!("{new}")
        };
        assert_eq!(issue.diagnostic().message(), reason);
        assert_eq!(
            issue.diagnostic().primary_span().unwrap().start(),
            bad.find(&format!(" {site}")).unwrap() + 1
        );
        assert!(v.validated_unit().is_none());
    }
}

#[test]
fn both_constructor_and_active_view_protect_the_old_and_new_locations() {
    for (old, new, site) in [
        (
            "moving.parent=t;",
            "moving.parent=nil;",
            "fold Tree(moving,nil,t);",
        ),
        (
            "second.right=b;",
            "second.left=b; second.right=b;",
            "fold Tree(second,nil,nil);",
        ),
        ("let before=&*p;", "let before=&mut *p;", "&mut *p"),
        ("let p=first.left;", "let p=second.right;", "&*p"),
        (
            "let moving=branch;",
            "let moving=branch; let stale=&*p; assert stale.key==2;",
            "&*p",
        ),
        (
            "assert stop.key==3;",
            "let back=stop.parent; assert stop.key==3; let ancestor=&*back; assert ancestor.key==2;",
            "&*back",
        ),
        (
            "let start=&*x;",
            "let start=&*x; free(joined);",
            "free(joined);",
        ),
        (
            "unfold Tree(first,nil,nil);",
            "unfold Tree(first,nil,nil); assert stop.key==3;",
            "unfold Tree(first,nil,nil);",
        ),
    ] {
        let bad = SRC.replacen(old, new, 1);
        let at = if new.contains("stale") {
            bad.rfind(site)
        } else if site.starts_with("fold") {
            bad.find(&format!(" {site}")).map(|n| n + 1)
        } else {
            bad.find(site)
        }
        .unwrap();
        let v = preview(&bad);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved, "{new}");
        if site.starts_with("unfold") || site.starts_with("free") {
            let unit = v.validated_unit().unwrap().resolve().unwrap();
            let error = interpret(unit.runtime()).unwrap_err();
            assert_eq!(error.source_span().start(), at);
            if site.starts_with("unfold") {
                assert!(
                    matches!(error.kind(),VirExecutionErrorKind::LoanAccessConflict{loan,..} if loan.get()==1)
                );
            } else {
                assert!(matches!(
                    error.kind(),
                    VirExecutionErrorKind::AllocationContainsResourcePayload { .. }
                ));
            }
        }
        assert!(
            v.diagnostics().unwrap().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == at
                    && match o.kind() {
                        K::PredicateActionValid { .. } => {
                            site.starts_with("fold") && d.status() == Unknown
                        }
                        K::PredicateCarrierMovable { .. } => {
                            site.starts_with("unfold") && d.status() == Unknown
                        }
                        K::PermissionAvailable { .. } => {
                            site.starts_with("free") && d.status() == Refuted
                        }
                        K::LoanCompatible { .. } => site.starts_with('&') && d.status() == Refuted,
                        _ => false,
                    }
            }),
            "{new}"
        );
    }
}

#[test]
fn identical_pointer_bits_cannot_substitute_an_old_route_or_another_root() {
    let v = preview(SRC);
    let original = v.validated_unit().unwrap().as_unit();
    // The remnant is still a complete live root after the transplant, but
    // has lost the left branch. Its new SSA must not pay for a read from 6.
    let remnant = original.runtime.functions[0].blocks[0]
        .instructions
        .iter()
        .find_map(|op| {
            let I::PermissionMove { result, .. } = op.instruction else {
                return None;
            };
            let span = op.source_span;
            (&SRC[span.start()..span.end()] == "first").then_some(result.id)
        })
        .unwrap();
    for case in 0..3 {
        let mut vir = original.clone();
        let mut reads = vir.runtime.functions[0].blocks[0]
            .instructions
            .iter_mut()
            .filter_map(|op| {
                if let I::LoanBeginChecked { effect, .. } = &mut op.instruction {
                    Some(effect)
                } else {
                    None
                }
            });
        let old = *reads.next().unwrap();
        let current = reads.nth(1).unwrap();
        match case {
            0 => current.source_pointer = old.source_pointer,
            1 => current.source_permission = remnant,
            _ => current.source_permission = old.source_permission,
        }
        let vir = vir.into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        assert!(report.diagnostics().iter().any(|d| d.source_span().start()==SRC.find("&*x").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::LoanCompatible{..}))));
        // Old and new reads both name the same allocation. Only static
        // construction evidence can distinguish these two root-relative paths.
        if case == 0 {
            assert_eq!(run(&vir), 42);
        }
    }
}

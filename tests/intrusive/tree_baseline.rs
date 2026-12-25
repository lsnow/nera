//! First failing consumers of a two-child tree. Remove one premise at a
//! time: the source gate, static carrier proof and runtime slot are distinct.
use super::{parent_tree::*, stream_tests::owners, *};
use VirExecutionErrorKind as Fault;
use VirInstruction as I;
use verification::{PreviewOutcome, VerificationPreview};

fn fault(v: &VerificationPreview, src: &str, site: &str) -> VirExecutionError {
    assert_eq!(v.outcome(), PreviewOutcome::Unproved);
    let e = interpret(v.validated_unit().unwrap().resolve().unwrap().runtime()).unwrap_err();
    assert_eq!(e.source_span().start(), src.find(site).unwrap(), "{e:?}");
    e
}

fn transport(
    v: &VerificationPreview,
    src: &str,
    site: &str,
    status: ObligationStatus,
) -> VirValueId {
    let at = src.find(site).unwrap();
    let unit = v.validated_unit().unwrap();
    for f in unit.runtime().functions {
        for b in &f.blocks {
            for (index, op) in b.instructions.iter().enumerate() {
                if op.source_span.start() != at {
                    continue;
                }
                let (parent, permission) = match op.instruction {
                    I::PermissionAttach { parent, child } => (parent, child),
                    I::PermissionDetach { parent, .. } => (parent, parent),
                    _ => continue,
                };
                let loc = VirLocation::Instruction {
                    function: f.id,
                    block: b.id,
                    ordinal: index as u64,
                };
                let cfg = v.verification().unwrap().functions()[&f.id].cfg();
                assert!(
                    cfg.obligations().iter().any(|o| o.location() == loc
                        && o.obligation().status() == status
                        && o.obligation().kind() == K::PredicateCarrierMovable { permission }),
                    "{site}"
                );
                return parent;
            }
        }
    }
    panic!("missing transport at {site}")
}

#[test]
fn two_positive_children_stop_at_the_declaration_before_any_fold() {
    let reversed = TREE.replace(
        "Tree(l,end,root);\n        Tree(r,end,root);",
        "Tree(r,end,root);\n        Tree(l,end,root);",
    );
    assert_ne!(reversed, TREE);
    for src in [TREE, &reversed] {
        let v = preview(src);
        let [issue] = v.frontend_issues() else {
            panic!("{:?}", v.frontend_issues())
        };
        assert_eq!(issue.kind(), FrontendIssueKind::Unsupported);
        assert_eq!(
            issue.diagnostic().message(),
            "inductive definition: step requires exactly one positive recursive child"
        );
        let s = issue.diagnostic().primary_span().unwrap();
        assert_eq!(
            &src[s.start()..s.end()],
            src[src.find("predicate Tree").unwrap()..src.find("fn main").unwrap()].trim_end()
        );
        assert!(v.validated_unit().is_none() && v.verification().is_none());
    }
}

#[test]
fn two_live_children_cannot_cross_one_result_slot_in_either_order() {
    let raw = runtime_only();
    let reverse = raw.replace(
        "attach_owner(head,left);\n    attach_owner(head,right);",
        "attach_owner(head,right);\n    attach_owner(head,left);",
    );
    let left = "attach_owner(head,left);";
    let right = "attach_owner(head,right);";
    for (src, first, second) in [(&raw, left, right), (&reverse, right, left)] {
        let v = preview(src);
        let [main, make] = unit_functions(&v) else {
            panic!()
        };
        assert_eq!(
            make.signature
                .results
                .iter()
                .filter(|t| **t == VirType::Permission)
                .count(),
            1
        );
        let report = v.verification().unwrap();
        let factory = &report.functions()[&make.id];
        assert!(matches!(factory.summary().state, SummaryState::Unknown(_)));
        assert!(
            factory
                .cfg()
                .obligations()
                .iter()
                .any(
                    |o| o.obligation().source_span().start() == src.find("return head;").unwrap()
                        && o.obligation().status() == Refuted
                        && matches!(o.obligation().kind(), K::OwnershipConserved { .. })
                )
        );
        let [call] = report.functions()[&main.id].summary().call_uses.as_slice() else {
            panic!()
        };
        assert_eq!(call.outcome, CallSummaryOutcome::NotClosed);
        assert_eq!(
            call.observation.finding.unwrap().source_span().start(),
            src.find("make();").unwrap()
        );
        // No inductive authority in this variant, even for the first attach.
        let parent = transport(&v, src, first, Unknown);
        assert_eq!(transport(&v, src, second, Unknown), parent);
        transport(&v, src, "let removed=detach_owner", Unknown);
        // The interpreter does have actual heap tokens. Only the second
        // attach fails; main cannot have reached its first detach yet.
        let e = fault(&v, src, second);
        assert_eq!(e.kind(), &Fault::PermissionAttachmentOccupied(parent));
        let mut sites = Vec::new();
        for event in e.trace() {
            let VirTracePoint::Instruction(i) = event.point else {
                continue;
            };
            let f = if event.function == main.id {
                main
            } else {
                make
            };
            let b = f.blocks.iter().find(|b| b.id == event.block).unwrap();
            let op = &b.instructions[i as usize];
            if matches!(
                op.instruction,
                I::PermissionAttach { .. } | I::PermissionDetach { .. } | I::Free { .. }
            ) {
                sites.push(&src[op.source_span.start()..op.source_span.end()]);
            }
        }
        assert_eq!(sites, [first, second]);
    }
}

fn unit_functions(v: &VerificationPreview) -> &[VirFunction] {
    v.validated_unit().unwrap().runtime().functions
}

#[test]
fn one_recursive_edge_preserves_exactly_one_child_and_leaves_the_other_independent() {
    for right in [false, true] {
        let src = one_edge(right);
        let v = preview(&src);
        assert!(v.is_checked(), "{:?}", v.outcome());
        let [main, _] = unit_functions(&v) else {
            panic!()
        };
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        let f = &report.functions()[&main.id];
        let [call] = f.summary().call_uses.as_slice() else {
            panic!()
        };
        let ids = main.blocks[0]
            .instructions
            .iter()
            .filter_map(|op| match op.instruction {
                I::Allocate { pointer_result, .. } => {
                    Some(AbstractAllocationId::VirAllocationSite(pointer_result.id))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let [root, l, r] = ids[..] else { panic!() };
        let (child, other, extra) = if right {
            (r, l, "left")
        } else {
            (l, r, "right")
        };
        assert_eq!(owners(call, false), [root, child]);
        let index = main.blocks[0]
            .instructions
            .iter()
            .position(|op| matches!(op.instruction, I::Call { .. }))
            .unwrap();
        let states = f.cfg().blocks()[&main.entry].instruction_states().unwrap();
        let after = &states[index];
        let sibling = after.allocation(other).unwrap();
        assert_eq!(
            (sibling.liveness(), sibling.ownership()),
            (LivenessState::Live, OwnershipState::Owned)
        );
        for id in [root, child] {
            assert_eq!(
                after.allocation(id).unwrap().liveness(),
                LivenessState::Dead
            );
        }
        for id in ids {
            let a = f.cfg().returns()[0].state().allocation(id).unwrap();
            assert_eq!(
                (a.liveness(), a.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
        assert_eq!(run(v.validated_unit().unwrap()), 42);
        // Keep the legitimate sibling release in the positive program.
        // Only the negative variant tries to transfer that second owner.
        let second = format!("attach_owner(head,{extra});");
        let bad = src
            .replace(
                "let value=destroy",
                &format!("{second}\n    let value=destroy"),
            )
            .replace(&format!("free({extra});"), "");
        let v = preview(&bad);
        let parent = transport(&v, &bad, "attach_owner(head,", ObligationStatus::Proven);
        assert_eq!(transport(&v, &bad, &second, Unknown), parent);
        assert_eq!(
            fault(&v, &bad, &second).kind(),
            &Fault::PermissionAttachmentOccupied(parent)
        );
    }
}

#[test]
fn wrong_parent_or_child_blocks_folding_and_omitted_transport_blocks_consumption() {
    let src = one_edge(false);
    for (from, to, site) in [
        ("left.parent=h", "left.parent=nil", "fold Chain(left,nil,h)"),
        ("head.left=a", "head.left=b", "fold Chain(head,nil,nil)"),
    ] {
        let bad = src.replace(from, to);
        let v = preview(&bad);
        let at = bad.find(site).unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d| {
            d.source_span().start() == at && d.status() == Unknown
                && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), K::PredicateActionValid { .. }))
        }));
    }
    // Even an empty slot and a correctly folded path cannot justify
    // attaching a different live owner of the same type.
    let swapped = src
        .replace("attach_owner(head,left);", "attach_owner(head,right);")
        .replace("free(right);", "free(left);");
    let v = preview(&swapped);
    transport(&v, &swapped, "attach_owner(head,right);", Unknown);
    assert_eq!(
        fault(&v, &swapped, "let rest=detach_owner").kind(),
        &Fault::PermissionMismatch {
            allocation: 1,
            permission_allocation: 2
        }
    );
    // A complete direct delivery now infers the omitted transport. A
    // separate statement ends that group; the callee still demands a token.
    let direct = src.replace("attach_owner(head,left);", "");
    assert!(preview(&direct).is_checked());
    let missing = src.replace("attach_owner(head,left);", "assert h!=nil;");
    let v = preview(&missing);
    let [call] = v.verification().unwrap().functions()[&unit_functions(&v)[0].id]
        .summary()
        .call_uses
        .as_slice()
    else {
        panic!()
    };
    assert_eq!(call.outcome, CallSummaryOutcome::Preconditions);
    let at = missing.find("destroy(head,nil,nil)").unwrap();
    assert!(v.diagnostics().unwrap().iter().any(|d| {
        d.source_span().start() == at && d.status() == Unknown
            && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), K::PredicateInterfaceValid { ensures: false, .. }))
    }));
    assert!(matches!(
        fault(&v, &missing, "let rest=detach_owner").kind(),
        Fault::PermissionAttachmentMissing(_)
    ));
}

#[test]
fn single_runtime_slot_checks_the_original_child_backlink_and_outstanding_payload() {
    let raw = runtime_only();
    let wrong = raw.replace("attach_owner(head,left);", "");
    assert_eq!(
        fault(&preview(&wrong), &wrong, "let removed=detach_owner").kind(),
        &Fault::PermissionMismatch {
            allocation: 1,
            permission_allocation: 2
        }
    );
    // Drop the left child before returning. This deliberately no longer
    // exercises the two-child contract, but reaches the real walk and free.
    let (before, after) = raw.split_once("    let a=root.left;").unwrap();
    let (_, walk) = after.split_once("    let mut prior=nil;").unwrap();
    let single = format!("{before}    let mut prior=nil;{walk}").replace(
        "attach_owner(head,left);",
        "head.left=nil; left.parent=nil; free(left);",
    );
    let v = preview(&single);
    assert_eq!(v.outcome(), PreviewOutcome::Unproved);
    let view = single.find("&*cursor").unwrap();
    assert!(v.diagnostics().unwrap().iter().any(|d| {
        d.source_span().start() == view && d.status() == Refuted
            && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), K::LoanCompatible { .. }))
    }));
    transport(&v, &single, "let kept=detach_owner", Unknown);
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    let broken = single.replace("right.parent=h;", "right.parent=nil;");
    assert_eq!(
        fault(&preview(&broken), &broken, "assert view.parent==prior;").kind(),
        &Fault::CheckFailed
    );
    let unpaid = single.replace("let kept=detach_owner(root,b);\n    free(kept);", "");
    assert!(matches!(
        fault(&preview(&unpaid), &unpaid, "free(root);").kind(),
        Fault::AllocationContainsResourcePayload { .. }
    ));
}

use super::recovery::{SOURCE, release, shorter};
use super::*;
use VirInstruction as I;

#[test]
fn recovered_member_changes_chains_only_after_a_new_fold_and_fresh_attachment() {
    for (src, n, transferred, answer) in [
        (SOURCE.to_string(), 8, true, 43),
        (shorter(), 7, true, 43),
        (release(), 8, false, 42),
        (
            SOURCE
                .replace(
                    "member.value=payload+1;",
                    "let view=&mut *member; view.value=payload+1;",
                )
                .replace("next", "outgoing")
                .replace("prev", "incoming")
                .replace("Node", "Cell")
                .replace(
                    "value:u64, incoming:ptr<Cell>, outgoing:ptr<Cell>",
                    "outgoing:ptr<Cell>, value:u64, incoming:ptr<Cell>",
                ),
            8,
            true,
            43,
        ),
    ] {
        let v = preview(&src);
        assert!(v.is_checked(), "{:?}: {src}", v.outcome());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let [main, edit, destroy] = unit.runtime().functions else {
            panic!()
        };
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().audit_complete
            && f.summary().state == SummaryState::Closed));
        let app = &report.functions()[&main.id];
        let calls = &app.summary().call_uses;
        assert_eq!(calls.len(), if transferred { 5 } else { 4 });
        assert!(
            calls
                .iter()
                .all(|c| c.outcome == CallSummaryOutcome::Applied)
        );
        let (edits, frees) = calls.split_at(calls.len() - 2);
        assert!(edits.iter().all(|c| c.symbol == edit.name
            && c.observation.worlds.len() == 5
            && c.observation.worlds.iter().all(|w| w.resources.len() == 1)));
        let block = &main.blocks[0];
        let states = app.cfg().blocks()[&block.id].instruction_states().unwrap();
        let mut tokens = vec![];
        for (i, op) in block.instructions.iter().enumerate() {
            if let I::PermissionDetach {
                result,
                pointer,
                parent,
            } = op.instruction
            {
                // The pointer comes from a real Load funded by exactly this
                // sealed parent. The token remains reserved until Unfold.
                let load=block.instructions[..i].iter().rposition(|op|matches!(op.instruction,I::Load{result,permission,..} if result.id==pointer && permission==parent)).unwrap();
                assert!(app.cfg().obligations().iter().any(|o|o.location()==VirLocation::Instruction{function:main.id,block:block.id,ordinal:load as u64} && matches!(o.obligation().kind(), K::PredicateAddressObservable{permission} if permission==parent) && o.obligation().is_proven()));
                let Some(AbstractValue::Permission(p)) = states[i].value(result.id) else {
                    panic!()
                };
                assert_eq!(p.availability(), PermissionAvailability::Consumed);
                assert_eq!(p.authority(), PermissionAuthority::Owner);
                let AbstractProvenance::Known(id) = p.provenance() else {
                    panic!()
                };
                tokens.push((id, result.id));
            }
        }
        assert_eq!(tokens.len(), if transferred { 7 } else { 4 });
        let member = tokens[1].0;
        if transferred {
            assert_ne!(tokens[1].1, tokens[5].1);
            assert_eq!(tokens[5].0, member);
            assert_eq!(tokens[4].0, tokens[6].0);
        }
        for (i, call) in frees.iter().enumerate() {
            assert_eq!(call.symbol, destroy.name);
            assert!(!call.observation.worlds.is_empty());
            for w in &call.observation.worlds {
                assert_eq!(
                    w.resources.len(),
                    if i == 0 {
                        n - 3
                    } else {
                        2 + usize::from(transferred)
                    }
                );
                let contains = |id| w.resources.iter().any(|r| r.allocation == id);
                assert_eq!(contains(member), i == 1 && transferred);
                for j in [0, 2, 3] {
                    assert_eq!(contains(tokens[j].0), i == 0);
                }
            }
        }
        let exit = app.cfg().returns()[0].state();
        assert_eq!(exit.predicate_instance_count(), 0);
        assert_eq!(exit.allocations().len(), n);
        assert!(exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
        let run = interpret(unit.runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(answer)]);
        let mut counts = [0; 3];
        for e in run.trace() {
            if let VirTracePoint::Instruction(i) = e.point {
                let f = &unit.runtime().functions[e.function.get() as usize];
                let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
                match b.instructions[i as usize].instruction {
                    I::PermissionAttach { .. } => counts[0] += 1,
                    I::PermissionDetach { .. } => counts[1] += 1,
                    I::Free { .. } => counts[2] += 1,
                    _ => (),
                }
            }
        }
        let transfers = n + if transferred { 5 } else { 1 };
        assert_eq!(counts, [transfers, transfers, n]);
    }
}

#[derive(Clone, Copy)]
enum Failure {
    Reserved,
    Carrier,
    Loan,
    Cleanup,
    Call,
}
fn reject(src: &str, site: &str, kind: Failure) {
    let v = preview(src);
    let report = v.verification().unwrap();
    let main = report
        .functions()
        .values()
        .find(|f| f.summary().inductive.is_none())
        .unwrap();
    assert_ne!(main.summary().state, SummaryState::Closed);
    let offset = src.find(site).unwrap();
    assert!(report.diagnostics().iter().any(|d| d.source_span().start()==offset && matches!(d.check(),DiagnosticCheck::Resource(o) if match kind {
        Failure::Reserved=>d.status()==Refuted && matches!(o.kind(),K::PermissionAvailable{..}),
        Failure::Carrier=>d.status()==Unknown && matches!(o.kind(),K::PredicateCarrierMovable{..}),
        Failure::Loan=>d.status()==Refuted && matches!(o.kind(),K::LoanCompatible{..}),
        Failure::Cleanup=>d.status()==Unknown && matches!(o.kind(),K::PredicateActionValid{..}),
        Failure::Call=>d.status()==Unknown && matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}),
    })),"{site}: {:?}",report.diagnostics());
    if matches!(kind, Failure::Call) {
        assert!(
            main.summary()
                .call_uses
                .iter()
                .any(|c| c.outcome == CallSummaryOutcome::Preconditions)
        );
    }
}

#[test]
fn only_the_current_attached_recursive_cell_can_be_read_while_sealed() {
    for (bad, site) in [
        ("let bad=l.prev;", "l.prev;"),
        ("let bad=l.value;", "l.value;"),
        ("let bad=left.next;", "left.next;"),
        ("let bad=head.next;", "head.next; let px="),
        ("l.next=b;", "l.next=b;"),
        ("free(l);", "free(l);"),
    ] {
        reject(
            &SOURCE.replacen("let px=l.next;", &format!("{bad} let px=l.next;"), 1),
            site,
            Failure::Reserved,
        );
    }
    reject(
        &SOURCE.replace("attach_owner(left,item);", ""),
        "l.next;",
        Failure::Reserved,
    );
    reject(
        &SOURCE.replace("let pv=front.next;", "member.prev=u; let pv=front.next;"),
        "front.next;",
        Failure::Reserved,
    );
    // An exact saved address is also a legal coordinate. It never funds
    // the detach if the actual slot is missing.
    let saved = SOURCE.replace("let px=l.next;", "let px=x;");
    assert!(preview(&saved).is_checked());
    reject(
        &saved.replace("attach_owner(left,item);", ""),
        "let member=",
        Failure::Carrier,
    );
}

#[test]
fn wrong_target_duplicate_retired_edge_and_spent_owner_fail_at_the_consumer() {
    for (i, (old, new, site)) in [
        ("detach_owner(l,px);", "detach_owner(l,v);", "let member="),
        (
            "let px=l.next;",
            "let px=l.next; let bogus=detach_owner(l,px);",
            "let member=",
        ),
        (
            "let pv=front.next;",
            "let stale=detach_owner(member,b); let pv=front.next;",
            "let stale=",
        ),
        (
            "let address=front.next;",
            "let old=detach_owner(l,px); let address=front.next;",
            "let old=",
        ),
        (
            "let rear=moved.next;",
            "let old=member.next; let rear=moved.next;",
            "member.next; let rear=",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let src = SOURCE.replacen(old, new, 1);
        reject(
            &src,
            site,
            if i == 4 {
                Failure::Reserved
            } else {
                Failure::Carrier
            },
        );
        let v = preview(&src);
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let err = interpret(unit.runtime()).unwrap_err();
        assert_eq!(err.source_span().start(), src.find(site).unwrap());
        assert!(
            match i {
                0 => matches!(err.kind(), VirExecutionErrorKind::PermissionMismatch { .. }),
                1 | 2 => matches!(
                    err.kind(),
                    VirExecutionErrorKind::PermissionAttachmentMissing(_)
                ),
                _ => matches!(
                    err.kind(),
                    VirExecutionErrorKind::PermissionAlreadyConsumed(_)
                ),
            },
            "{err:?}"
        );
    }
    let once = SOURCE.replace(
        "let px=l.next;",
        "let px=l.next; let temp=detach_owner(l,px); attach_owner(l,temp);",
    );
    let v = preview(&once);
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 43);
}

#[test]
fn neither_a_detached_receipt_nor_an_active_loan_can_be_ignored() {
    let release = release();
    reject(
        &release.replace("free(member);", ""),
        "finish Segment(member",
        Failure::Cleanup,
    );
    reject(
        &release.replace("finish Segment(member,end,l,z);", ""),
        "destroy(head",
        Failure::Call,
    );
    reject(
        &release
            .replace("free(member);", "let active=&mut *member; free(member);")
            .replace("return payload;", "return active.value;"),
        "free(member);",
        Failure::Loan,
    );
    reject(
        &SOURCE
            .replace(
                "let pv=front.next;",
                "let pv=front.next; let active=&mut *member;",
            )
            .replace("return final;", "return active.value;"),
        "let last=",
        Failure::Carrier,
    );
    reject(
        &SOURCE.replace("attach_owner(l,r);", "attach_owner(l,member);"),
        "attach_owner(l,member)",
        Failure::Carrier,
    );
    reject(
        &SOURCE.replace("attach_owner(r,rest);", ""),
        "destroy(head",
        Failure::Call,
    );
}

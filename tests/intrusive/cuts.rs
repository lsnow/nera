use super::edit_cases::{SOURCE, move_to_back};
use super::*;
use VirInstruction as I;

fn audit(src: &str, members: usize, expected: [usize; 3]) -> usize {
    let v = preview(src);
    assert!(v.is_checked(), "{:?}: {src}", v.outcome());
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let [main, scan, destroy] = unit.runtime().functions else {
        panic!()
    };
    let r = v.verification().unwrap();
    assert!(r.trust_report().entries().is_empty());
    assert!(r.functions().values().all(|f| f.is_verified()
        && f.cfg().all_obligations_proven()
        && f.summary().state == SummaryState::Closed
        && f.summary().audit_complete));
    let cfg = r.functions()[&scan.id].cfg();
    assert!(cfg.closure_audited() && r.functions()[&destroy.id].cfg().closure_audited());
    assert_eq!(cfg.returns().len(), 3);
    for edge in [false, true] {
        assert!(cfg.obligations().iter().any(|o|matches!(o.obligation().kind(), K::LoopInvariantEstablished{back_edge,..} if back_edge==edge) && o.obligation().is_proven()));
    }
    assert!(cfg.obligations().iter().any(|o| matches!(
        o.obligation().kind(),
        K::LoopResourcesPreserved { .. }
    ) && o.obligation().is_proven()));
    let checks = cfg
        .obligations()
        .iter()
        .map(|o| o.obligation())
        .filter(|o| matches!(o.kind(), K::CheckTrue { .. }))
        .collect::<Vec<_>>();
    assert_eq!(checks.len(), 2);
    for s in ["assert view.", "assert cursor==last;"] {
        assert!(
            checks
                .iter()
                .any(|o| o.source_span().start() == src.find(s).unwrap() && o.is_proven())
        );
    }
    for exit in cfg.returns() {
        assert_eq!(exit.state().predicate_instance_count(), 0);
        assert_eq!(exit.state().allocations().len(), 1);
        assert!(
            exit.state()
                .loans()
                .values()
                .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
        );
    }
    let client = &r.functions()[&main.id];
    let calls = &client.summary().call_uses;
    assert_eq!(calls.len(), 4);
    assert!(
        calls
            .iter()
            .all(|c| c.outcome == CallSummaryOutcome::Applied)
    );
    for call in &calls[..3] {
        assert_eq!(call.symbol, scan.name);
        assert!(
            call.observation
                .worlds
                .iter()
                .all(|w| w.resources.len() == 1)
        );
    }
    assert!(
        calls[3]
            .observation
            .worlds
            .iter()
            .all(|w| w.resources.len() == members + 2)
    );
    let exit = client.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    assert_eq!(exit.allocations().len(), members + 2);
    assert!(
        exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    // Concrete path evidence is separate from the two symbolic assertions.
    let result = interpret(unit.runtime()).unwrap();
    assert_eq!(result.values(), [VirRuntimeValue::U64(42)]);
    let mut visits = Vec::new();
    for e in result.trace() {
        let VirTracePoint::Instruction(i) = e.point else {
            continue;
        };
        let f = &unit.runtime().functions[e.function.get() as usize];
        let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
        match &b.instructions[i as usize].instruction {
            I::Call { target, .. } if target.symbol == scan.name => visits.push(0),
            I::LoanBeginChecked { .. } if f.id == scan.id => *visits.last_mut().unwrap() += 1,
            _ => (),
        }
    }
    assert_eq!(visits, expected);
    cfg.obligations().len()
}

#[test]
fn paired_cursor_survives_changing_the_size_and_the_cut_but_not_the_old_membership() {
    let cost = audit(SOURCE, 5, [4, 6, 6]);
    for (n, i) in [(1, 1), (2, 1), (4, 2), (4, 4), (9, 6)] {
        assert_eq!(audit(&move_to_back(n, i), n, [i + 1, n + 1, n + 1]), cost);
    }
    assert_eq!(
        audit(&SOURCE.replace("limit=16;", "limit=0;"), 5, [0, 0, 0]),
        cost
    );
    let other = SOURCE
        .replace("Node", "Cell")
        .replace("Segment", "Path")
        .replace("prev", "back")
        .replace("next", "link")
        .replace(
            "value:u64, back:ptr<Cell>, link:ptr<Cell>",
            "link:ptr<Cell>, value:u64, back:ptr<Cell>",
        )
        .replace("cursor!=end", "end!=cursor")
        .replace("if link==end", "if end==link");
    audit(&other, 5, [4, 6, 6]);
}

#[test]
fn predecessor_and_last_are_derived_only_from_the_paired_cut_and_actual_base_guard() {
    for (old, new, site) in [
        ("prior=before;", "prior=last;", "assert view.prev"),
        ("prior=cursor;", "prior=next;", "assert view.prev"),
        ("prior=cursor;", "prior=prior;", "assert view.prev"),
        (
            "assert view.prev==prior;",
            "assert view.next==prior;",
            "assert view.next",
        ),
        ("if next==end", "if next!=end", "assert cursor==last;"),
        (
            "assert cursor==last;",
            "assert prior==last;",
            "assert prior==last;",
        ),
        (
            "if next==end { assert cursor==last; }",
            "assert cursor==last;",
            "assert cursor==last;",
        ),
        (
            "prior=cursor;",
            "if target==end { prior=cursor; } else { prior=target; }",
            "invariant seen",
        ),
        ("let view=&*cursor;", "let view=&*prior;", "&*prior"),
    ] {
        let src = SOURCE.replace(old, new);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let [main, scan, _] = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .runtime
            .functions
            .as_slice()
        else {
            panic!()
        };
        let pos = src.find(site).unwrap();
        assert!(report.diagnostics().iter().any(|d|d.function()==scan.id && d.source_span().start()==pos && matches!(d.check(),DiagnosticCheck::Resource(o) if match site {
            "invariant seen"=>d.status()==Unknown && matches!(o.kind(),K::LoopResourcesPreserved{..}),
            "&*prior"=>d.status()==Refuted && matches!(o.kind(),K::LoanCompatible{..}),
            _=>d.status()==Unknown && matches!(o.kind(),K::CheckTrue{..}),
        })),"{new}");
        assert_eq!(
            report.functions()[&main.id].summary().call_uses[0].outcome,
            CallSummaryOutcome::NotClosed
        );
    }
}

#[test]
fn a_synthetic_view_address_is_not_an_observable_cursor_even_in_typed_vir() {
    let v = preview(SOURCE);
    let mut raw = v.validated_unit().unwrap().as_unit().clone();
    let scan = &mut raw.runtime.functions[1];
    let id = scan.id;
    let (b, pointer) = scan
        .blocks
        .iter_mut()
        .find_map(|b| {
            let p = b.instructions.iter().find_map(|i| match i.instruction {
                I::LoanBeginChecked {
                    reference_result, ..
                } => Some(reference_result.id),
                _ => None,
            })?;
            Some((b, p))
        })
        .unwrap();
    // Use the temporary reference itself, not the loaded raw field. A
    // comparison of the reference with itself would otherwise be trivial.
    let (left, right) = b
        .instructions
        .iter_mut()
        .find_map(|op| match &mut op.instruction {
            I::PointerCompare { left, right, .. } => Some((left, right)),
            _ => None,
        })
        .unwrap();
    *left = pointer;
    *right = pointer;
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    assert!(report.diagnostics().iter().any(|d| d.function()==id && d.source_span().start()==SOURCE.find("&*cursor").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PermissionAvailable{..}))));
    assert_eq!(
        report.functions()[&unit.runtime().entry]
            .summary()
            .call_uses[0]
            .outcome,
        CallSummaryOutcome::NotClosed
    );
}

#[test]
fn a_detached_receipt_cannot_hide_an_uncleared_link_a_dead_owner_or_an_external_loan() {
    let marker = "// The address still exists";
    for action in [
        "item.next=b;",
        "item.prev=a;",
        "free(item);",
        "let alias=&mut *item;",
    ] {
        let mut src = SOURCE.replace(marker, &format!("{action} {marker}"));
        if action.starts_with("let") {
            src = src.replace("assert item.prev==end;", "assert alias.prev==end;");
        }
        let v = preview(&src);
        let r = v.verification().unwrap();
        let main = v.validated_unit().unwrap().as_unit().runtime.entry;
        let calls = &r.functions()[&main].summary().call_uses;
        assert_eq!(calls[0].outcome, CallSummaryOutcome::Applied);
        assert_eq!(calls[1].outcome, CallSummaryOutcome::Preconditions);
        let pos = src.match_indices("scan(head").nth(1).unwrap().0;
        assert!(r.diagnostics().iter().any(|d|d.function()==main && d.source_span().start()==pos && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))),"{action}");
    }
}

#[test]
fn a_scan_never_authorizes_the_stale_window_or_repairs_wrong_relinks() {
    for (old, new, site, reason) in [
        (
            "assert item.value==42;",
            "unfold Segment(item,end,left,z);",
            "unfold Segment(item,end,left,z);",
            "matching preceding local fold",
        ),
        (
            "cut(head,post,end,end,right,z);",
            "cut(head,post,end,end,item,z);",
            "unfold Segment(head,end,end,z) using cut(head,post",
            "exact sealed suffix",
        ),
    ] {
        let src = SOURCE.replace(old, new);
        let v = preview(&src);
        assert!(v.verification().is_none());
        assert!(
            v.frontend_issues()
                .iter()
                .any(|i| i.diagnostic().primary_span().unwrap().start()
                    == src.rfind(site).unwrap()
                    && i.diagnostic().message().contains(reason))
        );
    }
    for (old, new, site) in [
        ("right.prev=a;", "", "fold Segment(right,end,left,z);"),
        ("item.next=end;", "", "fold Segment(right,end,left,z);"),
        (
            "item.prev=q;",
            "item.prev=a;",
            "fold Segment(tail,end,item,z);",
        ),
        (
            "attach_owner(post,item)",
            "attach_owner(post,tail)",
            "attach_owner(post,tail)",
        ),
    ] {
        let src = SOURCE.replace(old, new);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let offset = src.find(site).unwrap();
        assert!(
            report
                .diagnostics()
                .iter()
                .any(|d| d.source_span().start() == offset
                    && d.status() == Unknown
                    && matches!(d.check(),DiagnosticCheck::Resource(o) if match o.kind(){
                        K::PredicateActionValid{..}=>site.starts_with("fold"),
                        K::PredicateCarrierMovable{..}=>site.starts_with("attach"),
                        _=>false,
                    })),
            "{old}"
        );
        let entry = v.validated_unit().unwrap().as_unit().runtime.entry;
        assert_ne!(
            report.functions()[&entry].summary().state,
            SummaryState::Closed
        );
    }
}

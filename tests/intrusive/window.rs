use super::segment_window::{SOURCE, at, by_address};
use super::*;
use VirInstruction as I;
use nera::verifier::summary::{Knowledge, ResourceName};

fn audit(src: &str, nodes: usize, visits: usize, hit: bool) -> usize {
    let v = preview(src);
    assert!(v.is_checked(), "{:?}: {src}", v.outcome());
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let [main, edit, destroy] = unit.runtime().functions else {
        panic!()
    };
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    for f in report.functions().values() {
        assert!(f.is_verified() && f.cfg().all_obligations_proven());
        assert!(f.summary().audit_complete && f.summary().state == SummaryState::Closed);
    }
    let producer = &report.functions()[&edit.id];
    let cfg = producer.cfg();
    let s = producer.summary();
    s.validate_structure(&unit, edit.id, Default::default())
        .unwrap();
    assert!(cfg.closure_audited() && s.call_uses.is_empty());
    assert_eq!(
        s.parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count(),
        1
    );
    assert_eq!(
        cfg.returns().len(),
        if src.contains("target:ptr") { 5 } else { 4 }
    );
    for back in [false, true] {
        assert!(cfg.obligations().iter().any(|o| matches!(o.obligation().kind(), K::LoopInvariantEstablished{back_edge,..} if back_edge==back)));
    }
    assert!(
        cfg.obligations()
            .iter()
            .any(|o| matches!(o.obligation().kind(), K::LoopResourcesPreserved { .. }))
    );
    assert_eq!(
        cfg.obligations()
            .iter()
            .filter(|o| matches!(o.obligation().kind(), K::CheckTrue { .. }))
            .count(),
        12
    );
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
    let child = ResourceName::InductiveChild { parameter: 0 };
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    for effect in [&s.effects.may_read, &s.effects.may_write] {
        let Knowledge::Known(ranges) = effect else {
            panic!()
        };
        assert!(ranges.iter().any(|e| e.resource == root));
        assert!(ranges.iter().any(|e| e.resource == child));
    }
    assert_eq!(s.effects.may_free, Knowledge::Known(vec![]));
    let app = &report.functions()[&main.id];
    let [change, release] = app.summary().call_uses.as_slice() else {
        panic!()
    };
    assert_eq!(change.symbol, edit.name);
    assert_eq!(release.symbol, destroy.name);
    assert_eq!(change.outcome, CallSummaryOutcome::Applied);
    assert_eq!(release.outcome, CallSummaryOutcome::Applied);
    assert_eq!(change.observation.worlds.len(), cfg.returns().len());
    let head = release.observation.worlds[0].resources[0].allocation;
    for w in &change.observation.worlds {
        assert_eq!(w.resources.len(), 1);
        assert_eq!(w.resources[0].allocation, head);
        assert_eq!(w.effects, s.effects);
        assert!(
            matches!(w.results.as_slice(), [AbstractValue::Pointer(p),AbstractValue::Permission(q)] if p.provenance()==AbstractProvenance::Known(head) && q.provenance()==p.provenance() && q.authority()==PermissionAuthority::Owner)
        );
    }
    let exit = app.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    assert_eq!(exit.allocations().len(), nodes.max(1));
    assert!(release.observation.worlds.iter().all(|w| {
        w.resources.len() == nodes.max(1)
            && w.resources.iter().all(|r| {
                exit.allocation(r.allocation).is_some_and(|a| {
                    a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
                })
            })
    }));
    trace(&unit, edit, visits, if hit { 8 } else { 0 });
    cfg.obligations().len()
}

// Separate the run actually taken from the entire symbolic window.
fn trace(unit: &ResolvedVirUnit<'_>, edit: &VirFunction, visits: usize, expected_writes: usize) {
    let result = interpret(unit.runtime()).unwrap();
    assert_eq!(result.values(), [VirRuntimeValue::U64(42)]);
    let (mut begins, mut ends, mut writes) = (0, 0, 0);
    for e in result.trace().iter().filter(|e| e.function == edit.id) {
        let VirTracePoint::Instruction(i) = e.point else {
            continue;
        };
        let b = edit.blocks.iter().find(|b| b.id == e.block).unwrap();
        match b.instructions[i as usize].instruction {
            I::LoanBeginChecked { .. } => begins += 1,
            I::LoanEnd { .. } => ends += 1,
            I::Store { .. } | I::Write { .. } => writes += 1,
            I::Free { .. } | I::PermissionDetach { .. } => panic!(),
            _ => (),
        }
    }
    assert_eq!((begins, ends, writes), (visits, visits, expected_writes));
}

#[test]
fn overlapping_windows_restore_before_the_latch_and_foreign_targets_are_misses() {
    for (src, foreign) in [
        (segment_window::sweep(), false),
        (segment_window::other_list(), true),
    ] {
        let v = preview(&src);
        assert!(v.is_checked());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let [main, edit, _] = unit.runtime().functions else {
            panic!()
        };
        let report = v.verification().unwrap();
        let cfg = report.functions()[&edit.id].cfg();
        assert!(cfg.closure_audited() && cfg.all_obligations_proven());
        let calls = &report.functions()[&main.id].summary().call_uses;
        assert!(
            calls
                .iter()
                .all(|c| c.outcome == CallSummaryOutcome::Applied)
        );
        if foreign {
            let [change, other, list] = calls.as_slice() else {
                panic!()
            };
            let root = change.observation.worlds[0].resources[0].allocation;
            let outsider = other.observation.worlds[0].resources[0].allocation;
            assert_ne!(root, outsider);
            assert!(
                list.observation
                    .worlds
                    .iter()
                    .all(|w| w.resources.len() == 7
                        && w.resources[0].allocation == root
                        && w.resources.iter().all(|r| r.allocation != outsider))
            );
            trace(&unit, edit, 7, 0);
        } else {
            // Five hits, then the last two nodes lack a third Step.
            trace(&unit, edit, 17, 40);
        }
    }
}

#[test]
fn two_slots_cannot_fund_a_third_view() {
    let v = preview(SOURCE);
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let config = CfgAnalysisConfig {
        max_active_loans_per_case: 2,
        ..Default::default()
    };
    let report = verify_program(&unit, config).unwrap();
    let [main, edit, _] = unit.runtime().functions else {
        panic!()
    };
    assert!(report.diagnostics().iter().any(|d| d.function()==edit.id && d.source_span().start()==SOURCE.find("&mut *right").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(), K::LoanWithinBudget{limit:2,..}))));
    assert_eq!(
        report.functions()[&main.id].summary().call_uses[0].outcome,
        CallSummaryOutcome::NotClosed
    );
}

#[test]
fn one_dynamic_position_edits_only_on_three_real_steps() {
    let cost = audit(SOURCE, 7, 5, true);
    for (n, pos, visits, hit) in [
        (0, 0, 0, false),
        (1, 0, 1, false),
        (2, 0, 2, false),
        (3, 0, 3, true),
        (6, 0, 3, true),
        (6, 3, 6, true),
        (6, 4, 6, false),
        (6, u64::MAX, 6, false),
        (13, 7, 10, true),
    ] {
        assert_eq!(audit(&at(n, pos), n, visits, hit), cost);
    }
    let renamed = SOURCE
        .replace("Segment", "Path")
        .replace("Node", "Cell")
        .replace("next", "forward")
        .replace("prev", "back")
        .replace(
            "value:u64, back:ptr<Cell>, forward:ptr<Cell>",
            "forward:ptr<Cell>, value:u64, back:ptr<Cell>",
        )
        .replace("middle==end", "end==middle")
        .replace("right==end", "end==right");
    audit(&renamed, 7, 5, true);
}

#[test]
fn target_equality_selects_a_path_but_never_a_loan_source() {
    let cost = audit(&by_address("x", 10), 7, 5, true);
    for (target, limit, visits, hit) in [
        ("p", 10, 3, true),
        ("q", 10, 7, true),
        ("z", 10, 7, false),
        ("end", 10, 7, false),
        ("x", 1, 2, false),
    ] {
        assert_eq!(audit(&by_address(target, limit), 7, visits, hit), cost);
    }
    let bad = by_address("x", 10).replace("let x=&mut *middle;", "let x=&mut *target;");
    rejected(&bad, "&mut *target", Failure::Begin);
}

enum Failure {
    Begin,
    Check,
    Restore,
}
fn rejected(src: &str, site: &str, failure: Failure) {
    let v = preview(src);
    let r = v.verification().unwrap();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let [main, edit, _] = unit.runtime().functions else {
        panic!()
    };
    let pos = src.find(site).unwrap();
    assert!(r.diagnostics().iter().any(|d|d.function()==edit.id && d.source_span().start()==pos && matches!(d.check(),DiagnosticCheck::Resource(o) if match failure {
        Failure::Begin=> d.status()==Refuted && matches!(o.kind(),K::LoanCompatible{..}),
        Failure::Check=> d.status()==Unknown && matches!(o.kind(),K::CheckTrue{..}),
        Failure::Restore=>d.status()==Refuted && matches!(o.kind(),K::LoanEndedExactlyOnce{..}),
    })),"{site}: {src}");
    assert_eq!(
        r.functions()[&main.id].summary().call_uses[0].outcome,
        CallSummaryOutcome::NotClosed
    );
}

#[test]
fn even_a_temporary_store_cannot_publish_the_view_address() {
    let v = preview(SOURCE);
    let mut raw = v.validated_unit().unwrap().as_unit().clone();
    let edit = &mut raw.runtime.functions[1];
    let id = edit.id;
    let b = edit
        .blocks
        .iter_mut()
        .find(|b| {
            b.instructions
                .iter()
                .any(|i| matches!(i.instruction, I::Write { .. }))
        })
        .unwrap();
    let I::LoanBeginChecked {
        reference_result, ..
    } = b.instructions[0].instruction
    else {
        panic!()
    };
    let field = b
        .instructions
        .iter_mut()
        .find_map(|i| match &mut i.instruction {
            I::Write { value, .. } => Some(value),
            _ => None,
        })
        .unwrap();
    *field = reference_result.id;
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    assert!(report.diagnostics().iter().any(|d| d.function()==id && d.source_span().start()==SOURCE.find("&mut *cursor").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PermissionAvailable{..}))));
    assert_eq!(
        report.functions()[&unit.runtime().entry]
            .summary()
            .call_uses[0]
            .outcome,
        CallSummaryOutcome::NotClosed
    );
}

#[test]
fn missing_guards_duplicate_views_and_changed_prefixes_block_extension() {
    for (old, new, site) in [
        ("if middle==end { return root; }", "", "&mut *middle"),
        ("if right==end { return root; }", "", "&mut *right"),
        (
            "let x=&mut *middle;",
            "let x=&mut *cursor;",
            "&mut *cursor;\n            assert x",
        ),
        (
            "let b=&mut *right;",
            "let b=&mut *middle;",
            "&mut *middle;\n            assert b",
        ),
        ("let b=&mut *right;", "let b=&mut *prior;", "&mut *prior"),
        (
            "let b=&mut *right;",
            "a.next=right; let b=&mut *right;",
            "&mut *right",
        ),
        ("let right=x.next;", "let right=x.prev;", "&mut *right"),
        ("let x=&mut *middle;", "let x=&mut *last;", "&mut *last"),
    ] {
        rejected(&SOURCE.replace(old, new), site, Failure::Begin);
    }
}

#[test]
fn temporary_structure_and_exact_loan_restoration_are_separate_obligations() {
    rejected(
        &SOURCE.replace(
            "a.next=right; b.prev=cursor;",
            "a.next=right; b.prev=middle;",
        ),
        "assert b.prev==cursor;",
        Failure::Check,
    );
    rejected(
        &SOURCE.replace("x.prev=empty; x.next=empty;", "x.next=empty;"),
        "assert x.prev==empty;",
        Failure::Check,
    );
    // In these mutants the final four assertions are absent, so only the
    // mandatory end-of-loan check can detect an incomplete restoration.
    let bare=SOURCE.replace("            assert a.next==middle; assert b.prev==middle;\n            assert x.prev==cursor; assert x.next==right;\n","");
    assert!(preview(&bare).is_checked());
    for (old, new) in [
        (
            "x.prev=cursor; x.next=right;",
            "x.prev=middle; x.next=right;",
        ),
        ("x.prev=cursor; x.next=right;", "x.prev=cursor;"),
        (
            "a.next=middle; b.prev=middle;",
            "a.next=right; b.prev=middle;",
        ),
        (
            "a.next=middle; b.prev=middle;",
            "a.next=middle; b.prev=right;",
        ),
        (
            "a.next=middle; b.prev=middle;",
            "a.next=middle; b.prev=middle; if seen==0 { a.next=right; }",
        ),
    ] {
        rejected(
            &bare.replace(old, new),
            "return root;\n        }\n        prior",
            Failure::Restore,
        );
    }
}

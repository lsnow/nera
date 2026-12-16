//! Review R4: reproducing a closed report is not permission to import it.
use super::*;
use nera::verifier::{
    relation::audit::RelationReplayCache,
    summary::{
        CallSummaryOutcome, Knowledge, SummaryState, SummaryValidationError, audit::SummaryAudit,
    },
};
use nera::{AbstractProvenance, InterfaceArtifactError, LoanActivity};

const LINKS: &str = include_str!("../../spec/cases/verify/owner-links.nera");

#[test]
fn review_r4_ineligible_programs_keep_the_generic_obligations_and_no_link_plan() {
    // Each addition leaves both call sites' links intact. None may turn facts
    // about this particular set of calls into a declared precondition.
    let cases = [
        LINKS.replace("main()->u64 {", "main()->u64 ensures result == 42; {"),
        format!("{LINKS}\nfn unused()->u64 {{return 1;}}"),
        LINKS.replace(
            "return first+second;",
            "if (first == 21) {return first+second;} else {return 0;}",
        ),
        format!(
            "{}\nfn recur(n:u64)->u64 {{return recur(n);}}",
            LINKS.replace("return first+second;", "return recur(first+second);")
        ),
    ];
    for source in cases {
        let output = frontend_checks::accepted("closed.nera", &source);
        let resolved = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&resolved, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
        let id = resolved
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "consume")
            .unwrap()
            .id;
        let consume = &report.functions()[&id];
        assert_ne!(consume.summary().state, SummaryState::Closed);
        assert_eq!(
            consume
                .cfg()
                .obligations()
                .iter()
                .filter(|o| matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && o.obligation().status() == ObligationStatus::Unknown)
                .count(),
            2
        );
    }
}

#[test]
fn review_r4_same_signature_links_and_result_do_not_authorize_a_changed_implementation() {
    let changed = NODES
        .replace("single(10)", "single(11)")
        .replace("single(12)", "single(11)");
    let build = |nodes: &str| {
        let session = fixture::session(nodes, APP);
        let analysis = session.analyze("app").unwrap();
        assert_eq!(
            analysis.interface_artifact(),
            Err(InterfaceArtifactError::Inconsistent(
                "opaque types are not part of artifact v1"
            ))
        );
        let checked = session.verify("app").unwrap();
        assert!(checked.checked_evidence_identity(&analysis).is_some());
        let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
        assert_eq!(
            nera::interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        (analysis, checked)
    };
    let (old, first) = build(NODES);
    let (new, second) = build(&changed);
    assert_ne!(old.implementation_identity(), new.implementation_identity());
    assert!(first.checked_evidence_identity(&new).is_none());
    assert!(second.checked_evidence_identity(&old).is_none());
    let resolved = new.frontend().vir().unwrap().resolve().unwrap();
    let original = first.verification().unwrap();
    let current = second.verification().unwrap();
    for (&id, function) in original.functions() {
        let one = function.summary();
        let two = current.functions()[&id].summary();
        assert_eq!(one.parameters, two.parameters);
        assert_eq!(one.results, two.results);
        assert_eq!(one.link_requirements, two.link_requirements);
        assert_eq!(
            one.validate_structure(&resolved, id, first.config()),
            Err(SummaryValidationError::Binding)
        );
    }
    let replay = RelationReplayCache::new(&resolved, second.config()).unwrap();
    assert!(!replay.accepts_summary_audit(&SummaryAudit::from_report(original)));
    assert!(replay.accepts_summary_audit(&SummaryAudit::from_report(current)));
}

#[test]
fn review_r4_replay_binds_each_site_dependency_effect_and_unproved_verdict() {
    let output = frontend_checks::accepted("links.nera", LINKS);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let config = nera::CfgAnalysisConfig::default();
    let report = nera::verify_program(&resolved, config).unwrap();
    let audit = SummaryAudit::from_report(&report);
    assert!(audit.memory_checked);
    let replay = RelationReplayCache::new(&resolved, config).unwrap();
    assert!(replay.accepts_summary_audit(&audit));
    let entry = resolved.runtime().entry;
    for mutation in 0..8 {
        let mut bad = audit.clone();
        let caller = bad
            .functions
            .iter_mut()
            .find(|f| f.function == entry)
            .unwrap();
        let s = &mut caller.summary;
        assert!(s.link_requirements.is_empty());
        let [one, two] = &mut s.call_uses[..] else {
            panic!()
        };
        assert_eq!(one.symbol, two.symbol);
        assert_ne!(one.observation.finding, two.observation.finding);
        match mutation {
            0 => two.observation.finding = one.observation.finding,
            1 => two.observation.dependency = Some(s.binding.clone()),
            2 => two.observation.worlds.clone_from(&one.observation.worlds),
            3 => two.observation.worlds.clear(),
            4 => two.outcome = CallSummaryOutcome::NotClosed,
            5 => {
                let Knowledge::Known(frees) = &mut two.observation.worlds[0].effects.may_free
                else {
                    panic!()
                };
                assert_eq!(frees.len(), 2);
                frees.clear();
            }
            6 => {
                s.dependencies.clear();
            }
            _ => {
                s.call_uses.pop();
            }
        }
        assert_ne!(bad, audit);
        assert!(!replay.accepts_summary_audit(&bad), "mutation {mutation}");
    }
    assert!(replay.accepts_summary_audit(&audit));
    // A different sufficient budget must still produce a different binding,
    // even when both runs reach the same fixed point and verdict.
    let mut larger = config;
    larger.summary_limits.max_iterations += 1;
    let other = nera::verify_program(&resolved, larger).unwrap();
    assert!(other.is_memory_checked_core0());
    assert!(!replay.accepts_summary_audit(&SummaryAudit::from_report(&other)));
    let mut limited = config;
    limited.summary_limits.max_iterations = 0;
    let fallback = nera::verify_program(&resolved, limited).unwrap();
    let mut failed = SummaryAudit::from_report(&fallback);
    assert!(!failed.memory_checked);
    let generic = RelationReplayCache::new(&resolved, limited).unwrap();
    // Matching an exact failure report is expected; it establishes no success.
    assert!(generic.accepts_summary_audit(&failed));
    assert!(!generic.accepts_summary_audit(&audit));
    assert!(!replay.accepts_summary_audit(&failed));
    failed.memory_checked = true;
    assert!(!generic.accepts_summary_audit(&failed));
}

#[test]
fn review_r4_a_conflicting_loan_prevents_publication_even_for_correct_links() {
    for owner in ["a", "b"] {
        let call = "let first=consume(b,a);";
        let source = LINKS.replace(
            call,
            &format!("let view=&mut *{owner}; {call} let seen=&raw mut *view;"),
        );
        let output = frontend_checks::accepted("loan.nera", &source);
        let resolved = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&resolved, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0());
        let main = &report.functions()[&resolved.runtime().entry];
        let site = source.find("consume(b,a)").unwrap();
        assert!(main.cfg().obligations().iter().any(|o| {
            o.finding().source_span().start() == site
                && matches!(
                    o.obligation().kind(),
                    K::LoanCompatible {
                        required: nera::AccessPermission::Write,
                        ..
                    }
                )
                && o.obligation().status() == ObligationStatus::Refuted
        }));
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
    }
}

#[test]
fn review_r4_refined_calls_preserve_an_unrelated_live_loan_and_its_real_allocation() {
    let app = APP
        .replace(
            "let chain=",
            "let other=make_item(7); let view=&mut *other; let chain=",
        )
        .replace(
            "let detached=",
            "let seen=&raw mut *view; let extra=drop_item(other); let detached=",
        );
    let analysis = fixture::session(NODES, &app).analyze("app").unwrap();
    let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let main = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == resolved.runtime().entry)
        .unwrap();
    let body = &report.functions()[&main.id];
    let mut framed = None;
    for symbol in ["forward::attach", "forward::detach"] {
        let (before, after) = call_boundary(main, body, symbol);
        let active = before
            .loans()
            .iter()
            .filter(|(_, loan)| loan.activity() == LoanActivity::Active)
            .collect::<Vec<_>>();
        let [(id, loan)] = active[..] else {
            panic!("expected one active loan at {symbol}")
        };
        let AbstractProvenance::Known(allocation) = loan.provenance() else {
            panic!()
        };
        assert_eq!(*framed.get_or_insert((*id, allocation)), (*id, allocation));
        assert_eq!(after.loan(*id), Some(loan));
        assert_eq!(
            after.allocation(allocation),
            Some(before.allocation(allocation).unwrap())
        );
        let call = body
            .summary()
            .call_uses
            .iter()
            .find(|c| c.symbol == symbol)
            .unwrap();
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        let [world] = call.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(world.entry_links.len(), 6);
        assert!(world.resources.iter().all(|r| r.allocation != allocation));
    }
    let (before_release, _) = call_boundary(main, body, "forward::drop_item");
    assert!(
        !before_release
            .loans()
            .values()
            .any(|loan| loan.activity() == LoanActivity::Active)
    );
}

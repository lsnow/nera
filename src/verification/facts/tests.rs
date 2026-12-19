use super::*;
use crate::{VirInstruction as I, VirSpecClauseOrigin, VirSpecClauseOwner};
use FactChange as C;
fn preview(text: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("trace.nera", text),
        Default::default(),
    )
}
#[test]
fn broken_fold_points_to_the_predicate_definition_not_just_the_action() {
    let src = include_str!("../../../spec/cases/verify/predicate-storage.nera")
        .replace("backing[0] = 5;", "backing[0] = 9;");
    let p = preview(&src);
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    let (i,d)=p.diagnostics().unwrap().iter().enumerate().find(|(_,d)|matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),crate::ResourceObligationKind::PredicateActionValid{..}))).unwrap();
    assert_eq!(
        d.advice().target,
        crate::verification::AdviceTarget::Implementation
    );
    assert!(d.advice().unchecked.contains("predicate"));
    let context = p.resource_context(i).unwrap();
    assert_eq!(
        context.sites[0].relation,
        ResourceRelation::PredicateDefinition
    );
    let pos = context.sites[0].position.unwrap();
    assert_eq!(pos.source, d.finding().source());
    assert!(src[pos.span.start()..pos.span.end()].contains("Slots"));
    assert!(pos.span.end() <= d.source_span().start());
    assert!(render_text(&p, TextReportMode::Explain).contains("PredicateDefinition"));
    assert!(p.resource_context(usize::MAX).is_none());
}
fn entry(p: &VerificationPreview) -> VirFunctionId {
    p.validated_unit().unwrap().as_unit().runtime.entry
}

#[test]
fn release_and_consumption_require_direct_changes_in_recorded_state() {
    let text = "fn main()->u64 {let p=alloc<u64>(1); *p=42; let n=*p; free(p); return n;}";
    let p = preview(text);
    assert!(p.is_checked());
    let f = entry(&p);
    let unit = p.validated_unit().unwrap().as_unit();
    let permission = unit.runtime.functions[0]
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|i| match i.instruction {
            I::Allocate {
                permission_result, ..
            } => Some(permission_result.id),
            _ => None,
        })
        .unwrap();
    let cfg = p.verification().unwrap().functions()[&f].cfg();
    let allocation = *cfg
        .blocks()
        .values()
        .flat_map(|b| b.instruction_conditional_states())
        .flat_map(|s| s.cases())
        .flat_map(|c| c.allocations().keys())
        .next()
        .unwrap();
    for (key, end) in [
        (FactKey::Value(permission), C::Consumed),
        (FactKey::Allocation(allocation), C::Released),
    ] {
        let trace = p.fact_trace(f, key).unwrap();
        assert!(!trace.truncated);
        assert_eq!(trace.events[0].change, C::Established);
        let event = trace
            .events
            .iter()
            .find(|e| e.change == end)
            .unwrap_or_else(|| panic!("{trace:?}"));
        let span = event.position.unwrap().span;
        assert!(text[span.start()..span.end()].contains("free"));
        assert_eq!(
            event.origin,
            unit.source_map.origin_at(event.location).map(|o| o.id)
        );
        assert!(event.last_operand_in_block);
    }
}

#[test]
fn loan_timeline_preserves_the_borrow_site_and_end() {
    let p = preview("fn main()->u64 {let mut n=1; let r=&mut n; *r=42; return n;}");
    assert!(p.is_checked());
    let trace = p
        .fact_trace(entry(&p), FactKey::Loan(VirLoanId::new(0)))
        .unwrap();
    assert!(
        trace
            .events
            .iter()
            .any(|e| e.change == C::Established && e.position.is_some()),
        "{trace:?}"
    );
    assert!(
        trace
            .events
            .iter()
            .any(|e| e.change == C::LoanEnded && e.position.is_some()),
        "{trace:?}"
    );
    assert!(!trace.truncated);
}

#[test]
fn edge_candidates_do_not_join_cases_or_create_false_consumption() {
    let p = preview("fn get(flag:bool)->u64 {let mut x=1; if flag {x=2;} else {x=3;} return x;}");
    assert!(p.is_checked());
    let f = entry(&p);
    let unit = p.validated_unit().unwrap().as_unit();
    let id = unit.runtime.functions[0]
        .blocks
        .iter()
        .find(|b| {
            matches!(b.terminator.terminator, crate::VirTerminator::Return { .. })
                && !b.parameters.is_empty()
        })
        .unwrap()
        .parameters[0]
        .id;
    let t = p.fact_trace(f, FactKey::Value(id)).unwrap();
    let inputs = t
        .events
        .iter()
        .filter(|e| matches!(e.change,C::ForwardCandidate{parameter,..} if parameter==id))
        .collect::<Vec<_>>();
    assert!(inputs.len() >= 2, "{t:?}");
    assert!(
        inputs
            .iter()
            .all(|e| e.before == FactState::Unobserved && e.after == FactState::Unobserved)
    );
    assert!(
        t.events
            .iter()
            .all(|e| !matches!(e.change, C::Consumed | C::Released))
    );
}

#[test]
fn outgoing_candidates_retain_both_branch_polarities() {
    let p = preview("fn get(flag:bool)->u64 {let mut x=1; if flag {x=2;} else {x=3;} return x;}");
    let f = entry(&p);
    let body = &p.validated_unit().unwrap().runtime().functions[0];
    let (condition, value) = body
        .blocks
        .iter()
        .find_map(|b| match &b.terminator.terminator {
            crate::VirTerminator::Branch {
                condition,
                then_target,
                else_target,
            } => {
                assert_eq!(then_target.arguments, else_target.arguments);
                Some((*condition, then_target.arguments[0]))
            }
            _ => None,
        })
        .unwrap();
    let trace = p.fact_trace(f, FactKey::Value(value)).unwrap();
    let edges = trace
        .events
        .iter()
        .filter_map(|e| match e.change {
            C::ForwardCandidate {
                edge, condition, ..
            } => Some((edge, condition)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        edges,
        [(0, Some((condition, true))), (1, Some((condition, false)))]
    );
}

#[test]
fn loop_source_truncation_cannot_be_mistaken_for_complete_evidence() {
    let p = preview("fn main()->u64 {let mut i=0; while i<3 {invariant i==0; i=i+1;} return i;}");
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    let mut groups = p
        .diagnostics()
        .unwrap()
        .iter()
        .flat_map(VerifierDiagnostic::fact_sources);
    assert!(groups.any(|g|g.truncated && matches!(g.scope,FactSourceScope::Query{edge:Some(_),..})),"{:?}",p.diagnostics());
    assert!(render_text(&p, TextReportMode::Explain).contains("[sources truncated]"));
}

#[test]
fn failed_index_tracks_the_checked_value_but_not_a_unique_cause() {
    let p = preview("fn get(i:usize)->u64 { let a=[42]; let j=i+1usize; return a[j]; }");
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    let before = p.clone();
    let d = p
        .diagnostics()
        .unwrap()
        .iter()
        .find(|d| d.reason() == DiagnosticReason::Bounds && d.fact_key().is_some())
        .unwrap();
    let t = p.fact_trace(d.function(), d.fact_key().unwrap()).unwrap();
    assert!(
        t.events
            .iter()
            .any(|e| matches!(e.change, C::InputCandidate(_)))
    );
    assert!(t.events.iter().any(
        |e| e.operand && crate::VerifierFindingSite::Runtime(e.location) == d.finding().site()
    ));
    let groups = d.fact_sources().collect::<Vec<_>>();
    assert!(!groups.is_empty());
    for (group, q) in groups.iter().zip(d.relation_queries()) {
        assert_eq!(group.site, q.finding);
        assert_eq!(group.case, q.case_ordinal);
        assert_eq!(group.truncated, q.sources_truncated);
        assert_eq!(group.candidates, q.sources);
        assert_eq!(
            group.scope,
            FactSourceScope::Query {
                edge: q.edge_ordinal,
                query: q.query_ordinal
            }
        );
    }
    let output = render_text(&p, TextReportMode::Explain);
    assert!(output.contains("candidate sources (not premises)"));
    assert!(output.contains("[last operand in block]"));
    assert!(output.contains("InputCandidate"));
    assert!(!render_text(&p, TextReportMode::Summary).contains("fact trace for"));
    assert_eq!(output, render_text(&p, TextReportMode::Explain));
    assert_eq!(before, p);
}

#[test]
fn missing_or_mixed_observations_do_not_establish_invalidation() {
    use FactState as S;
    let active = S::Loan(LoanActivity::Active);
    assert_eq!(
        trace::change(active, S::Divergent, false),
        Some(C::Uncertain)
    );
    assert_eq!(trace::change(active, S::Unobserved, false), Some(C::Lost));
    assert_eq!(
        trace::change(
            S::Loan(LoanActivity::MaybeActive),
            S::Loan(LoanActivity::Ended),
            false
        ),
        Some(C::Uncertain)
    );
    let p = preview("fn main( {");
    assert!(p.fact_declarations().is_none());
    assert!(
        p.fact_trace(VirFunctionId::new(0), FactKey::Value(VirValueId::new(0)))
            .is_none()
    );
}

#[test]
fn bounded_trace_cannot_report_a_false_last_use() {
    let p = preview(&format!(
        "fn check(x:bool)->bool {{ {} return x; }}",
        "assert x;".repeat(140)
    ));
    let key = FactKey::Value(
        p.validated_unit().unwrap().as_unit().runtime.functions[0].blocks[0].parameters[0].id,
    );
    let t = p.fact_trace(entry(&p), key).unwrap();
    assert!(t.truncated);
    assert_eq!(t.events.len(), 128);
    assert!(!t.events.iter().any(|e| e.last_operand_in_block));
}

#[test]
fn call_result_links_to_the_actual_observation() {
    let p =
        preview("fn main()->u64 {return f(7);} fn f(x:u64)->u64 ensures result==x; {return x;}");
    assert!(p.is_checked());
    let f = entry(&p);
    let body = p
        .validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|b| b.id == f)
        .unwrap();
    let result = body
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|i| match &i.instruction {
            I::Call { results, .. } => Some(results[0].id),
            _ => None,
        })
        .unwrap();
    let t = p.fact_trace(f, FactKey::Value(result)).unwrap();
    let calls = &p.verification().unwrap().functions()[&f]
        .summary()
        .call_uses;
    assert!(t.events.iter().any(|e|matches!(e.change,C::CallResult{observation,case,outcome:crate::verifier::summary::CallSummaryOutcome::Applied,mapping_loss:None} if calls[observation].observation.case_ordinal==case && calls[observation].symbol=="f")),"{t:?}");
}

#[test]
fn failed_call_names_the_actual_contract_clause() {
    let text = "fn main()->u64 {return f(7);} fn f(x:u64)->u64 requires x<=6; {return x;}";
    let p = preview(text);
    let id = p
        .diagnostics()
        .unwrap()
        .iter()
        .find_map(VerifierDiagnostic::checked_clause)
        .unwrap();
    let source = p
        .fact_declarations()
        .unwrap()
        .find(|s| matches!(s.declaration,FactDeclaration::Clause(c) if c.id==id))
        .unwrap();
    let span = source.position.unwrap().span;
    assert!(text[span.start()..span.end()].contains("x<=6"));
    assert!(render_text(&p, TextReportMode::Explain).contains("checked declaration:"));
}

#[test]
fn declared_inferred_and_predicate_sources_are_not_interchangeable() {
    let explicit = include_str!("../../../spec/cases/verify/loop-arena-initialize.nera");
    let auto = explicit
        .lines()
        .filter(|l| !l.trim_start().starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n");
    for (source, inferred) in [(explicit, false), (auto.as_str(), true)] {
        let p = preview(source);
        assert!(p.is_checked());
        let mut seen = false;
        for record in p.fact_declarations().unwrap() {
            if let FactDeclaration::Clause(c) = record.declaration
                && matches!(c.owner, VirSpecClauseOwner::LoopInvariant(_))
            {
                assert_eq!(
                    matches!(c.origin, VirSpecClauseOrigin::InferredLoop { .. }),
                    inferred
                );
                assert!(record.position.is_some());
                seen = true;
            }
        }
        assert!(seen);
    }
    let p = preview(include_str!(
        "../../../spec/cases/verify/predicate-arena-reserve.nera"
    ));
    assert_eq!(
        p.fact_declarations()
            .unwrap()
            .filter(|d| matches!(d.declaration, FactDeclaration::Action(_)))
            .count(),
        8
    );
    assert_eq!(
        p.fact_declarations()
            .unwrap()
            .filter(|d| matches!(d.declaration, FactDeclaration::Interface(_)))
            .count(),
        6
    );
}

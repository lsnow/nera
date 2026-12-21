//! Distinguish a raw cyclic region from the optional pool-based encoding.
#[path = "support/graph.rs"]
mod fixture;
use ObligationStatus::{Refuted, Unknown};
use ResourceObligationKind as K;
use fixture::*;
use nera::{
    session::CompilerSession,
    verification::{DiagnosticCheck, costs::measure},
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};

#[test]
fn arbitrary_laps_preserve_the_closed_region_and_link_without_representation() {
    let compiler = CompilerSession::new(db(&[("graph", GRAPH)]), Default::default()).unwrap();
    let (provider, measurement) = measure(|| compiler.verify_provider("graph").unwrap());
    eprintln!(
        "provider {:?} {measurement:?}",
        provider.verification_cost()
    );
    let summary = provider.root().summary();
    assert!(summary.module().types.is_empty() && summary.contracts().predicates.is_empty());
    let [operation] = summary.module().functions.as_slice() else {
        panic!()
    };
    assert_eq!(
        summary.contracts().functions[&operation.identity]
            .ensures
            .len(),
        1
    );
    let effects = &provider.root().effects()[&operation.identity];
    assert!(
        effects.may_read.is_empty() && effects.may_write.is_empty() && effects.may_free.is_empty()
    );
    for (n, answer) in CASES {
        let client = app(n);
        let caller =
            CompilerSession::modules(db(&[("app", &client)]), Default::default(), "app::main")
                .unwrap();
        let proof = caller.verify_caller("app", &[provider.root()]).unwrap();
        assert_eq!(proof.calls().len(), 1);
        assert_eq!(proof.calls()[0].target, operation.identity);
        let session = full(GRAPH, &client);
        let linked = session.link_application(&proof, &[], &[&provider]).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            &[VirRuntimeValue::U64(answer)]
        );
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().state == SummaryState::Closed
            && f.summary().audit_complete));
        let core = report
            .functions()
            .values()
            .find(|f| f.summary().call_uses.is_empty())
            .unwrap();
        let cfg = core.cfg();
        for edge in [false, true] {
            assert!(cfg.obligations().iter().any(|o|matches!(o.obligation().kind(),K::LoopInvariantEstablished{back_edge,..} if back_edge==edge) && o.obligation().is_proven()));
        }
        assert!(cfg.obligations().iter().any(|o| matches!(
            o.obligation().kind(),
            K::LoopResourcesPreserved { .. }
        ) && o.obligation().is_proven()));
        let [exit] = cfg.returns() else { panic!() };
        assert_eq!(exit.state().predicate_instance_count(), 0);
        assert_eq!(exit.state().allocations().len(), 3);
        assert!(exit.state().allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
        if n == 3 {
            linked.replay(&session).unwrap();
            let (v, m) = measure(|| session.verify("app").unwrap());
            assert_eq!(m.work.link_rounds, 0);
            let analysis = session.analyze("app").unwrap();
            let costs = analysis.source_costs().unwrap();
            assert_eq!(
                (
                    costs["app"].contracts(),
                    costs["app"].actions,
                    costs["app"].lifetimes
                ),
                (0, 0, 0)
            );
            eprintln!(
                "source {costs:?}\nretained {:?}\nwork {m:?}",
                v.verification_costs()
            );
        }
    }
}

#[test]
fn a_saved_coordinate_does_not_follow_a_reused_slot() {
    let session = handles();
    let (v, m) = measure(|| session.verify("handles").unwrap());
    assert!(v.is_checked());
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let client = report
        .functions()
        .values()
        .find(|f| !f.summary().call_uses.is_empty())
        .unwrap();
    // One runtime site may apply the same summary in multiple worlds.
    let entry = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == "handles::main")
        .unwrap();
    assert_eq!(
        entry
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i.instruction, VirInstruction::Call { .. }))
            .count(),
        11
    );
    assert!(client.summary().call_uses.len() >= 11);
    assert!(
        client
            .summary()
            .call_uses
            .iter()
            .all(|c| c.outcome == CallSummaryOutcome::Applied)
    );
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        &[VirRuntimeValue::U64(42)]
    );
    let analysis = session.analyze("handles").unwrap();
    let costs = analysis.source_costs().unwrap();
    assert_eq!(
        (
            costs["handles"].contracts(),
            costs["handles"].actions,
            costs["handles"].lifetimes
        ),
        (0, 0, 0)
    );
    eprintln!(
        "source {costs:?}\nretained {:?}\nwork {m:?}",
        v.verification_costs()
    );
}

#[test]
fn raw_selection_and_stale_arguments_cannot_select_an_owner() {
    for (from, to, target, message) in [
        (
            "assert target==z;",
            "assert target==z; let view=&mut *target; let v=view.value;",
            "&mut *target",
            "one unambiguous existing Own carrier",
        ),
        (
            "unfold Edge(a,y,y);",
            "unfold Edge(a,y,z);",
            "unfold Edge(a,y,z);",
            "arguments changed within source region",
        ),
    ] {
        let source = GRAPH.replacen(from, to, 1);
        let at = source.rfind(target).unwrap();
        let v = full(&source, APP).verify("app").unwrap();
        assert!(v.verification().is_none());
        assert!(
            v.frontend_issues()
                .iter()
                .any(|i| i.diagnostic().message().contains(message)
                    && i.diagnostic().primary_span().unwrap().start() == at)
        );
    }
}

#[test]
fn changed_layout_and_reversed_equalities_still_require_each_actual_edge() {
    let source = GRAPH
        .replace(
            "value:u64, arc:ptr<Vertex>, jump:ptr<Vertex>",
            "jump:ptr<Vertex>, value:u64, arc:ptr<Vertex>",
        )
        .replace("v.arc == stop", "stop == v.arc")
        .replace("v.jump == dest", "dest == v.jump")
        .replace("Vertex", "Cell")
        .replace("Edge", "Links")
        .replace("jump", "shortcut");
    let v = full(&source, APP).verify("app").unwrap();
    assert!(v.is_checked());
    assert!(
        v.verification()
            .unwrap()
            .functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
}

#[test]
fn rejected_actions_cannot_publish_a_walk_even_for_a_zero_lap_client() {
    enum Failure {
        Edge,
        Check,
        Live,
        Released,
        Loan,
        Frame,
        Cleanup,
    }
    use Failure::*;
    for (from, to, target, status, reason) in [
        ("a.jump=y;", "a.jump=x;", "fold Edge(a,y,y);", Unknown, Edge),
        ("b.jump=x;", "b.jump=z;", "fold Edge(b,x,x);", Unknown, Edge),
        (
            "assert next==y;",
            "assert next==x;",
            "assert next==x;",
            Unknown,
            Check,
        ),
        (
            "let first=a.value;",
            "let first=a.value; a.value=9;",
            "invariant i<=rounds;",
            Unknown,
            Frame,
        ),
        (
            "let first=a.value;",
            "let first=a.value; let alias=&mut *a; let conflict=a.jump; let observed=alias.value;",
            "a.jump; let observed",
            Refuted,
            Loan,
        ),
        (
            "a.jump=y;",
            "let v=&mut *a; a.jump=y; let t=v.value;",
            "a.jump=y;",
            Refuted,
            Loan,
        ),
        ("free(c);", "", "finish Edge(c,home,y);", Unknown, Edge),
        (
            "assert a.arc==y;",
            "let dead=c.value; assert a.arc==y;",
            ".value; assert a.arc",
            Refuted,
            Live,
        ),
        (
            "free(b);",
            "free(b); free(b);",
            "free(b); finish",
            Refuted,
            Released,
        ),
        ("finish Edge(b,x,x);", "", "return sum;", Refuted, Cleanup),
        (
            "b.arc=null<Vertex>();",
            "b.arc=x;",
            "assert b.arc==null",
            Refuted,
            Check,
        ),
    ] {
        let lib = GRAPH.replacen(from, to, 1);
        assert_ne!(lib, GRAPH);
        let at = lib.find(target).unwrap();
        let v = full(&lib, &app(0)).verify("app").unwrap();
        assert!(!v.is_checked());
        let report = v.verification().unwrap();
        let id = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.name == "graph::walk")
            .unwrap()
            .id;
        assert!(
            report.diagnostics().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.function() == id
                    && d.source_span().start() == at
                    && d.status() == status
                    && matches!(
                        (&reason, o.kind()),
                        (Edge, K::PredicateActionValid { .. })
                            | (Check, K::CheckTrue { .. })
                            | (Live, K::AllocationLive { .. })
                            | (Released, K::ObjectAllocationLive { .. })
                            | (Loan, K::LoanCompatible { .. })
                            | (Frame, K::LoopResourcesPreserved { .. })
                            | (
                                Cleanup,
                                K::PredicateBoundaryRestored {
                                    function_exit: true,
                                    ..
                                }
                            )
                    )
            }),
            "{from} {to} {target} {at} {:?}",
            report.diagnostics()
        );
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "graph::walk" && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}

//! Intrusive lists, scalar exports and independently verified sealed packages.
#[path = "intrusive/acceptance.rs"]
mod acceptance;
#[path = "support/composition.rs"]
mod composition;
#[path = "intrusive/conditional.rs"]
mod conditional;
#[path = "intrusive/double.rs"]
mod double_tests;
#[path = "intrusive/enclosed.rs"]
mod enclosed_tests;
#[path = "support/intrusive.rs"]
mod fixture;
#[path = "intrusive/inferred.rs"]
mod inferred;
#[path = "intrusive/package.rs"]
mod package_tests;
#[path = "support/parent_tree.rs"]
mod parent_tree;
#[path = "intrusive/positions.rs"]
mod positions;
#[path = "intrusive/relocate.rs"]
mod relocate_tests;
#[path = "intrusive/search.rs"]
mod search_tests;
#[path = "intrusive/sequence.rs"]
mod sequence;
#[path = "intrusive/splice.rs"]
mod splice_tests;
#[path = "intrusive/stream.rs"]
mod stream_tests;
#[path = "intrusive/transport_review.rs"]
mod transport_review;
#[path = "intrusive/tree_baseline.rs"]
mod tree_baseline;
#[path = "intrusive/tree_destroy.rs"]
mod tree_destroy;
#[path = "intrusive/tree_empty.rs"]
mod tree_empty;
#[path = "intrusive/tree_factory.rs"]
mod tree_factory;
#[path = "intrusive/tree_graft.rs"]
mod tree_graft;
#[path = "intrusive/tree_move.rs"]
mod tree_move;
#[path = "intrusive/tree_product.rs"]
mod tree_product;
#[path = "intrusive/tree_public.rs"]
mod tree_public;
#[path = "intrusive/tree_walk.rs"]
mod tree_walk;
use ObligationStatus::{Refuted, Unknown};
use ResourceObligationKind as K;
use fixture::*;
use nera::{
    session::{CallerError, CompilerSession, VerifiedProvider},
    verification::{self, DiagnosticCheck, costs::measure},
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};
fn provider(source: &str) -> VerifiedProvider {
    CompilerSession::new(db(&[("queue", source)]), Default::default())
        .unwrap()
        .verify_provider("queue")
        .unwrap()
}
fn caller(source: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("app", source)]), Default::default(), "app::main").unwrap()
}
fn run(unit: &ValidatedVirUnit) -> u64 {
    let r = interpret(unit.resolve().unwrap().runtime()).unwrap();
    let [VirRuntimeValue::U64(n)] = r.values() else {
        panic!()
    };
    *n
}
#[test]
fn all_removal_paths_are_checked_without_the_entry_literal() {
    let (p, m) = measure(|| provider(LIB));
    eprintln!("provider {:?} {m:?}", p.verification_cost());
    assert_eq!(p.verified_function_count(), 1);
    let public = p.root().summary();
    assert!(public.module().types.is_empty());
    assert!(public.contracts().predicates.is_empty());
    assert_eq!(public.module().functions.len(), 1);
    let key = &public.module().functions[0].identity;
    assert_eq!(public.contracts().functions[key].ensures.len(), 4);
    let effects = &p.root().effects()[key];
    assert!(
        effects.may_read.is_empty() && effects.may_write.is_empty() && effects.may_free.is_empty()
    );
    for (index, expected, _) in CASES {
        let app = client(index);
        let cs = caller(&app);
        let proof = cs.verify_caller("app", &[p.root()]).unwrap();
        assert_eq!(proof.verified_function_count(), 1);
        assert_eq!(proof.calls().len(), 1);
        assert_eq!(&proof.calls()[0].target, key);
        let compiler = full(LIB, &app);
        let linked = compiler.link_application(&proof, &[], &[&p]).unwrap();
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().state == SummaryState::Closed
            && f.summary().audit_complete));
        assert_eq!(run(linked.validated_unit()), expected);
        if index == 2 {
            linked.replay(&compiler).unwrap();
            let (v, work) = measure(|| compiler.verify("app").unwrap());
            assert_eq!(work.work.link_rounds, 0);
            let analysis = compiler.analyze("app").unwrap();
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
                "source {costs:?}\nretained {:?}\nwork {work:?}",
                v.verification_costs()
            );
            let f = report
                .functions()
                .values()
                .find(|f| f.summary().call_uses.is_empty())
                .unwrap();
            let answers = f
                .cfg()
                .returns()
                .iter()
                .map(|r| {
                    assert_eq!(r.state().predicate_instance_count(), 0);
                    assert_eq!(r.state().allocations().len(), 5);
                    for alloc in r.state().allocations().values() {
                        assert_eq!(
                            (alloc.liveness(), alloc.ownership()),
                            (LivenessState::Dead, OwnershipState::Unowned)
                        );
                    }
                    let [AbstractValue::U64(n)] = r.values() else {
                        panic!()
                    };
                    n.exact_value().unwrap()
                })
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(answers, [17, 23, 42].into());
        }
    }
}
#[test]
fn word_imports_neither_erase_argument_evaluation_nor_share_result_witnesses() {
    let p = provider(LIB);
    for arg in ["1usize", "1+1", "true", "missing", "2,2", "remove(2)"] {
        let app = APP.replace("remove(2)", &format!("remove({arg})"));
        assert!(
            matches!(
                caller(&app).verify_caller("app", &[p.root()]),
                Err(CallerError::Unsupported(
                    "expected a bound word call with a u64 literal"
                ))
            ),
            "{arg}"
        );
    }
    for statement in [
        "assert value==42;",
        "let other=remove(2); assert value==other;",
    ] {
        let app = APP.replace("return value;", &format!("{statement} return value;"));
        let Err(CallerError::Unproved(ds)) = caller(&app).verify_caller("app", &[p.root()]) else {
            panic!("{statement}")
        };
        assert!(ds.iter().any(|d|d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
    }
    let constrained =
        provider("module queue; pub fn remove(x:u64)->u64 requires x<=1; {return x;}");
    assert!(
        matches!(caller(APP).verify_caller("app",&[constrained.root()]),Err(CallerError::Import(name)) if name=="remove")
    );
}
#[test]
fn a_wrong_neighbour_in_an_unexecuted_arm_rejects_the_producer() {
    for (old, bad, site) in [
        (
            "tail.prev=pn1;",
            "tail.prev=end;",
            "fold Span(tail,end,n1,z);",
        ),
        (
            "n2.prev=phead;",
            "n2.prev=pn1;",
            "fold Span(n2,end,head,z);",
        ),
        ("n3.prev=pn1;", "n3.prev=pn2;", "fold Span(n3,end,n1,z);"),
        (
            "n2.next=ptail; tail.prev=pn2; n3.prev=end;",
            "n2.next=pn3; tail.prev=pn2; n3.prev=end;",
            "fold Span(tail,end,n2,z);",
        ),
    ] {
        let lib = LIB.replace(old, bad);
        assert_ne!(lib, LIB);
        let v = full(&lib, APP).verify("app").unwrap();
        assert!(!v.is_checked());
        let r = v.verification().unwrap();
        let id = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.name == "queue::remove")
            .unwrap()
            .id;
        let offset = lib.find(bad).unwrap();
        let at = offset + lib[offset..].find(site).unwrap();
        assert!(r.diagnostics().iter().any(|d|d.function()==id && d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))),"{old}");
        assert!(
            r.functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "queue::remove" && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}
fn preview(src: &str) -> verification::VerificationPreview {
    verification::verify_source(
        &SourceFile::from_text("transfer.nera", src),
        Default::default(),
    )
}
#[path = "support/attachment.rs"]
mod attachment;
#[path = "intrusive/consume.rs"]
mod consume;
#[path = "intrusive/cuts.rs"]
mod cuts;
#[path = "intrusive/drain.rs"]
mod drain;
#[path = "support/membership.rs"]
mod edit_cases;
#[path = "intrusive/extract.rs"]
mod extract;
#[path = "support/extraction.rs"]
mod extraction;
#[path = "support/extraction_move.rs"]
mod extraction_move;
#[path = "support/extraction_sealed.rs"]
mod extraction_sealed;
#[path = "intrusive/induction.rs"]
mod induction;
#[path = "intrusive/member_errors.rs"]
mod member_errors;
#[path = "intrusive/members.rs"]
mod membership;
#[path = "intrusive/recover.rs"]
mod recover;
#[path = "support/recovery.rs"]
mod recovery;
#[path = "intrusive/recursive.rs"]
mod recursive_extraction;
#[path = "support/reinsert.rs"]
mod reinsert_case;
#[path = "support/segment_drain.rs"]
mod segment_drain;
#[path = "support/segment_window.rs"]
mod segment_window;
#[path = "intrusive/step.rs"]
mod step;
#[path = "support/successor.rs"]
mod successor;
#[path = "intrusive/successor.rs"]
mod successor_calls;
#[path = "intrusive/attachment.rs"]
mod transport;
#[path = "intrusive/walk.rs"]
mod walk;
#[path = "intrusive/window.rs"]
mod window;

#[test]
fn same_live_allocation_can_change_lists_twice() {
    let v = preview(TRANSFER);
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 43);
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let f = report.functions().values().next().unwrap();
    assert_eq!(f.summary().state, SummaryState::Closed);
    let [exit] = f.cfg().returns() else { panic!() };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    assert_eq!(exit.state().allocations().len(), 7);
    assert!(
        exit.state().allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
}
#[test]
fn transfer_requires_the_detached_owner_both_links_and_exclusive_access() {
    for (from, to, site, status, check) in [
        (
            "back.prev=pn2;",
            "",
            "fold Span(back,stop,n2,last);",
            Unknown,
            0,
        ),
        (
            "front.next=pn2;",
            "front.next=pn1;",
            "fold Span(back,stop,n2,last);",
            Unknown,
            0,
        ),
        (
            "n2.value=answer+1;",
            "let loan=&mut *n2; free(n2);let seen=loan.value;",
            "free(n2);",
            Refuted,
            1,
        ),
        ("free(n2);", "free(n2); free(n2);", "free(n2);", Refuted, 3),
        ("n2.value=answer+1;", "free(n2);", ".prev", Refuted, 2),
        ("n2.value=answer+1;", "free(n1);", "free(n1);", Refuted, 3),
        (
            "finish Span(front,stop,stop,last);",
            "",
            "return total;",
            Refuted,
            4,
        ),
    ] {
        let src = TRANSFER.replace(from, to);
        let start = TRANSFER.find(from).unwrap() + if from == "free(n2);" { from.len() } else { 0 };
        let at = start + src[start..].find(site).unwrap();
        let v = preview(&src);
        assert!(!v.is_checked(), "{from}");
        let diagnostics = v.verification().unwrap().diagnostics();
        assert!(
            diagnostics.iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == at
                    && d.status() == status
                    && matches!(
                        (check, o.kind()),
                        (0, K::PredicateActionValid { .. })
                            | (1, K::LoanCompatible { .. })
                            | (2, K::AllocationLive { .. })
                            | (3, K::PermissionAvailable { .. })
                            | (
                                4,
                                K::PredicateBoundaryRestored {
                                    function_exit: true,
                                    ..
                                }
                            )
                    )
            }),
            "{to} {site} {at} {diagnostics:?}"
        );
    }
}

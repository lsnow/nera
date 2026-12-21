//! Stage 9.2. Compare the ordinary module contracts to the stronger finite
//! free-list induction in `shapes`. These are not interchangeable claims.
#[path = "support/pool.rs"]
mod fixture;
#[path = "pool/rejections.rs"]
mod rejections;
#[path = "pool/shapes.rs"]
mod shapes;
use fixture::*;
use nera::{
    interface_contract::EffectTarget,
    session::CompilerSession,
    source::SourceDatabase,
    verification::{DiagnosticCheck, costs::measure},
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};
fn provider(lib: &str) -> CompilerSession {
    CompilerSession::new(
        SourceDatabase::new(vec![input("pool", lib)]).unwrap(),
        Default::default(),
    )
    .unwrap()
}
fn run(unit: &ValidatedVirUnit) -> u64 {
    let result = interpret(unit.resolve().unwrap().runtime()).unwrap();
    let [VirRuntimeValue::U64(value)] = result.values() else {
        panic!()
    };
    *value
}
#[test]
fn provider_distinguishes_result_storage_from_pool_and_ticket_inputs() {
    use EffectTarget::{Fresh, Parameter, ResultBuffer};
    let compiler = provider(LIB);
    let (proof, measured) = measure(|| compiler.verify_provider("pool").unwrap());
    eprintln!("provider {:?} {measured:?}", proof.verification_cost());
    assert_eq!(proof.verified_function_count(), 7);
    assert_eq!(proof.root().effects().len(), 6);
    for (key, e) in proof.root().effects() {
        let InterfaceDeclarationIdentity::Named { name, .. } = key else {
            panic!()
        };
        let (read, write, free) = match name.as_str() {
            "create" => (vec![], vec![Fresh], vec![]),
            "take" => (
                vec![Parameter(0)],
                vec![Parameter(0), ResultBuffer(0)],
                vec![],
            ),
            "put" => (vec![Parameter(0), Parameter(1)], vec![Parameter(0)], vec![]),
            "get" => (vec![Parameter(0), Parameter(1)], vec![], vec![]),
            "swap" => (
                vec![Parameter(0), Parameter(1), Parameter(2)],
                vec![Parameter(0)],
                vec![],
            ),
            "destroy" => (vec![], vec![], vec![Parameter(0)]),
            _ => panic!(),
        };
        assert!(e.may_read.iter().copied().eq(read));
        assert!(e.may_write.iter().copied().eq(write));
        assert!(e.may_free.iter().copied().eq(free));
    }
    // Issuance and a known result footprint do not turn a by-value ticket
    // into an authorized owner or slice operation for a source-free client.
    let src = APP.replace("use pool::Ticket;", "");
    let db = SourceDatabase::new(vec![input("app", &src)]).unwrap();
    let caller = CompilerSession::modules(db, Default::default(), "app::main").unwrap();
    assert!(matches!(caller.verify_caller("app", &[proof.root()]),
        Err(nera::session::CallerError::Import(name)) if name=="take"));
}
#[test]
fn clients_use_only_closed_operations_and_no_representation_annotations() {
    for (entry, _, _) in CASES {
        let compiler = full(LIB, APP, entry);
        let (v, m) = measure(|| compiler.verify("app").unwrap());
        assert!(v.is_checked());
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        let unit = v.validated_unit().unwrap();
        assert_eq!(report.functions().len(), 11);
        for f in &unit.as_unit().runtime.functions {
            let body = &report.functions()[&f.id];
            let summary = body.summary();
            assert!(body.is_verified());
            if f.name.starts_with("pool::") {
                assert_eq!(summary.state, SummaryState::Closed);
                assert!(summary.audit_complete);
            } else {
                assert!(!summary.call_uses.is_empty());
                for call in &summary.call_uses {
                    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
                    assert!(call.symbol.starts_with("pool::"));
                    let target = unit
                        .as_unit()
                        .runtime
                        .functions
                        .iter()
                        .find(|b| b.name == call.symbol)
                        .unwrap();
                    assert_eq!(
                        call.observation.dependency.as_ref(),
                        Some(&report.functions()[&target.id].summary().binding)
                    );
                }
            }
        }
        if entry == "app::main" {
            let a = compiler.analyze("app").unwrap();
            let source = a.source_costs().unwrap();
            assert!(source.values().all(|s| s.lifetimes == 0));
            assert_eq!(
                (source["app"].annotation_lines, source["app"].actions),
                (0, 0)
            );
            assert!(!m.truncated);
            eprintln!(
                "source {source:?}\nretained {:?}\nmeasured {m:?}",
                v.verification_costs()
            );
        }
        assert_eq!(run(unit), 42, "{entry}");
    }
}

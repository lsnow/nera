//! Stage 9.3: allocation effects, physical isolation and actual clients.
#[path = "support/buddy.rs"]
mod fixture;
#[path = "buddy/loans.rs"]
mod loans;
#[path = "buddy/rejections.rs"]
mod rejections;
#[path = "buddy/transitions.rs"]
mod transitions;
use fixture::*;
use nera::{
    session::CompilerSession,
    source::SourceDatabase,
    verification::{DiagnosticCheck, VerificationPreview, costs::measure},
    verifier::summary::*,
    *,
};
fn provider(lib: &str) -> CompilerSession {
    CompilerSession::new(
        SourceDatabase::new(vec![input("buddy", lib)]).unwrap(),
        Default::default(),
    )
    .unwrap()
}
fn function<'a>(
    v: &'a VerificationPreview,
    name: &str,
) -> (&'a VirFunction, &'a FunctionVerification) {
    let f = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap();
    (f, &v.verification().unwrap().functions()[&f.id])
}
fn worlds(f: &FunctionVerification) -> impl Iterator<Item = &ReturnWorld> {
    let Knowledge::Known(alts) = &f.summary().normal_returns else {
        panic!()
    };
    assert!(alts.iter().any(|a| !a.worlds.is_empty()));
    alts.iter().flat_map(|a| &a.worlds)
}
fn text(s: &str, span: ByteSpan) -> &str {
    &s[span.start()..span.end()]
}
fn input_name(parameter: usize) -> ResourceName {
    ResourceName::Input {
        parameter,
        payload_offsets: vec![],
    }
}
fn run(unit: &ValidatedVirUnit) -> u64 {
    let r = interpret(unit.resolve().unwrap().runtime()).unwrap();
    let [VirRuntimeValue::U64(n)] = r.values() else {
        panic!()
    };
    *n
}
#[test]
fn only_backing_creation_and_destruction_transfer_heap_ownership() {
    use interface_contract::EffectTarget::{Fresh, Parameter, ResultBuffer};
    let c = provider(LIB);
    let (p, m) = measure(|| c.verify_provider("buddy").unwrap());
    eprintln!("provider {:?} {m:?}", p.verification_cost());
    assert_eq!(
        (p.verified_function_count(), p.root().effects().len()),
        (5, 5)
    );
    for (key, e) in p.root().effects() {
        let InterfaceDeclarationIdentity::Named { name, .. } = key else {
            panic!()
        };
        let (read, write, free) = match name.as_str() {
            "create" => (vec![], vec![Fresh], vec![]),
            "allocate" => (
                vec![Parameter(0)],
                vec![Parameter(0), ResultBuffer(0)],
                vec![],
            ),
            "view" => (vec![Parameter(0), Parameter(1)], vec![], vec![]),
            "deallocate" => (vec![Parameter(0), Parameter(1)], vec![Parameter(0)], vec![]),
            "destroy" => (vec![], vec![], vec![Parameter(0)]),
            _ => panic!(),
        };
        assert!(e.may_read.iter().copied().eq(read));
        assert!(e.may_write.iter().copied().eq(write));
        assert!(e.may_free.iter().copied().eq(free));
    }
    let v = full(LIB, transitions::COLD, "app::main")
        .verify("app")
        .unwrap();
    assert!(v.is_checked());
    for w in worlds(function(&v, "buddy::create").1) {
        let r = w
            .resources
            .iter()
            .find(|r| matches!(r.name, ResourceName::Fresh(_)))
            .unwrap();
        assert_eq!(
            (r.liveness, r.ownership, r.size, r.alignment),
            (LivenessState::Live, OwnershipState::Owned, 64, 8)
        );
        let all = ByteRange::new(0, 64).unwrap();
        assert!(r.initialization.initialized().contains(all));
        assert!(w.values.iter().any(|v|matches!(&v.value,SummaryValue::Permission(q) if q.resource==Knowledge::Known(r.name.clone()) && q.range==SummaryRange::Exact(all) && q.authority==SummaryAuthority::Owner && q.free==FreeCapability::Yes)));
    }
    for w in worlds(function(&v, "buddy::destroy").1) {
        let r = w
            .resources
            .iter()
            .find(|r| r.name == input_name(0))
            .unwrap();
        assert_eq!(
            (r.liveness, r.ownership),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
        assert_eq!(w.effects.may_free, Knowledge::Known(vec![input_name(0)]));
    }
}
#[test]
fn real_clients_only_consume_closed_operations() {
    for (entry, _, _) in CASES {
        let compiler = full(LIB, APP, entry);
        let (v, m) = measure(|| compiler.verify("app").unwrap());
        assert!(v.is_checked(), "{entry}: {:?}", v.outcome());
        let r = v.verification().unwrap();
        let unit = v.validated_unit().unwrap();
        assert!(r.trust_report().entries().is_empty());
        assert_eq!(r.functions().len(), 12);
        for f in &unit.as_unit().runtime.functions {
            let body = &r.functions()[&f.id];
            assert!(body.is_verified());
            let s = body.summary();
            if f.name.starts_with("buddy::")
                || matches!(f.name.as_str(), "app::store" | "app::inspect")
            {
                assert_eq!(s.state, SummaryState::Closed);
                assert!(s.audit_complete);
            }
            if f.name.starts_with("app::") {
                assert!(!s.call_uses.is_empty());
            }
            for call in &s.call_uses {
                let target = function(&v, &call.symbol).1.summary();
                assert_eq!(call.outcome, CallSummaryOutcome::Applied);
                assert_eq!(call.observation.dependency.as_ref(), Some(&target.binding));
            }
        }
        if entry == "app::main" {
            let analysis = compiler.analyze("app").unwrap();
            let costs = analysis.source_costs().unwrap();
            assert!(costs.values().all(|c| c.lifetimes == 0));
            assert_eq!((costs["app"].actions, costs["app"].invariants), (0, 0));
            assert!(!m.truncated);
            eprintln!(
                "source {costs:?}\nretained {:?}\nmeasured {m:?}",
                v.verification_costs()
            );
            loans::audit_client(&v);
        }
        assert_eq!(run(unit), 42, "{entry}");
    }
}

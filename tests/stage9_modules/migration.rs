//! Independent clients of closed resource computations, not preview clients.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    session::{
        ProviderError,
        protocol::{Demand, Domain},
    },
    verification::costs::measure,
};
#[path = "migration/rejections.rs"]
mod rejections;
#[path = "../support/protocol_modules.rs"]
mod sources;
use sources::*;
fn issuer(name: &str, src: &str) -> CompilerSession {
    CompilerSession::new(db(&[(name, src)]), Default::default()).unwrap()
}
fn link(name: &str, src: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[(name, src), ("app", client)]),
        Default::default(),
        "app::main",
    )
    .unwrap()
}
fn budget(units: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - units).unwrap();
    b
}
fn check(name: &str, src: &str, op: &str, client: &str, goal: Demand) {
    let s = issuer(name, src);
    let issue = |b: &mut LogicBudget| s.verify_provider_protocol(name, op, &goal, b);
    let (p, cost) = measure(|| issue(&mut LogicBudget::default()).unwrap());
    assert_eq!(cost.programs, 1);
    let local = app(client);
    let plain = s.verify_provider(name).unwrap();
    assert_eq!(plain.root().summary(), p.root().summary());
    assert!(plain.root().computations().is_empty());
    assert!(local.verify_caller("app", &[plain.root()]).is_err());
    let proof = local.verify_caller("app", &[p.root()]).unwrap();
    assert!(proof.check_reuse(&local, &[plain.root()]).is_err());
    let key = &proof.calls()[0].target;
    let contract = &p.root().computations()[key];
    assert_eq!(contract.result, 42);
    assert_eq!(
        proof.protocols().unwrap().operations[key]
            .computation
            .as_ref(),
        Some(contract)
    );
    match (&goal, &contract.domain) {
        (Demand::Pool, Domain::Pool { words: 5 }) => (),
        (
            Demand::Indexed(s),
            Domain::Indexed {
                capacity: 2,
                query,
                operations,
                hit: true,
            },
        ) => {
            assert_eq!(*query, s.query);
            assert_eq!(operations, &s.operations);
        }
        (
            Demand::Shared(_),
            Domain::Shared {
                read: 1,
                retired: 4,
                denied,
            },
        ) => assert_eq!(denied, &[3]),
        _ => panic!("{contract:?}"),
    }
    assert!(matches!(
        app(&client.replace("x==42", "x==41")).verify_caller("app", &[p.root()]),
        Err(CallerError::Unproved(_))
    ));
    let full = link(name, src, client);
    let (r, cost) = measure(|| full.link_application(&proof, &[], &[&p]).unwrap());
    assert_eq!(cost.programs, 3);
    let actual = r.checked_protocols().unwrap();
    assert_eq!(
        (actual.sites, actual.unreachable, actual.observations),
        (1, 0, 1)
    );
    let old = r
        .replay_protocols(&full, &mut LogicBudget::default())
        .unwrap();
    authority::routes(name, "app", &r, &old);
    assert_eq!(actual.caller, old.caller);
    let report = r.preview().verification().unwrap();
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
    let body = &report.functions()[&transitions::id(r.preview(), &format!("{name}::{op}"))];
    // The pool induction is part of ordinary verification. The other two
    // scalar projections require extra judgments at issuance, not a PoolProof.
    if matches!(goal, Demand::Pool) {
        let pool = body.summary().pool_proof().unwrap();
        assert!(body.cfg().closure_audited());
        assert_eq!(
            (pool.routes.len(), pool.events.len(), pool.logic_steps),
            (48, 44, 745)
        );
        assert_eq!(
            (body.cfg().returns().len(), body.summary().call_uses.len()),
            (8, 8)
        );
    } else {
        assert!(body.summary().pool_proof().is_none());
    }
    let worlds = report.functions()[&r.validated_unit().runtime().entry]
        .summary()
        .call_uses[0]
        .observation
        .worlds
        .len();
    let resolved = r.validated_unit().resolve().unwrap();
    let run = interpret(resolved.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let n = p.protocol_steps();
    eprintln!(
        "{name}: issue {n}, app {}, link {}, replay {}, worlds {worlds}, steps {}, cfg {}",
        actual.caller.logic_steps,
        actual.logic_steps,
        old.logic_steps,
        run.steps(),
        report
            .functions()
            .values()
            .map(|f| f.cfg().obligations().len())
            .sum::<usize>()
    );
    let counts = (
        n,
        actual.caller.logic_steps,
        actual.logic_steps,
        old.logic_steps,
        worlds,
    );
    assert_eq!(
        counts,
        match goal {
            Demand::Pool => (108, 9, 25, 35, 5),
            Demand::Shared(_) => (1238, 5, 9, 15, 1),
            Demand::Indexed(_) => (903, 11, 22, 34, 1),
        }
    );
    assert!(issue(&mut budget(n - 1)).is_err());
    assert_eq!(issue(&mut budget(n)).unwrap(), p);
}
#[test]
fn pool_summary_is_issued_only_after_each_drain_and_frame_return() {
    check("batch", &batch(), "process", BATCH, Demand::Pool);
}
#[test]
fn order_and_map_are_one_query_projection_not_a_scalar_stub() {
    check(
        "index",
        &index(true),
        "lookup",
        INDEX,
        Demand::Indexed(joint::lookup()),
    );
}
#[test]
fn a_public_interval_accepts_two_different_misses_but_not_the_adjacent_hit() {
    let src = index(true).replace("query!=0usize", "query<6usize");
    let mut spec = joint::lookup();
    spec.query.min = 6;
    spec.query.max = u64::MAX;
    let p = issuer("index", &src)
        .verify_provider_protocol(
            "index",
            "lookup",
            &Demand::Indexed(spec),
            &mut LogicBudget::default(),
        )
        .unwrap();
    let relation = p.root().computations().values().next().unwrap();
    assert!(matches!(
        relation.domain,
        Domain::Indexed { hit: false, .. }
    ));
    assert_eq!(relation.result, 0);
    let client = "module app; use index::lookup; fn main()->u64 {let a=lookup(2usize,6usize);let b=lookup(2usize,18446744073709551615usize);assert a==0;assert b==0;return a+b;}";
    assert!(
        app(&client.replace(",6usize", ",5usize"))
            .verify_caller("app", &[p.root()])
            .is_err()
    );
    let proof = app(client).verify_caller("app", &[p.root()]).unwrap();
    let full = link("index", &src, client);
    let linked = full.link_application(&proof, &[], &[&p]).unwrap();
    let report = linked.checked_protocols().unwrap();
    assert_eq!((report.sites, report.observations), (2, 2));
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(0)]
    );
}
#[test]
fn shared_read_requires_real_borrow_and_last_reclamation() {
    check(
        "sharing",
        &sharing(),
        "read",
        SHARING,
        Demand::Shared(shared::spec(false)),
    );
}

//! Dynamic sibling loans: inspect simultaneous ranges, not just final results.
#[path = "support/regions.rs"]
mod fixture;
use ObligationStatus::{Refuted, Unknown};
use ResourceObligationKind as K;
use fixture::*;
use nera::{
    session::CompilerSession,
    source::SourceDatabase,
    verification::{DiagnosticCheck, VerificationPreview, costs::measure},
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};

fn check(session: &CompilerSession, name: &str) -> VerificationPreview {
    let (v, m) = measure(|| session.verify(name).unwrap());
    assert!(v.is_checked());
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert!(report.functions().values().all(|f| {
        f.is_verified()
            && f.summary()
                .call_uses
                .iter()
                .all(|c| c.outcome == CallSummaryOutcome::Applied)
    }));
    let a = session.analyze(name).unwrap();
    let costs = a.source_costs().unwrap();
    assert_eq!(
        (
            costs[name].contracts(),
            costs[name].actions,
            costs[name].lifetimes
        ),
        (0, 0, 0)
    );
    eprintln!(
        "{name} source {costs:?}\nretained {:?}\nwork {m:?}",
        v.verification_costs()
    );
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        &[VirRuntimeValue::U64(42)]
    );
    v
}
fn ranges(v: &VerificationPreview, name: &str, count: usize) -> Vec<AbstractByteRange> {
    let function = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap();
    let f = &v.verification().unwrap().functions()[&function.id];
    assert_eq!(f.summary().state, SummaryState::Closed);
    assert!(f.summary().audit_complete);
    for exit in f.cfg().returns() {
        assert!(
            exit.state()
                .loans()
                .values()
                .all(|l| l.parent().is_none() || l.activity() == LoanActivity::Ended)
        );
    }
    for b in &function.blocks {
        for (ins, states) in b
            .instructions
            .iter()
            .zip(f.cfg().blocks()[&b.id].instruction_conditional_states())
        {
            if !matches!(
                ins.instruction,
                VirInstruction::Store { .. } | VirInstruction::Write { .. }
            ) {
                continue;
            }
            for state in states.cases() {
                let live = state
                    .loans()
                    .values()
                    .filter(|l| l.activity() == LoanActivity::Active && l.parent().is_some())
                    .collect::<Vec<_>>();
                if live.len() != count {
                    continue;
                }
                let root = live[0].parent().unwrap();
                assert_eq!(
                    state.loan(root).unwrap().activity(),
                    LoanActivity::Suspended
                );
                assert!(live.iter().all(|l|l.provenance()==live[0].provenance() && l.parent()==Some(root)));
                return live.iter().map(|l| l.actual_range()).collect();
            }
        }
    }
    panic!("no simultaneous write for {name}");
}
// Substitute independent logical coordinates into the real byte expressions.
// This oracle uses no verifier comparison or disjointness query.
fn geometry(rr: &[AbstractByteRange], coords: &[u64], expected: &[(u64, u64)], base: u64) {
    let roots = rr
        .iter()
        .flat_map(|r| {
            let (a, b) = r.bounds().unwrap();
            [a, b]
        })
        .flat_map(|b| {
            b.expression()
                .terms()
                .into_iter()
                .flatten()
                .map(|(id, _)| id)
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(roots.len(), coords.len());
    let eval = |b: SymbolicRangeBound| {
        let e = b.expression();
        let n = e.addend()
            + e.terms()
                .into_iter()
                .flatten()
                .map(|(id, scale)| scale * coords[roots.iter().position(|&x| x == id).unwrap()])
                .sum::<u64>();
        assert!(b.interval().contains(n));
        n
    };
    assert_eq!(rr.len(), expected.len());
    let mut occupied = std::collections::BTreeSet::new();
    for (r, &(start, end)) in rr.iter().zip(expected) {
        let (a, b) = r.bounds().unwrap();
        let (lo, hi) = (eval(a), eval(b));
        assert_eq!((lo, hi), (base + 8 * start, base + 8 * end));
        assert!(lo < hi && (lo..hi).all(|byte| occupied.insert(byte)));
    }
}

fn replay_pairs(v: &VerificationPreview) {
    use nera::verifier::relation::{
        audit::{QueryWitness, RelationReplayCache},
        difference::{DifferenceStop, replay_difference},
    };
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let cache = RelationReplayCache::new(&unit, v.config()).unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "regions::scatter")
        .unwrap()
        .id;
    let mut pairs = std::collections::BTreeSet::new();
    for q in v.verification().unwrap().functions()[&id]
        .cfg()
        .relation_queries()
    {
        let QueryWitness::Disjoint(Some(d)) = &q.query.witness else {
            continue;
        };
        let Some(e) = &d.index_separation else {
            continue;
        };
        assert_eq!(e.stop, DifferenceStop::Complete);
        assert!(d.status.is_proven() && e.status.is_proven());
        assert!(replay_difference(&e.premises, e.goal, e.limits, e));
        let mut roots =
            [d.left, d.right].map(|r| r.bounds().unwrap().0.expression().root().unwrap());
        roots.sort();
        if pairs.insert(roots) {
            assert!(cache.accepts_query(q));
            let mut forged = q.clone();
            forged.query.witness = QueryWitness::Disjoint(None);
            assert!(!cache.accepts_query(&forged));
        }
    }
    assert_eq!(pairs.len(), 3);
}

#[test]
fn dynamic_geometry() {
    let v = check(&page(REGIONS, APP), "app");
    let windows = ranges(&v, "regions::windows", 2);
    let blocks = ranges(&v, "regions::blocks", 2);
    let rows = ranges(&v, "regions::rows", 2);
    let columns = ranges(&v, "regions::columns", 2);
    let scatter = ranges(&v, "regions::scatter", 3);
    for i in 0..24 {
        for j in 0..24 {
            for k in 0..24 {
                if i != j && i != k && j != k {
                    geometry(
                        &scatter,
                        &[i, j, k],
                        &[(i, i + 1), (j, j + 1), (k, k + 1)],
                        8,
                    );
                }
                if i < j && j <= k {
                    for d in k + 1..=24 {
                        geometry(&windows, &[i, j, k, d], &[(i, j), (k, d)], 8);
                    }
                }
            }
        }
    }
    for h in 0..6 {
        for l in 0..h {
            geometry(
                &blocks,
                &[h, l],
                &[(4 * h, 4 * h + 4), (4 * l, 4 * l + 4)],
                8,
            );
        }
    }
    for r in 0..4 {
        for u in 0..6 {
            for col in 0..6 {
                let a = 6 * r + u;
                if u < col {
                    let b = 6 * r + col;
                    geometry(&columns, &[r, u, col], &[(a, a + 1), (b, b + 1)], 8);
                }
                if u < 5 && col < 5 {
                    for s in 0..r {
                        let b = 6 * s + col;
                        geometry(&rows, &[r, s, u, col], &[(a, a + 2), (b, b + 2)], 8);
                    }
                }
            }
        }
    }
    replay_pairs(&v);
    let compiler = CompilerSession::new(
        SourceDatabase::new(vec![input("regions", REGIONS)]).unwrap(),
        Default::default(),
    )
    .unwrap();
    let provider = compiler.verify_provider("regions").unwrap();
    assert_eq!(provider.verified_function_count(), 5);
}
#[path = "regions/rejections.rs"]
mod rejections;

#[test]
fn scatter_respects_operand_order_and_duplicates_leave_the_page_untouched() {
    for (i, j, k) in [
        (23, 0, 7),
        (23, 7, 0),
        (0, 7, 23),
        (0, 23, 7),
        (7, 0, 23),
        (7, 23, 0),
        (7, 7, 0),
        (0, 7, 7),
        (7, 0, 7),
        (7, 7, 7),
    ] {
        let src = format!(
            "module app; use regions::Page; use regions::scatter;
             fn main()->u64 {{
                 let mut p=Page {{tag:7,data:[1;24]}};
                 let answer=scatter(&mut p,{i}usize,{j}usize,{k}usize,10,12,20);
                 if answer==0 {{return p.data[0]+p.data[7]+p.data[23];}}
                 if p.data[{i}usize]!=10 {{return 0;}}
                 if p.data[{j}usize]!=12 {{return 0;}}
                 if p.data[{k}usize]!=20 {{return 0;}}
                 return answer;
             }}"
        );
        let session = page(REGIONS, &src);
        let a = session.analyze("app").unwrap();
        let unit = a.frontend().vir().unwrap().resolve().unwrap();
        let expected = if i == j || j == k || i == k { 3 } else { 42 };
        assert_eq!(
            interpret(unit.runtime()).unwrap().values(),
            &[VirRuntimeValue::U64(expected)]
        );
    }
}

#[test]
fn pool_ranges() {
    for (entry, _, _) in CASES {
        let v = check(&slots(POOL, entry), "slots");
        let rr = ranges(&v, "pool::swap", 2);
        for i in 0..2 {
            let j = 1 - i;
            geometry(&rr, &[i, j], &[(i, i + 1), (j, j + 1)], 56);
        }
    }
}

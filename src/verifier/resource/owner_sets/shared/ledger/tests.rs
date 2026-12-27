use super::*;
use crate::{SourceFile, verification::verify_source};

// Corrupt the private evidence after replay, not the Nera source. Even a
// correct count and a completely unchanged physical heap are insufficient.
#[test]
fn closure_compares_each_original_issuer_location_and_descent() {
    let v = verify_source(
        &SourceFile::from_text(
            "dag.nera",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/support/shared-dag.nera"
            )),
        ),
        Default::default(),
    );
    let f = VirFunctionId::new(0);
    let field = Field::new;
    let l = field(0);
    let r = field(1);
    let s = Spec {
        count: field(2),
        payload: field(3),
        links: vec![l, r],
        slot: field(4),
        operations: vec![],
        answer: 0,
    };
    let mut t = Trace::new(f, LocalTrace::get(&v, f).unwrap(), &s).unwrap();
    let budget = &mut LogicBudget::default();
    let (law, d) = Law::propose(s.slot, Direction::Insert, budget).unwrap();
    let add = law.replay(&d, budget).unwrap();
    let mut ledger = Ledger::default();
    ledger.create(&mut t, 42, &[None, None], budget).unwrap();
    for limit in [u64::MAX, u64::MAX, 3] {
        ledger.duplicate(&mut t, 0, limit, &add, budget).unwrap();
    }
    for h in [1, 2] {
        ledger.create(&mut t, 7, &[Some(h), None], budget).unwrap();
    }
    ledger
        .create(&mut t, 9, &[Some(3), Some(4)], budget)
        .unwrap();
    let expected = ledger.close(&t, budget).unwrap();
    let a = ledger.external[&5].duty.target;
    let b = ledger.nodes[&a].edges[&l].target;
    let c = ledger.nodes[&a].edges[&r].target;
    let one = ledger.nodes[&a].edges[&l].issuer;
    let two = ledger.nodes[&a].edges[&r].issuer;
    let parent = ledger.nodes.get_mut(&a).unwrap();
    parent.edges.get_mut(&l).unwrap().issuer = two;
    assert_eq!(ledger.close(&t, budget), Err(F::Transfer));
    ledger
        .nodes
        .get_mut(&a)
        .unwrap()
        .edges
        .get_mut(&r)
        .unwrap()
        .issuer = one;
    assert_eq!(ledger.close(&t, budget), Err(F::Count));
    let parent = ledger.nodes.get_mut(&a).unwrap();
    parent.edges.get_mut(&l).unwrap().issuer = one;
    parent.edges.get_mut(&r).unwrap().issuer = two;
    let birth = parent.birth;
    parent.birth = 0;
    assert_eq!(ledger.close(&t, budget), Err(F::Transfer));
    ledger.nodes.get_mut(&a).unwrap().birth = birth;
    assert_eq!(ledger.close(&t, budget).unwrap(), expected);
    // Two distinct holders to the same target must not be deduplicated.
    let reused = ledger.nodes[&b].edges[&l].issuer;
    ledger
        .nodes
        .get_mut(&c)
        .unwrap()
        .edges
        .get_mut(&l)
        .unwrap()
        .issuer = reused;
    assert_eq!(ledger.close(&t, budget), Err(F::Transfer));
}

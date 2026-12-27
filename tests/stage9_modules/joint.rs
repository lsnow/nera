use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, verify_source},
    verifier::owner_sets::{
        Place,
        buckets::{
            Columns, Failure as F, Range,
            joint::{INDEX, ORDER, Operation::*, Report, Spec, check},
        },
    },
};
#[path = "../support/usage.rs"]
mod sample;
use sample::{MAIN, QUERY};
#[path = "joint/rejections.rs"]
mod rejections;

fn preview(src: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("usage.nera", src),
        Default::default(),
    )
}
fn checked(src: &str) -> VerificationPreview {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?} {:?}",
        v.failure(),
        v.frontend_issues(),
        v.diagnostics()
    );
    let r = v.verification().unwrap();
    assert!(r.trust_report().entries().is_empty());
    for proof in r.functions().values() {
        assert!(
            proof.is_verified()
                && proof.summary().audit_complete
                && proof.cfg().all_obligations_proven()
        );
    }
    v
}
fn spec() -> Spec {
    let f = VirFieldId::new;
    Spec {
        index: Columns {
            key: f(1),
            value: f(3),
            link: f(2),
        },
        prev: f(0),
        next: f(4),
        buckets: 2,
        limit: 3,
        query: Range { min: 1, max: 1 },
        operations: vec![
            Put(0, 10),
            Put(5, 20),
            Put(1, 30),
            Get(5),
            Get(5),
            Put(1, 42),
            Touch(5),
            Put(9, 42),
            Evict,
            Remove(9),
            Remove(5),
            Put(1, 42),
            Query,
            Clear,
            Destroy,
        ],
    }
}
pub(super) fn lookup() -> Spec {
    Spec {
        limit: 2,
        query: Range { min: 0, max: 0 },
        operations: vec![Put(0, 42), Put(5, 23), Query, Clear, Destroy],
        ..spec()
    }
}
fn run(v: &VerificationPreview, s: &Spec) -> Result<Report, F> {
    check(v, VirFunctionId::new(1), s, &mut LogicBudget::default())
}
fn execute(v: &VerificationPreview) -> (u64, u64) {
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let exec = interpret(unit.runtime()).unwrap();
    let [VirRuntimeValue::U64(answer)] = exec.values() else {
        panic!()
    };
    (*answer, exec.steps())
}
#[test]
fn each_seal_agrees_on_originals_capacity_and_order_before_the_next_operation() {
    let v = checked(MAIN);
    let r = v.verification().unwrap();
    assert!(
        r.functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
    assert_eq!(
        r.functions()
            .values()
            .map(|f| f.cfg().obligations().len())
            .sum::<usize>(),
        3552
    );
    let report = run(&v, &spec()).unwrap();
    let [a, c, d, b, f, ends, heads] = *report.released.as_slice() else {
        panic!()
    };
    assert_eq!(
        report
            .released
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        7
    );
    let expected = [
        vec![],
        vec![a],
        vec![b, a],
        vec![c, b, a],
        vec![b, c, a],
        vec![b, c, a],
        vec![c, b, a],
        vec![b, c, a],
        vec![d, b, c],
        vec![d, b],
        vec![b],
        vec![],
        vec![f],
        vec![f],
        vec![],
    ];
    assert_eq!(report.closed.len(), expected.len());
    let mut sites = std::collections::BTreeSet::new();
    for (cut, order) in report.closed.iter().zip(expected) {
        assert!(sites.insert(cut.site));
        assert_eq!(cut.order, order);
        assert_eq!(cut.pool, order.iter().copied().collect());
        assert_eq!(cut.pool, cut.entries.values().map(|x| x.0).collect());
        assert_eq!(cut.pool.len(), order.len());
        assert_eq!(cut.entries.len(), order.len());
        assert!(order.len() <= 3 && !cut.pool.contains(&ends) && !cut.pool.contains(&heads));
    }
    assert_eq!(report.closed[5].entries[&1], (c, 30));
    assert_eq!(report.closed[6].entries[&1], (c, 42));
    assert_eq!(report.closed[7].entries, report.closed[6].entries);
    assert_eq!(
        report.closed[8].entries,
        [(1, (c, 42)), (5, (b, 20)), (9, (d, 42))].into()
    );
    assert_eq!(report.closed[12].entries[&1], (f, 42));
    assert_eq!(report.answer, Some((f, 42)));
    assert_eq!(report.promotions, 3);
    assert_eq!(report.reclaimed.len(), 5);
    for (reclaim, node) in report.reclaimed.iter().zip([a, c, d, b, f]) {
        assert_eq!(reclaim.node, node);
        assert_eq!(reclaim.hooks.len(), 2);
        for role in [INDEX, ORDER] {
            let stamp = reclaim.hooks[&role];
            assert_eq!(
                (stamp.node, stamp.revision, stamp.place),
                (node, 2, Place::Independent)
            );
        }
    }
    let s = spec();
    assert_eq!(report.links.len(), 3);
    for (field, start) in [(s.prev, 0), (s.index.link, 16), (s.next, 32)] {
        let bytes = report.links[&field];
        assert_eq!((bytes.start(), bytes.end()), (start, start + 8));
    }
    assert_eq!(execute(&v), (42, 518));
    assert_eq!(report.logic_steps, 2733);
    let exact = |short| {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - report.logic_steps + short)
            .unwrap();
        check(&v, VirFunctionId::new(1), &s, &mut b)
    };
    assert_eq!(exact(1), Err(F::Budget));
    assert_eq!(exact(0), Ok(report));
    assert!(v.is_checked());
}

#[test]
fn all_lookup_keys_choose_the_same_victim_as_the_restored_tail() {
    let v = checked(QUERY);
    assert_eq!(execute(&v), (42, 223));
    assert!(
        v.verification()
            .unwrap()
            .functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
    let mut s = lookup();
    for (min, max, cost) in [
        (0, 0, 939),
        (1, 1, 926),
        (2, 4, 955),
        (5, 5, 941),
        (6, u64::MAX, 955),
    ] {
        s.query = Range { min, max };
        let r = run(&v, &s).unwrap();
        let [b, a] = *r.closed[2].order.as_slice() else {
            panic!()
        };
        assert_eq!(r.closed[2].entries, r.closed[3].entries);
        assert_eq!(
            r.answer,
            match min {
                0 => Some((a, 42)),
                5 => Some((b, 23)),
                _ => None,
            }
        );
        assert_eq!(r.logic_steps, cost);
        assert_eq!(r.promotions, usize::from(min == 0));
        let order = if min == 0 { [a, b] } else { [b, a] };
        assert_eq!(r.closed[3].order, order);
        assert_eq!(r.released[..2], [order[1], order[0]]);
        assert!(r.closed[4].pool.is_empty());
        assert_eq!(
            execute(&checked(&sample::lookup(min))).0,
            r.answer.map_or(0, |x| x.1)
        );
    }
    s.query = Range {
        min: 0,
        max: u64::MAX,
    };
    assert_eq!(run(&v, &s), Err(F::Split));
}

#[test]
fn a_whole_prefix_moves_behind_the_hit_then_an_interior_remove_repairs_both_sides() {
    let v = checked(&sample::interior());
    let s = Spec {
        query: Range { min: 0, max: 0 },
        operations: vec![
            Put(0, 10),
            Put(5, 20),
            Put(1, 30),
            Get(9),
            Query,
            Remove(1),
            Clear,
            Destroy,
        ],
        ..spec()
    };
    let r = run(&v, &s).unwrap();
    let [c, b, a, _, _] = *r.released.as_slice() else {
        panic!()
    };
    assert_eq!(r.closed[3].order, [c, b, a]);
    assert_eq!(r.closed[4].order, [c, b, a]);
    assert_eq!(r.closed[5].order, [a, c, b]);
    assert_eq!(r.closed[6].order, [a, b]);
    assert_eq!(r.closed[3].entries, r.closed[5].entries);
    assert_eq!(r.answer, Some((a, 10)));
    assert_eq!(execute(&v).0, 10);
}

#[test]
fn capacity_one_reclaims_both_roles_even_with_two_null_usage_links() {
    let v = checked(&sample::single());
    let s = Spec {
        limit: 1,
        query: Range {
            min: 0,
            max: u64::MAX,
        },
        operations: vec![Put(0, 42), Touch(0), Put(1, 42), Clear, Evict, Destroy],
        ..spec()
    };
    let r = run(&v, &s).unwrap();
    assert_eq!(r.reclaimed.len(), 2);
    assert_eq!(r.promotions, 0);
    assert_eq!(r.closed[1].pool, r.closed[2].pool);
    assert!(r.closed[1].pool.is_disjoint(&r.closed[3].pool));
    assert!(r.closed[4].pool.is_empty() && r.closed[5].pool.is_empty());
    assert_eq!(execute(&v).0, 0);
    let zero = checked(&MAIN.replace("cache(3usize,", "cache(0usize,"));
    let disabled = Spec {
        limit: 0,
        operations: vec![],
        ..s
    };
    let r = run(&zero, &disabled).unwrap();
    assert!(r.closed.is_empty() && r.released.is_empty() && r.reclaimed.is_empty());
    assert_eq!(execute(&zero).0, 0);
    assert_eq!(
        run(
            &zero,
            &Spec {
                operations: vec![Put(0, 42), Destroy],
                ..disabled
            }
        ),
        Err(F::Capacity)
    );
}

#[test]
fn the_layout_and_independent_boundary_write_order_are_not_a_cache_rule() {
    let v = checked(&sample::permuted());
    let f = VirFieldId::new;
    let mut s = spec();
    assert_eq!(run(&v, &s), Err(F::Schema));
    s.index = Columns {
        key: f(2),
        value: f(0),
        link: f(4),
    };
    s.prev = f(3);
    s.next = f(1);
    let r = run(&v, &s).unwrap();
    assert_eq!(r.promotions, 3);
    assert_eq!(r.answer, Some((r.released[4], 42)));
    assert_eq!(r.links[&s.prev].start(), 24);
    assert_eq!(r.links[&s.next].start(), 8);
    assert_eq!(r.links[&s.index.link].start(), 32);
    assert_eq!(execute(&v).0, 42);
}

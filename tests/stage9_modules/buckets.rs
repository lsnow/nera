use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, verify_source},
    verifier::owner_sets::buckets::{Action::*, Columns, Failure as F, Range, Report, Spec, check},
};
#[path = "../support/bucket_growth.rs"]
mod sample;
use sample::TABLE;
#[path = "buckets/rejections.rs"]
mod rejections;

fn preview(src: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("buckets.nera", src),
        Default::default(),
    )
}
fn checked(src: &str) -> VerificationPreview {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.failure(),
        v.frontend_issues()
    );
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    for f in report.functions().values() {
        assert!(f.is_verified() && f.cfg().all_obligations_proven() && f.summary().audit_complete);
    }
    v
}
fn one(n: u64) -> Range {
    Range { min: n, max: n }
}
fn spec() -> Spec {
    Spec {
        capacity: one(2),
        query: one(0),
        columns: Columns {
            key: VirFieldId::new(0),
            value: VirFieldId::new(1),
            link: VirFieldId::new(2),
        },
        actions: vec![
            Create(4),
            Insert(0, 10),
            Insert(5, 23),
            Update(0, 42),
            Grow(8),
            Grow(16),
            Query,
            Miss(42),
            Remove(5),
            Remove(0),
            Insert(0, 12),
            Remove(0),
            Destroy,
        ],
    }
}
fn run(v: &VerificationPreview, s: &Spec) -> Result<Report, F> {
    check(v, VirFunctionId::new(1), s, &mut LogicBudget::default())
}
#[test]
fn both_migrations_keep_the_original_mapping_and_release_only_the_old_backing() {
    let v = checked(TABLE);
    let r = v.verification().unwrap();
    let f = VirFunctionId::new(1);
    assert_eq!(r.functions()[&f].cfg().obligations().len(), 3214);
    assert!(
        r.functions()
            .values()
            .all(|p| matches!(p.summary().state, SummaryState::Unknown(_)))
    );
    let report = run(&v, &spec()).unwrap();
    let [first, last] = report.migrations.as_slice() else {
        panic!()
    };
    let [old, mid, b, a, c, new] = *report.released.as_slice() else {
        panic!()
    };
    assert_eq!(
        report
            .released
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        6
    );
    assert_ne!(a, c);
    assert_eq!(
        (first.old, first.new, last.old, last.new),
        (old, mid, mid, new)
    );
    assert_eq!((first.active, last.active), (one(4), one(8)));
    assert_eq!((first.physical, last.physical), (8, 16));
    assert_eq!(first.entries, [(0, (a, 42)), (5, (b, 23))].into());
    assert_eq!(first.entries, last.entries);
    assert_eq!(first.chains, [(0, vec![a, b])].into());
    assert_eq!(last.chains, [(0, vec![a]), (5, vec![b])].into());
    assert_eq!(first.moved, [b, a]);
    assert_eq!(last.moved, [a, b]);
    assert_eq!((first.backedge_cases, last.backedge_cases), (5, 5));
    assert_eq!(report.answer, Some((a, 42)));
    assert_eq!(report.logic_steps, 1661);
    let exact = |short| {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - report.logic_steps + short)
            .unwrap();
        check(&v, f, &spec(), &mut b)
    };
    assert_eq!(exact(1), Err(F::Budget));
    assert_eq!(exact(0), Ok(report));
    assert!(v.is_checked());
}

#[test]
fn symbolic_query_intervals_cover_every_word_and_both_rejection_ranges() {
    let v = checked(TABLE);
    let mut s = spec();
    // Split at the live keys and the current hash boundary. Adjacent
    // intervals must cover the entire machine domain without gaps.
    for n in 1..=4 {
        s.capacity = one(n);
        let mut cuts = [0, 1, 5, 6, 4 * n];
        cuts.sort();
        for (i, &q) in cuts.iter().enumerate() {
            let end = cuts.get(i + 1).map_or(u64::MAX, |k| k - 1);
            s.query = Range { min: q, max: end };
            let out = run(&v, &s).unwrap();
            let last = &out.migrations[1];
            assert_eq!(out.answer, last.entries.get(&q).copied());
            assert_eq!(
                out.answer.map(|x| x.1),
                match q {
                    0 => Some(42),
                    5 => Some(23),
                    _ => None,
                }
            );
            if n == 1 {
                assert_eq!(last.chains[&0], [last.entries[&5].0, last.entries[&0].0]);
            }
        }
    }
    s.capacity = Range { min: 3, max: 4 };
    s.query = Range { min: 6, max: 11 };
    let out = run(&v, &s).unwrap();
    assert_eq!(out.migrations[1].active, Range { min: 12, max: 16 });
    assert_eq!(out.answer, None);
    s.query = Range {
        min: 0,
        max: u64::MAX,
    };
    assert_eq!(run(&v, &s), Err(F::Split));
    s.actions.clear();
    for range in [
        one(0),
        Range {
            min: 5,
            max: u64::MAX,
        },
    ] {
        s.capacity = range;
        let r = run(&v, &s).unwrap();
        assert!(r.migrations.is_empty() && r.released.is_empty() && r.answer.is_none());
    }
}

#[test]
fn an_empty_table_has_no_head_case_but_both_backings_must_be_released() {
    let v = checked(&sample::empty());
    let mut s = spec();
    s.actions = vec![Create(4), Grow(8), Destroy];
    s.capacity = Range { min: 1, max: 4 };
    s.query = Range {
        min: 0,
        max: u64::MAX,
    };
    let r = run(&v, &s).unwrap();
    let m = &r.migrations[0];
    assert_eq!(r.released, [m.old, m.new]);
    assert!(m.entries.is_empty() && m.chains.is_empty() && m.moved.is_empty());
    assert_eq!(m.backedge_cases, 1);
    assert_eq!(m.active, Range { min: 2, max: 8 });
    assert_eq!(r.logic_steps, 203);
    let missing = checked(&sample::empty().replace("let twice=n+n;", "let twice=n;"));
    assert_eq!(run(&missing, &s), Err(F::Capacity));
}

#[test]
fn the_runtime_paths_agree_with_the_selected_chains() {
    for (n, q, answer) in [
        (1, 0, 42),
        (1, 5, 23),
        (2, 0, 42),
        (3, 5, 23),
        (4, u64::MAX, 0),
        (0, 0, 0),
        (u64::MAX, 0, 0),
    ] {
        let src = SourceFile::from_text("client.nera", sample::call(n, q));
        let out = analyze(&src);
        let unit = out.vir().unwrap().resolve().unwrap();
        let exec = interpret(unit.runtime()).unwrap();
        assert_eq!(exec.values(), [VirRuntimeValue::U64(answer)]);
        eprintln!("{n} {q}: {}", exec.steps());
        if (n, q) == (2, 0) {
            assert_eq!(exec.steps(), 496);
        }
    }
}

#[test]
fn key_prefetch_reordered_fields_and_another_owner_dispatch_do_not_change_the_proof() {
    let v = checked(&sample::permuted());
    let mut s = spec();
    assert_eq!(run(&v, &s), Err(F::Schema));
    s.columns = Columns {
        key: VirFieldId::new(1),
        value: VirFieldId::new(2),
        link: VirFieldId::new(0),
    };
    let r = run(&v, &s).unwrap();
    assert_eq!(r.answer, Some((r.released[3], 42)));
    assert_eq!(r.migrations[0].entries, r.migrations[1].entries);
}

#[test]
fn another_chain_length_and_growth_count_use_the_same_symbolic_cut() {
    for (source, physical) in [(sample::triple(), 12), (sample::guarded(), 8)] {
        let v = checked(&source);
        let mut s = spec();
        s.actions.truncate(4);
        s.actions.extend([
            Insert(9, 42),
            Grow(physical),
            Remove(0),
            Remove(5),
            Remove(9),
            Destroy,
        ]);
        s.query = Range {
            min: 0,
            max: u64::MAX,
        };
        for min in [1, 3] {
            s.capacity = Range { min, max: min + 1 };
            let r = run(&v, &s).unwrap();
            let [old, a, b, c, new] = *r.released.as_slice() else {
                panic!()
            };
            let [m] = r.migrations.as_slice() else {
                panic!()
            };
            assert_eq!((m.old, m.new, m.backedge_cases), (old, new, 7));
            assert_eq!(m.moved, [c, b, a]);
            assert_eq!(m.entries[&0], (a, 42));
            assert_eq!(m.entries[&9], (c, 42));
            assert_ne!(a, c);
            if min == 1 {
                assert_eq!(m.chains[&0], [a, b, c]);
            } else {
                assert_eq!(m.chains[&0], [a, c]);
                assert_eq!(m.chains[&5], [b]);
            }
        }
    }
}

#[test]
fn compact_slab_cannot_use_the_functional_proof_to_clear_a_lost_loop_bound() {
    use nera::verifier::{ObligationStatus, ResourceObligationKind};
    let v = preview(&sample::compact());
    assert!(!v.is_checked());
    assert!(v.diagnostics().unwrap().iter().any(|d| matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), ResourceObligationKind::IndexWithinBounds {length:8,..}) && d.status()==ObligationStatus::Refuted)));
    assert_eq!(run(&v, &spec()), Err(F::Unsupported));
}

#[test]
fn key_domain_capacity_and_freshness_are_independent_premises() {
    let v = checked(TABLE);
    let mut s = spec();
    s.actions[3] = Insert(0, 42);
    assert_eq!(run(&v, &s), Err(F::Duplicate));
    s.actions[3] = Update(9, 42);
    assert_eq!(run(&v, &s), Err(F::Missing));
    s.actions[3] = Update(0, 23);
    assert_eq!(run(&v, &s), Err(F::Link));
    s = spec();
    s.actions[7] = Miss(5);
    assert_eq!(run(&v, &s), Err(F::Map));
    s = spec();
    s.actions[5] = Grow(7);
    assert_eq!(run(&v, &s), Err(F::Capacity));
    s = spec();
    s.capacity = Range { min: 1, max: 4 };
    assert_eq!(run(&v, &s), Err(F::Split));
    s = spec();
    std::mem::swap(&mut s.columns.key, &mut s.columns.value);
    assert_eq!(run(&v, &s), Err(F::Schema));
    s = spec();
    s.actions.remove(11);
    assert_eq!(run(&v, &s), Err(F::Release));
}

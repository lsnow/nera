use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, verify_source},
    verifier::owner_sets::shared::{
        Failure as F, Holder,
        Operation::{self, *},
        Report, Spec, check,
    },
};
#[path = "../support/shared_dag.rs"]
mod sample;
use sample::DAG;
#[path = "shared/rejections.rs"]
mod rejections;

fn preview(src: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("shared.nera", src),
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
    assert!(
        v.verification()
            .unwrap()
            .trust_report()
            .entries()
            .is_empty()
    );
    v
}
fn run(v: &VerificationPreview, s: &Spec) -> Result<Report, F> {
    check(v, VirFunctionId::new(0), s, &mut LogicBudget::default())
}
fn execute(v: &VerificationPreview) -> (u64, u64) {
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let exec = interpret(unit.runtime()).unwrap();
    let [VirRuntimeValue::U64(answer)] = exec.values() else {
        panic!()
    };
    (*answer, exec.steps())
}
fn make(value: u64, left: Option<usize>, right: Option<usize>) -> Operation {
    Create {
        value,
        children: vec![left, right],
    }
}
pub(super) fn spec(reverse: bool) -> Spec {
    let f = VirFieldId::new;
    let left = f(0);
    let (one, two) = if reverse { (7, 6) } else { (6, 7) };
    let clone = Clone {
        source: 0,
        limit: u64::MAX,
    };
    let operations = vec![
        make(42, None, None),
        clone.clone(),
        clone,
        Clone {
            source: 0,
            limit: 3,
        },
        make(7, Some(1), None),
        make(7, Some(2), None),
        make(9, Some(3), Some(4)),
        Read {
            source: 5,
            path: vec![left, left],
        },
        Release(5),
        Release(one),
        Release(8),
        Read {
            source: two,
            path: vec![left],
        },
        Release(two),
        Release(9),
        Read {
            source: 0,
            path: vec![],
        },
        Release(0),
    ];
    Spec {
        count: f(2),
        payload: f(3),
        links: vec![left, f(1)],
        slot: f(4),
        operations,
        answer: 1,
    }
}
fn pair() -> Spec {
    let mut s = spec(false);
    s.operations.truncate(4);
    s.operations.extend([
        make(9, Some(1), Some(2)),
        Release(0),
        Read {
            source: 3,
            path: vec![s.links[1]],
        },
        Release(3),
        Release(4),
        Release(5),
    ]);
    s.answer = 0;
    s
}

#[test]
fn both_orders_preserve_the_surviving_credential_not_just_an_equal_payload() {
    for (reverse, src) in [(false, DAG.to_owned()), (true, sample::reversed())] {
        let v = checked(&src);
        let verification = v.verification().unwrap();
        assert!(verification.functions().values().all(|f| f.is_verified()
            && f.summary().state == SummaryState::Closed
            && f.summary().audit_complete));
        assert_eq!(
            verification
                .functions()
                .values()
                .map(|f| f.cfg().obligations().len())
                .sum::<usize>(),
            2434
        );
        let s = spec(reverse);
        let r = run(&v, &s).unwrap();
        assert_eq!(r.guards, [VirFunctionId::new(1)].into());
        assert_eq!(r.logic_steps, 1234);
        assert_eq!(r.closed.len(), 16);
        assert_eq!(r.denied, [3]);
        let [a, first, second, d] = *r.retired.as_slice() else {
            panic!()
        };
        let (b, c) = if reverse {
            (second, first)
        } else {
            (first, second)
        };
        let [x, y, lh, rh, root, top, _, one, _, _, two, _, outside, last] = *r.released.as_slice()
        else {
            panic!()
        };
        assert_eq!([top, one, two, last], [a, first, second, d]);
        assert_eq!(
            r.released
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            14
        );
        let counts: Vec<_> = r
            .closed
            .iter()
            .map(|cut| cut.counts.get(&d).copied().unwrap_or(0))
            .collect();
        assert_eq!(counts, [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 0]);
        assert_eq!(r.closed[2].obligations, r.closed[3].obligations);
        assert_eq!(r.closed[6].counts, [(a, 1), (b, 1), (c, 1), (d, 3)].into());
        let holders = |i: usize| {
            r.closed[i]
                .obligations
                .iter()
                .map(|(k, &v)| (k.issuance(), v))
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        let [l, rt] = *s.links.as_slice() else {
            panic!()
        };
        assert_eq!(
            holders(6),
            [
                (x, (d, Holder::Edge(b, l))),
                (y, (d, Holder::Edge(c, l))),
                (lh, (b, Holder::Edge(a, l))),
                (rh, (c, Holder::Edge(a, rt))),
                (root, (a, Holder::External(5, root))),
                (outside, (d, Holder::External(0, outside)))
            ]
            .into()
        );
        assert_eq!(
            holders(13),
            [(outside, (d, Holder::External(0, outside)))].into()
        );
        assert_eq!(
            r.reads
                .iter()
                .map(|v| v.issuer.issuance())
                .collect::<Vec<_>>(),
            [x, if reverse { x } else { y }, outside]
        );
        for read in &r.reads {
            assert_eq!(
                (
                    read.target,
                    read.value,
                    read.bytes.start(),
                    read.bytes.end()
                ),
                (d, 42, 24, 32)
            );
        }
        for cut in &r.closed {
            for (&target, &count) in &cut.counts {
                assert_eq!(
                    cut.obligations.values().filter(|x| x.0 == target).count() as u64,
                    count
                );
            }
        }
        assert!(r.closed[15].counts.is_empty() && r.closed[15].obligations.is_empty());
        assert_eq!(execute(&v), (42, 409));
    }
}
#[test]
fn a_different_layout_and_guard_polarity_keep_the_same_obligations() {
    let v = checked(&sample::permuted());
    let mut s = spec(false);
    assert_eq!(run(&v, &s), Err(F::Schema));
    s.payload = VirFieldId::new(0);
    s.links[0] = VirFieldId::new(3);
    for op in &mut s.operations {
        if let Read { path, .. } = op {
            path.fill(s.links[0]);
        }
    }
    let r = run(&v, &s).unwrap();
    assert_eq!(r.reads[1].bytes.start(), 0);
    assert_eq!(r.released.len(), 14);
    assert_eq!(execute(&v).0, 42);
}
#[test]
fn two_fields_of_one_parent_are_two_holders_even_after_the_outside_release() {
    let v = checked(&sample::parallel());
    let r = run(&v, &pair()).unwrap();
    let [parent, d] = *r.retired.as_slice() else {
        panic!()
    };
    assert_eq!(r.closed[5].counts, [(parent, 1), (d, 2)].into());
    assert_eq!(
        r.closed[5]
            .obligations
            .values()
            .filter(|(x, h)| *x == d && matches!(h,Holder::Edge(p,_) if *p==parent))
            .count(),
        2
    );
    assert_eq!(r.closed[7].counts, [(d, 2)].into());
    assert_eq!(r.closed[8].counts, [(d, 1)].into());
    assert_eq!(r.released.len(), 8);
    assert_eq!(execute(&v).0, 42);
}
#[test]
fn the_guard_rejects_at_the_word_boundary_and_the_last_budget_unit_is_required() {
    for (n, answer) in [(u64::MAX - 1, u64::MAX), (u64::MAX, 0)] {
        assert_eq!(execute(&checked(&sample::boundary(n))).0, answer);
    }
    let v = checked(DAG);
    let s = spec(false);
    let exact = |cost| {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - cost).unwrap();
        check(&v, VirFunctionId::new(0), &s, &mut b)
    };
    let report = run(&v, &s).unwrap();
    assert_eq!(exact(report.logic_steps - 1), Err(F::Budget));
    assert_eq!(exact(report.logic_steps), Ok(report));
    assert!(v.is_checked());
}

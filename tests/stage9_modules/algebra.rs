//! Conservation over real independently linked package applications.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, costs::measure},
    verifier::algebra::{self, Carrier, Failure, Report, Seal},
};
use std::collections::BTreeSet;
use transitions::{id, linked};

pub(super) fn exact(check: impl Fn(&mut LogicBudget) -> Result<Report, Failure>) -> Report {
    let (r, cost) = measure(|| check(&mut LogicBudget::default()));
    assert_eq!(cost.programs, 0);
    let r = r.unwrap();
    let accesses = r
        .steps
        .iter()
        .map(|s| s.delta.accesses.len())
        .sum::<usize>();
    eprintln!(
        "{} steps, {} units, {accesses} accesses",
        r.steps.len(),
        r.logic_steps
    );
    for short in [true, false] {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - r.logic_steps + usize::from(short))
            .unwrap();
        let result = check(&mut b);
        if short {
            assert_eq!(result, Err(Failure::Budget))
        } else {
            assert_eq!(result.as_ref(), Ok(&r))
        }
    }
    r
}
fn check(v: &VerificationPreview, name: &str) -> Report {
    let f = id(v, name);
    exact(|b| algebra::calls(v, f, b))
}
#[test]
fn finite_splits_and_merge_keep_exact_slots_and_the_other_three_original_owners() {
    linked(
        (
            "splice",
            include_str!("../../spec/cases/modules/intrusive/splice.nera"),
        ),
        (
            "exchange",
            include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        "insert",
        SealedExit::PackageMerged,
        |v, _| {
            let split = check(v, "splice::remove");
            let merged = check(v, "splice::insert");
            assert_eq!((split.steps.len(), merged.steps.len()), (2, 1));
            assert_eq!((split.logic_steps, merged.logic_steps), (514, 309));
            assert_eq!(
                split
                    .steps
                    .iter()
                    .map(|s| s.delta.accesses.len())
                    .collect::<Vec<_>>(),
                [15, 15]
            );
            assert_eq!(merged.steps[0].delta.accesses.len(), 17);
            let rows = |s: &algebra::Step| {
                assert_eq!(
                    (
                        s.input.owners.len(),
                        s.delta.frame.len(),
                        s.delta.flows.len()
                    ),
                    (6, 3, 3)
                );
                let mut positions = vec![];
                for f in &s.delta.flows {
                    let a = &s.input.owners[&f.source];
                    let z = f.destination.as_ref().unwrap();
                    let (Carrier::Stored(_, from), Carrier::Stored(_, to)) = (a.carrier, z.carrier)
                    else {
                        panic!()
                    };
                    assert!(
                        matches!(a.seal, Seal::Finite { .. })
                            && matches!(z.seal, Seal::Finite { .. })
                    );
                    positions.push((to.offset_bytes(), from.offset_bytes(), f.source));
                }
                positions.sort();
                positions
            };
            let left = rows(&split.steps[0]);
            let right = rows(&split.steps[1]);
            let result = rows(&merged.steps[0]);
            assert_eq!(
                left.iter().map(|&(a, b, _)| (a, b)).collect::<Vec<_>>(),
                [(0, 0), (8, 16), (16, 8)]
            );
            assert_eq!(
                result,
                [(0, 0, right[0].2), (8, 0, left[2].2), (16, 8, right[1].2)]
            );
            assert_eq!(
                merged.steps[0].delta.frame,
                BTreeSet::from([left[0].2, left[1].2, right[2].2])
            );
        },
    );
}

#[test]
fn recursive_repacking_keeps_each_root_and_rebinds_the_moved_child_not_its_descendants() {
    linked(
        (
            "nursery",
            include_str!("../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        (
            "garden",
            include_str!("../../spec/cases/modules/intrusive/garden.nera"),
        ),
        "graft",
        SealedExit::TreeTransferred,
        |v, _| {
            let report = check(v, "nursery::graft");
            assert_eq!(
                (report.logic_steps, report.steps[0].delta.accesses.len()),
                (3102, 9)
            );
            let [s] = report.steps.as_slice() else {
                panic!()
            };
            assert_eq!(
                (
                    s.input.buffers.len(),
                    s.input.owners.len(),
                    s.delta.frame.len()
                ),
                (1, 6, 0)
            );
            let mut roots = vec![];
            let mut transfers = vec![];
            let mut renewed = 0;
            for flow in &s.delta.flows {
                let old = &s.input.owners[&flow.source];
                let new = flow.destination.as_ref().unwrap();
                let (
                    Seal::Recursive {
                        generation: a,
                        holder: x,
                        ..
                    },
                    Seal::Recursive {
                        generation: b,
                        holder: y,
                        ..
                    },
                ) = (old.seal, new.seal)
                else {
                    panic!()
                };
                assert_eq!(x, y);
                renewed += usize::from(a != b);
                match (old.carrier, new.carrier) {
                    (Carrier::Direct(_), Carrier::Stored(buffer, key)) => {
                        assert!(s.delta.returned_buffers.contains_key(&buffer));
                        roots.push((key.offset_bytes(), flow.source));
                    }
                    (Carrier::Attached { parent: p, .. }, Carrier::Attached { parent: q, .. }) => {
                        if p != q {
                            transfers.push((p, q));
                        }
                    }
                    _ => panic!(),
                }
            }
            roots.sort();
            assert_eq!(renewed, 3);
            assert_eq!(roots.iter().map(|r| r.0).collect::<Vec<_>>(), [0, 8]);
            assert_eq!(transfers, [(roots[0].1, roots[1].1)]);
        },
    );
}
#[test]
fn unpaired_worlds_are_not_empty_frames() {
    let session = CompilerSession::modules(
        db(&[("bump", BUMP), ("app", ARENA)]),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let v = session.verify("app").unwrap();
    assert_eq!(
        algebra::calls(&v, id(&v, "bump::reserve"), &mut LogicBudget::default()),
        Err(Failure::Unpaired)
    );
}

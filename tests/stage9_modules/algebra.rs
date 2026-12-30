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
fn branched_refolds_check_both_sides_of_joint_package_delivery() {
    let mut lib = include_str!("../../spec/cases/modules/intrusive/splice.nera").to_string();
    for (function, fold) in [("remove", "fold Pair"), ("insert", "fold Linked")] {
        let start = lib.find(&format!("pub fn {function}")).unwrap();
        let split = start + lib[start..].find(fold).unwrap();
        let tail = lib[split..].split_once("\n}").unwrap().0;
        let other = tail.replace(
            "fold Pair(h,b);\n    fold Detached(a);",
            "fold Detached(a);\n    fold Pair(h,b);",
        );
        lib.insert_str(
            split,
            &format!("if a.value==12 {{\n    {other}\n    }}\n    "),
        );
    }
    linked(
        ("splice", &lib),
        (
            "exchange",
            include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        "insert",
        SealedExit::PackageMerged,
        |v, t| {
            assert_eq!(t.outcomes.len(), 2);
            for (name, n, cost) in [("splice::remove", 4, 1056), ("splice::insert", 2, 634)] {
                let r = check(v, name);
                assert_eq!((r.steps.len(), r.logic_steps), (n, cost));
                let (pairs, rest) = r.steps.as_chunks::<2>();
                assert!(rest.is_empty());
                for [a, b] in pairs {
                    assert_ne!(a.at, b.at);
                    assert_eq!(a.input, b.input);
                    assert_eq!(a.delta, b.delta);
                }
            }
        },
    );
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
fn single_package_links_check_each_original_and_leave_all_other_stacks_in_place() {
    use nera::session::protocol::Failure as ProtocolFailure;
    let lib = include_str!("../support/binder.nera");
    let signed = provider("binder", lib);
    for (n, steps, starts, closes) in [
        (1, 264, 19, 66),
        (2, 709, 46, 210),
        (4, 2575, 124, 1122),
        (5, 0, 0, 0),
        (7, 0, 0, 0),
        (8, 0, 0, 0),
    ] {
        let mut app = String::from(
            "module reader; use binder::Stack; use binder::start; use binder::flip; use binder::close; fn main()->u64 {",
        );
        for i in 0..n {
            app += &format!("let a{i}=start();");
        }
        for i in 0..n {
            app += &format!("let b{i}=flip(a{i});");
        }
        for i in (0..n).rev() {
            app += &format!("let c{i}=close(b{i});");
        }
        app += "return c0;}";
        let proof = caller("reader", &app, "main")
            .verify_caller("reader", &[signed.root()])
            .unwrap();
        let full = CompilerSession::modules(
            db(&[("binder", lib), ("reader", &app)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        let result = full.link_application(&proof, &[], &[&signed]);
        if n >= 5 {
            // The fifth two-way close already has 16 input cases; its 32
            // raw outcomes exceed the frozen case limit before flip replay.
            let v = full.verify("reader").unwrap();
            assert!(v.is_checked());
            let main = &v.verification().unwrap().functions()[&id(&v, "reader::main")];
            let mut closes = std::collections::BTreeMap::<_, usize>::new();
            for call in &main.summary().call_uses {
                if call.symbol == "binder::close" {
                    assert_eq!(call.observation.worlds.len(), 2);
                    *closes.entry(call.observation.instance_site).or_default() += 1;
                }
            }
            assert_eq!(
                closes.values().take(5).copied().collect::<Vec<_>>(),
                [1, 2, 4, 8, 16]
            );
            let (&fifth, _) = closes.iter().nth(4).unwrap();
            assert!(
                matches!(result,Err(LinkError::Protocol(e)) if matches!(&*e,ProtocolFailure::Route{case:0,instance,..} if *instance==fifth))
            );
            let f = id(&v, "binder::flip");
            if n == 8 {
                assert_eq!(
                    algebra::calls(&v, f, &mut LogicBudget::default()),
                    Err(Failure::Budget)
                );
            } else {
                assert_eq!(check(&v, "binder::flip").logic_steps, n * (107 + 52 * n));
            }
            continue;
        }
        let link = result.unwrap();
        let actual = link.checked_protocols().unwrap();
        assert_eq!(
            (actual.sites, actual.logic_steps, link.delivery_steps()),
            (3 * n, steps, 38)
        );
        let report = check(link.preview(), "binder::flip");
        assert_eq!(report.logic_steps, n * (107 + 52 * n));
        assert_eq!(
            actual.conservation.values().copied().collect::<Vec<_>>(),
            [((1 << n) - 1, closes), (n, report.logic_steps), (n, starts)]
        );
        let all = report.steps[0]
            .input
            .owners
            .keys()
            .copied()
            .collect::<BTreeSet<_>>();
        let mut moved = BTreeSet::new();
        for step in &report.steps {
            let mut indices = vec![];
            for flow in &step.delta.flows {
                assert!(moved.insert(flow.source));
                let old = &step.input.owners[&flow.source];
                let new = flow.destination.as_ref().unwrap();
                assert_eq!(old.element, new.element);
                let (Carrier::Stored(from, a), Carrier::Stored(to, b)) = (old.carrier, new.carrier)
                else {
                    panic!()
                };
                assert_ne!(from, to);
                indices.push((a.offset_bytes(), b.offset_bytes()));
            }
            indices.sort();
            assert_eq!(indices, [(0, 0), (8, 16), (16, 8)]);
            assert_eq!(step.delta.frame.len(), 3 * (n - 1));
            let current = step
                .delta
                .flows
                .iter()
                .map(|f| f.source)
                .collect::<BTreeSet<_>>();
            assert_eq!(
                step.delta.frame,
                all.difference(&current).copied().collect()
            );
        }
        if n == 2 {
            let v = link.preview();
            let (_, checked) = super::physical::audited(
                v,
                id(v, "binder::flip"),
                nera::verifier::proof::physical::Target::Calls,
                Some(&report),
            );
            for ((before, after), step) in checked.endpoints().iter().zip(&report.steps) {
                for id in &step.delta.frame {
                    assert_eq!(before.owners[id], after.owners[id]);
                }
            }
        }
        assert_eq!(all, moved);
        assert_eq!(
            interpret(link.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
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

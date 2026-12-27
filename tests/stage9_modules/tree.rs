use super::*;
use nera::{
    predicate_logic::{
        LogicBudget, MAX_SUBSTITUTION_NODES,
        models::tree::{Proof, Side::*, Split},
    },
    verification::{VerificationPreview, verify_source},
    verifier::{
        inductive::replacement::{Columns, Failure as F, History, observe},
        resource_steps,
    },
};
#[path = "../support/tree_repair.rs"]
mod samples;
use samples::{Edit::*, MAIN, small};
fn budget(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}
fn theorem() -> nera::predicate_logic::models::tree::Theorem {
    Proof::propose(&mut LogicBudget::default())
        .unwrap()
        .replay(&mut LogicBudget::default())
        .unwrap()
}
fn columns() -> Columns {
    Columns {
        key: VirFieldId::new(0),
        height: VirFieldId::new(3),
    }
}
fn preview(src: &str) -> VerificationPreview {
    verify_source(&SourceFile::from_text("tree.nera", src), Default::default())
}
fn checked(src: &str) -> (VerificationPreview, VirFunctionId, resource_steps::Plan) {
    let v = preview(src);
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.frontend_issues(),
        v.diagnostics()
    );
    let f = v.validated_unit().unwrap().as_unit().runtime.entry;
    let proof = &v.verification().unwrap().functions()[&f];
    assert!(
        proof.cfg().all_obligations_proven()
            && proof.is_verified()
            && proof.summary().audit_complete
    );
    assert_eq!(proof.summary().state, SummaryState::Closed);
    let plan = resource_steps::propose(&v, f, &mut LogicBudget::default()).unwrap();
    (v, f, plan)
}
fn history(src: &str) -> History {
    let (v, f, plan) = checked(src);
    let h = observe(&v, f, &plan, columns(), &mut LogicBudget::default()).unwrap();
    eprintln!(
        "observation {} replay {:?} writes {:?}",
        h.logic_steps(),
        h.replay(),
        h.writes()
    );
    h
}
#[test]
fn real_nonempty_middle() {
    let h = history(MAIN);
    let b = &mut LogicBudget::default();
    let proof = Proof::propose(b).unwrap();
    let theorem = proof.replay(b).unwrap();
    let out = h
        .insertion(
            &theorem,
            &[Right, Right, Right],
            h.independent().unwrap(),
            b,
        )
        .unwrap();
    h.sorted(b).unwrap();
    assert_eq!(out.frames[2].split, Split::Outer);
    assert_eq!(h.balanced(1, b), Err(F::Balance(out.original)));
    assert_eq!(
        (theorem.logic_steps(), h.logic_steps(), out.logic_steps),
        (865, 2936, 186)
    );
    assert_eq!(h.writes(), [5, 6]);
    assert_eq!(h.transports(), [[4, 5], [4, 4]]);
    let [a, x, middle, y, c] = *h.order(0).unwrap() else {
        panic!()
    };
    assert_eq!(out.original, x);
    assert_eq!(out.result, y);
    assert_eq!(h.order(2).unwrap(), [a, x, middle, y, c, out.member]);
    assert_eq!(
        h.insertion(&theorem, &[Right, Right, Left], out.member, b),
        Err(F::Gap)
    );
    assert_eq!(
        h.insertion(&theorem, &[Right, Right, Right], middle, b),
        Err(F::Identity)
    );
}

#[test]
fn empty_middle_symmetry_double_reassociation_and_the_unchanged_outer_frame() {
    let law = theorem();
    for mirror in [false, true] {
        let (side, other) = if mirror { (Left, Right) } else { (Right, Left) };
        for edit in [Level, Single, Double] {
            for below in [false, true] {
                if below && edit == Level {
                    continue;
                }
                let s = small(edit, below, mirror);
                let h = history(&s);
                let mut path = if below { vec![other] } else { vec![] };
                match edit {
                    Level => path.push(other),
                    Single => path.extend([side, side]),
                    Double => path.extend([side, other]),
                    _ => unreachable!(),
                }
                let b = &mut LogicBudget::default();
                let item = h.independent().unwrap();
                let out = h.insertion(&law, &path, item, b).unwrap();
                h.sorted(b).unwrap();
                assert_eq!(out.frames.len(), path.len());
                assert!(
                    out.frames
                        .iter()
                        .map(|f| f.side)
                        .eq(path.iter().copied().rev())
                );
                if edit == Level {
                    assert_eq!(out.result, out.original);
                    assert_eq!(h.writes(), [2]);
                    assert_eq!(out.frames[0].split, Split::Whole);
                } else {
                    assert_eq!(
                        out.frames[1].split,
                        if edit == Double {
                            Split::Inner(0)
                        } else {
                            Split::Outer
                        }
                    );
                    if below {
                        assert_eq!(out.original, out.result);
                        assert_eq!(out.frames[2].split, Split::Whole);
                        assert!(!out.frames[2].grows);
                    } else {
                        assert_ne!(out.original, out.result);
                        assert_eq!(out.result == item, edit == Double);
                    }
                }
            }
        }
    }
}

#[test]
fn an_inner_grandchild_can_grow_on_either_side_and_must_return_the_inserted_owner_to_its_new_parent()
 {
    let law = theorem();
    for mirror in [false, true] {
        for left in [false, true] {
            let h = history(&samples::inner(left, mirror));
            let (side, other) = if mirror { (Left, Right) } else { (Right, Left) };
            let path = [side, other, if left { other } else { side }];
            let b = &mut LogicBudget::default();
            let out = h
                .insertion(&law, &path, h.independent().unwrap(), b)
                .unwrap();
            assert_eq!(
                out.frames[2].split,
                Split::Inner(if left != mirror { 1 } else { -1 })
            );
            h.sorted(b).unwrap();
            assert_eq!(out.result, h.order(0).unwrap()[2]);
            assert_ne!(out.member, out.result);
        }
    }
}

#[test]
fn two_successive_replacements_keep_the_intermediate_order_and_repair_the_same_gap() {
    let law = theorem();
    for mirror in [false, true] {
        let b = &mut LogicBudget::default();
        let path = if mirror { [Left, Right] } else { [Right, Left] };
        let h = history(&small(Staged, false, mirror));
        assert_eq!(h.writes(), [4, 7, 5]);
        let out = h
            .insertion(&law, &path, h.independent().unwrap(), b)
            .unwrap();
        assert_eq!(out.frames[1].split, Split::Inner(0));
        assert_eq!(h.root(2), Some(out.original));
        assert_eq!(h.root(3), Some(out.member));
        assert_eq!(h.balanced(2, b), Err(F::Balance(out.original)));
        h.preserves_order(1, 2, b).unwrap();
        h.preserves_order(2, 3, b).unwrap();
    }
}

#[test]
fn stale_height_wrong_order_and_an_extra_store_are_distinct_failures() {
    let law = theorem();
    let b = &mut LogicBudget::default();
    let src = small(Single, false, false);
    let stale = history(&src.replace("heavy.height=1;", ""));
    stale.preserves_order(1, 2, b).unwrap();
    stale.balanced(2, b).unwrap();
    assert_eq!(stale.heights(b), Err(F::Height(stale.root(0).unwrap())));
    let key = history(&MAIN.replace("z.key=60;", "z.key=1;"));
    key.insertion(&law, &[Right, Right, Right], key.independent().unwrap(), b)
        .unwrap();
    assert_eq!(key.sorted(b), Err(F::KeyOrder));
    for extra in [
        "heavy.key=42;",
        "heavy.key=9; heavy.key=42;",
        "heavy.right=nil;",
    ] {
        let (v, f, plan) =
            checked(&src.replace("heavy.right=nil;", &format!("{extra} heavy.right=nil;")));
        assert!(matches!(
            observe(&v, f, &plan, columns(), &mut LogicBudget::default()),
            Err(F::Write(_))
        ));
        assert!(v.is_checked());
    }
    let (v, f, plan) = checked(&MAIN.replace(
        "let middle=y.left;",
        "unfold Tree(a,nil,px); fold Tree(a,nil,px); let middle=y.left;",
    ));
    assert!(matches!(
        observe(&v, f, &plan, columns(), &mut LogicBudget::default()),
        Err(F::Frame(_))
    ));
    let (v, f, p) = checked(&src.replace(
        "heavy.height=1;",
        "let limit=18446744073709551615; heavy.height=limit+2;",
    ));
    assert!(matches!(
        observe(&v, f, &p, columns(), &mut LogicBudget::default()),
        Err(F::Arithmetic(_))
    ));
}

#[test]
fn missed_subtree_wrong_parent_and_frozen_descent_fail_before_functional_checking() {
    for (old, new) in [
        ("b.parent=px;", "b.parent=py;"),
        ("heavy.right=middle;", "heavy.right=nil;"),
        ("let middle=y.left;", "let middle=y.right;"),
        (
            "unfold Tree(balanced,nil,nil);",
            "unfold Tree(balanced,nil,nil); assert view.key==20;",
        ),
        (
            "let heavy=first;",
            "let heavy=first; let link=heavy.right; let reader=&*link;",
        ),
    ] {
        let mut src = MAIN.replace(old, new);
        if new.contains("reader") {
            src = src.replace(
                "let middle=y.left;",
                "assert reader.key==42; let middle=y.left;",
            )
        }
        let v = preview(&src);
        assert!(
            v.validated_unit().is_some() && !v.is_checked(),
            "{new}: {:?}",
            v.frontend_issues()
        );
        if let Some(report) = v.verification() {
            assert!(!report.functions().values().all(|f| f.is_verified()));
        }
    }
}

#[test]
fn an_immutable_saved_link_survives_the_original_store_but_does_not_supply_a_token() {
    let src = MAIN
        .replace(
            "heavy.right=middle; b.parent=px;\n    y.left=px;",
            "y.left=px; b.parent=px; heavy.right=middle;",
        )
        .replace(
            "left:ptr<Node>, height:u64, right:ptr<Node>",
            "right:ptr<Node>, height:u64, left:ptr<Node>",
        )
        .replace("Tree", "Region")
        .replace("Node", "Item")
        .replace("left", "low")
        .replace("right", "high")
        .replace("parent", "up")
        .replace("height", "depth");
    let h = history(&src);
    h.insertion(
        &theorem(),
        &[Right, Right, Right],
        h.independent().unwrap(),
        &mut LogicBudget::default(),
    )
    .unwrap();
    let v = preview(MAIN);
    for tamper in 0..3 {
        let mut unit = v.validated_unit().unwrap().as_unit().clone();
        let instructions = &mut unit.runtime.functions[0].blocks[0].instructions;
        let mut cuts = 0;
        let mut replaced = false;
        let mut first = None;
        for op in instructions {
            match &mut op.instruction {
                VirInstruction::PermissionMove { .. } => cuts += 1,
                VirInstruction::PermissionDetachAt {
                    pointer, result, ..
                } if cuts == 2 => {
                    let (a, _) = *first.get_or_insert((*pointer, result.id));
                    if tamper == 0 && *pointer != a {
                        *pointer = a;
                        replaced = true;
                        break;
                    }
                }
                VirInstruction::PermissionAttachAt { child, field, .. }
                    if cuts == 2 && *field == 4 =>
                {
                    if tamper == 1 {
                        *child = first.unwrap().1;
                    } else {
                        *field = 2;
                    }
                    replaced = true;
                    break;
                }
                _ => {}
            }
        }
        assert!(replaced);
        let bad = nera::verification::verify_unit(unit, v.config());
        assert!(
            bad.is_resolved() && !bad.is_checked(),
            "{tamper}: {:?}",
            bad.outcome()
        );
    }
}

#[test]
fn costs_and_token_evidence_are_bound_to_the_checked_body() {
    let (v, f, plan) = checked(MAIN);
    let before = v.verification().unwrap().clone();
    assert_eq!(
        observe(&v, f, &plan, columns(), &mut budget(2935)),
        Err(F::Budget)
    );
    let h = observe(&v, f, &plan, columns(), &mut budget(2936)).unwrap();
    let law = theorem();
    let member = h.independent().unwrap();
    assert_eq!(
        h.insertion(&law, &[Right, Right, Right], member, &mut budget(185)),
        Err(F::Budget)
    );
    h.insertion(&law, &[Right, Right, Right], member, &mut budget(186))
        .unwrap();
    // All checks, including key order, can share ONE default budget. The
    // independent proposal costs are not part of either proof replay.
    let candidate = Proof::propose(&mut LogicBudget::default()).unwrap();
    for size in [4003, 4004] {
        let b = &mut budget(size);
        let law = candidate.replay(b).unwrap();
        let observed = observe(&v, f, &plan, columns(), b).unwrap();
        observed
            .insertion(&law, &[Right, Right, Right], member, b)
            .unwrap();
        assert_eq!(
            observed.sorted(b),
            if size == 4004 { Ok(()) } else { Err(F::Budget) }
        );
    }
    let mut wrong = plan.clone();
    let token = wrong
        .steps
        .iter_mut()
        .find_map(|s| match &mut s.rule {
            resource_steps::Rule::Transport {
                instance: resource_steps::Instance::Concrete { child, .. },
                direction: resource_steps::Direction::Detach { .. },
                ..
            } => Some(child),
            _ => None,
        })
        .unwrap();
    let resource_steps::Rule::Transport {
        instance: resource_steps::Instance::Concrete { parent, .. },
        ..
    } = plan
        .steps
        .iter()
        .find(|s| matches!(s.rule, resource_steps::Rule::Transport { .. }))
        .unwrap()
        .rule
    else {
        panic!()
    };
    assert_ne!(*token, parent);
    *token = parent;
    assert!(matches!(
        observe(&v, f, &wrong, columns(), &mut LogicBudget::default()),
        Err(F::Replay(resource_steps::ReplayError::WrongRule(_)))
    ));
    let mut cols = columns();
    cols.key = cols.height;
    assert_eq!(
        observe(&v, f, &plan, cols, &mut LogicBudget::default()),
        Err(F::Schema)
    );
    assert_eq!(v.verification(), Some(&before));
}

#[test]
fn equal_keys_cannot_exchange_originals_and_order_is_not_balance() {
    let law = theorem();
    for mirror in [false, true] {
        let (side, other) = if mirror { (Left, Right) } else { (Right, Left) };
        let b = &mut LogicBudget::default();
        let h = history(&small(Swapped, false, mirror));
        h.heights(b).unwrap();
        h.sorted(b).unwrap();
        h.balanced(2, b).unwrap();
        assert_eq!(h.preserves_order(1, 2, b), Err(F::Order));
        assert_eq!(
            h.insertion(&law, &[side, side], h.independent().unwrap(), b),
            Err(F::Order)
        );
        let h = history(&small(Over, false, mirror));
        h.preserves_order(1, 2, b).unwrap();
        h.heights(b).unwrap();
        h.sorted(b).unwrap();
        h.balanced(1, b).unwrap();
        assert_eq!(h.balanced(2, b), Err(F::Balance(h.root(2).unwrap())));
        assert_eq!(
            h.insertion(&law, &[other], h.independent().unwrap(), b),
            Err(F::Replacement)
        );
    }
}

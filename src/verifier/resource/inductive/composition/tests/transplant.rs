use super::*;
const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/intrusive-tree.nera"
));

// Locate the physical allocations and the transitions in production CFG
// states. Holder numbers are not interpreted as allocation identities.
fn trace(check: impl FnOnce(&[ResourceState], &crate::VirUnit, [PredicateHolder; 7], [usize; 5])) {
    let preview = crate::verification::verify_source(
        &crate::SourceFile::from_text("transfer.nera", SOURCE),
        Default::default(),
    );
    assert!(preview.is_checked());
    let unit = preview.validated_unit().unwrap().as_unit();
    let f = &unit.runtime.functions[0];
    let b = &f.blocks[0];
    let states = preview.verification().unwrap().functions()[&f.id]
        .cfg()
        .blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let moves: [usize; 5] = b
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| matches!(op.instruction, I::PermissionMove { .. }).then_some(i))
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let allocations = b
        .instructions
        .iter()
        .filter_map(|op| {
            let I::Allocate { pointer_result, .. } = op.instruction else {
                return None;
            };
            let id = AbstractAllocationId::VirAllocationSite(pointer_result.id);
            Some(
                *states[moves[1]]
                    .predicates
                    .compositions
                    .iter()
                    .find(|(_, n)| n.allocation == id)
                    .unwrap()
                    .0,
            )
        })
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    check(states, unit, allocations, moves);
}

#[test]
fn changing_both_owning_parents_preserves_the_actual_inner_edge_and_outside_frames() {
    trace(
        |states, _, [a, b, c, d, s, t, u], [_, initial, _, cut, joined]| {
            let pre = &states[initial].predicates.compositions;
            let middle = &states[cut].predicates.compositions;
            let post = &states[joined].predicates.compositions;
            assert_eq!((pre.len(), middle.len(), post.len()), (7, 7, 7));
            for h in [a, b, c, d, s, t, u] {
                for (nodes, rebuilt) in [(middle, vec![a, b]), (post, vec![a, b, t])] {
                    assert_eq!(pre[&h].allocation, nodes[&h].allocation);
                    assert_eq!(pre[&h].permission, nodes[&h].permission);
                    assert_eq!(pre[&h].pointer, nodes[&h].pointer);
                    assert_eq!(pre[&h].id != nodes[&h].id, rebuilt.contains(&h));
                }
            }
            assert_eq!(pre[&b].parent, Some((pre[&a].id, 2)));
            assert_eq!(middle[&b].parent, None);
            assert!(!middle[&b].attached);
            assert!(middle[&a].children[0].target.is_none());
            assert_eq!(post[&b].parent, Some((post[&t].id, 3)));
            assert_ne!(middle[&b].id, post[&b].id);
            assert_eq!(
                post[&t].children[1].slot.unwrap().source,
                middle[&b].binding.map(|b| b.permission)
            );
            assert_eq!(pre[&t], middle[&t]);
            assert_eq!(pre[&u], middle[&u]);
            assert_eq!(middle[&a], post[&a]);
            assert_eq!(middle[&s], post[&s]);
            for nodes in [middle, post] {
                assert_eq!(nodes[&c].children, pre[&c].children);
                assert_eq!(nodes[&d], pre[&d]);
                assert_eq!(nodes[&c].parent, Some((nodes[&b].id, 3)));
            }
            let mut wrong = states[joined].clone();
            wrong.predicates.compositions.get_mut(&t).unwrap().children[1].slot =
                pre[&a].children[0].slot;
            assert!(audit(&wrong, &mut Default::default()).is_err());
        },
    );
}

#[test]
fn single_root_handoff_rechecks_the_last_slot_frame_and_budget_before_publishing() {
    trace(
        |states, unit, [a, b, _, _, _, t, u], [_, _, _, _, joined]| {
            let before = &states[joined - 1];
            let block = &unit.runtime.functions[0].blocks[0];
            let I::PermissionMove { source, result } = block.instructions[joined].instruction
            else {
                panic!()
            };
            let mut cost = LogicBudget::default();
            let after = before
                .move_composition(source, result.id, &mut cost)
                .unwrap();
            assert_eq!(after, states[joined]);
            let nodes = &before.predicates.compositions;
            let mut same = nodes.clone();
            same.get_mut(&t)
                .unwrap()
                .binding
                .as_mut()
                .unwrap()
                .permission = result.id;
            assert_eq!(after.predicates.compositions, same);
            let early=(0..joined).rev().find(|&i|matches!(block.instructions[i].instruction,I::PermissionAttachAt{parent,..} if parent==source)).unwrap();
            let incomplete = &states[early - 1];
            audit(incomplete, &mut Default::default()).unwrap();
            assert!(
                incomplete
                    .move_composition(source, result.id, &mut Default::default())
                    .is_err()
            );
            for case in 0..6 {
                let mut changed = before.clone();
                let mut budget = LogicBudget::default();
                let mut origin = source;
                match case {
                    0 => origin = nodes[&b].binding.unwrap().permission,
                    1 => changed
                        .predicates
                        .compositions
                        .get_mut(&t)
                        .unwrap()
                        .children
                        .swap(0, 1),
                    2 => {
                        changed
                            .predicates
                            .compositions
                            .get_mut(&t)
                            .unwrap()
                            .children[1]
                            .slot = nodes[&t].children[0].slot
                    }
                    3 => {
                        changed.predicates.compositions.remove(&u);
                    }
                    4 => {
                        changed
                            .predicates
                            .compositions
                            .get_mut(&a)
                            .unwrap()
                            .children[1]
                            .slot = None
                    }
                    _ => budget.charge(cost.remaining() + 1).unwrap(),
                }
                let frozen = changed.clone();
                let e = changed
                    .try_replace(|s| s.move_composition(origin, result.id, &mut budget))
                    .unwrap_err();
                if case == 5 {
                    assert_eq!(e, E::Budget);
                }
                assert_eq!(changed, frozen);
                assert!(changed.value(result.id).is_none());
            }
        },
    );
}

#[test]
fn the_read_view_uses_only_the_real_child_range_and_blocks_transfer_until_end() {
    trace(|states, unit, [_, _, _, leaf, _, t, _], _| {
        let ops = &unit.runtime.functions[0].blocks[0].instructions;
        let start = ops
            .iter()
            .rposition(|op| matches!(op.instruction, I::LoanBeginChecked { .. }))
            .unwrap();
        let I::LoanBeginChecked {
            effect,
            permission_result,
            ..
        } = ops[start].instruction
        else {
            panic!()
        };
        let live = &states[start];
        let view = live.loan(effect.loan).unwrap();
        let child = &live.predicates.compositions[&leaf];
        assert_eq!(view.provenance(), child.permission.provenance());
        assert_eq!(view.actual_range(), child.permission.range());
        let Some(AbstractValue::Permission(token)) = live.value(permission_result.id) else {
            panic!()
        };
        assert_eq!(token.access(), AccessPermission::Read);
        assert_eq!(token.authority(), PermissionAuthority::Loan(effect.loan));
        assert_eq!(token.free_capability(), FreeCapability::No);
        let root = &live.predicates.compositions[&t];
        let retry = |s: &ResourceState| {
            s.move_composition(
                root.binding.unwrap().permission,
                VirValueId::new(9999),
                &mut Default::default(),
            )
        };
        assert_eq!(retry(live), Err(E::Borrowed));
        let mut forged = live.clone();
        forged.loans.remove(&effect.loan);
        assert_eq!(retry(&forged), Err(E::Borrowed));
        let end = ops
            .iter()
            .position(|op| matches!(op.instruction,I::LoanEnd{effect:e} if e.loan==effect.loan))
            .unwrap();
        let paid = &states[end];
        assert_eq!(
            paid.loan(effect.loan).unwrap().activity(),
            LoanActivity::Ended
        );
        assert!(retry(paid).is_ok());
        assert_eq!(paid.predicates.compositions[&leaf], *child);
        let mut wrong = effect;
        wrong.range.end_bytes = 8;
        assert!(
            states[start - 1]
                .begin_position_read(
                    &unit.memory,
                    wrong,
                    child.pointer.memory_access().unwrap(),
                    &mut Default::default()
                )
                .is_err()
        );
    });
}

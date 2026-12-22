use super::*;

#[test]
fn replay_is_not_an_unchanged_owner_return_or_a_successor_permission() {
    let source = include_str!("../../../../../../spec/cases/verify/intrusive-step.nera");
    let prefix = source.split_once("        if next!=end {").unwrap().0;
    let source = format!(
        "{prefix}{}",
        r#"        if next!=end {
            free(root);
            assert next!=end;
            return root;
        } else {
            free(root);
            assert next==end;
            return root;
        }
    }
    return root;
}"#
    );
    let output = crate::analyze(&crate::SourceFile::from_text("pop.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let function = &unit.runtime().functions[1];
    let cfg = crate::analyze_function_cfg(&unit, function.id).unwrap();
    assert!(!cfg.all_obligations_proven());
    let mut branches = vec![];
    for block in &function.blocks {
        let Some(index) = block
            .instructions
            .iter()
            .position(|i| matches!(i.instruction, I::Free { .. }))
        else {
            continue;
        };
        let pair = &block.instructions[index - 1..=index];
        assert!(cfg.obligations().iter().any(|item| {
            let check = item.obligation();
            item.block() == block.id
                && check.source_span() == pair[1].source_span
                && check.status() == crate::verifier::ObligationStatus::Refuted
                && matches!(
                    check.kind(),
                    crate::verifier::ResourceObligationKind::PermissionCanFree { .. }
                )
        }));
        let state = &cfg.blocks()[&block.id].instruction_states().unwrap()[index - 2];
        let (&holder, parent) = state
            .predicates
            .inductive
            .iter()
            .find(|(_, p)| !p.folded)
            .unwrap();
        let opening = parent.opening.as_ref().unwrap().id;
        let Construction::OpaqueOpen(view) = &parent.construction else {
            panic!()
        };
        let child = view.tail.as_ref().unwrap();
        let head = view.carrier.binding.unwrap();
        let (next, end, predicate) = block
            .instructions
            .iter()
            .find_map(|i| match i.instruction {
                I::PointerCompare {
                    left,
                    right,
                    predicate,
                    ..
                } => Some((left, right, predicate)),
                _ => None,
            })
            .unwrap();
        let original = state.clone();
        let mut budget = LogicBudget::default();
        let report =
            replay_head_retirement(state, holder, opening, next, pair, &mut budget).unwrap();
        assert_eq!(report.parent, parent.id);
        assert_eq!(report.allocation, view.carrier.allocation);
        assert_eq!(report.opening, opening);
        branches.push(match report.residual {
            ResidualSegment::Empty(id) => {
                assert_eq!(id, child.id);
                false
            }
            ResidualSegment::Pending(id) => {
                assert_eq!(id, child.id);
                true
            }
        });
        assert_eq!(
            branches.last(),
            Some(&(predicate == crate::VirIntegerPredicate::NotEqual))
        );
        let replay = |s: &ResourceState, id, saved, ops: &[SpannedVirInstruction]| {
            replay_head_retirement(s, holder, id, saved, ops, &mut Default::default())
        };
        assert!(replay(state, opening, end, pair).is_err());
        assert!(replay(state, opening, head.pointer, pair).is_err());
        assert!(replay(state, InductiveOpeningId(opening.0 + 1), next, pair).is_err());
        assert!(replay(state, opening, next, &pair[..1]).is_err());
        let mut wrong = pair.to_vec();
        wrong[1].instruction = I::Free {
            pointer: next,
            permission: head.permission,
        };
        assert!(replay(state, opening, next, &wrong).is_err());
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert!(replay_head_retirement(state, holder, opening, next, pair, &mut short).is_err());
        for mutation in 0..6 {
            let mut changed = state.clone();
            match mutation {
                0 => {
                    changed
                        .predicates
                        .inductive
                        .get_mut(&child.holder)
                        .unwrap()
                        .stale = true
                }
                1 => {
                    changed.predicates.inductive.remove(&child.holder);
                }
                2 => {
                    *changed.value_mut(head.permission).unwrap() = AbstractValue::Permission(
                        view.carrier
                            .permission
                            .with_availability(PermissionAvailability::Consumed),
                    )
                }
                3 => {
                    changed
                        .define_value(
                            VirValueId::new(999),
                            AbstractValue::Permission(view.carrier.permission),
                        )
                        .unwrap();
                }
                4 => {
                    let record = changed.predicates.inductive.get_mut(&holder).unwrap();
                    let Construction::OpaqueOpen(v) = &mut record.construction else {
                        unreachable!()
                    };
                    let snapshot = v.tail.as_mut().unwrap();
                    snapshot.arguments.swap(2, 3);
                    changed
                        .predicates
                        .inductive
                        .get_mut(&child.holder)
                        .unwrap()
                        .arguments = snapshot.arguments.clone();
                }
                _ => changed
                    .allocation_mut(view.carrier.allocation)
                    .unwrap()
                    .mark_dead(),
            }
            assert!(replay(&changed, opening, next, pair).is_err());
        }
        assert_eq!(*state, original);
    }
    branches.sort();
    assert_eq!(branches, [false, true]);
}

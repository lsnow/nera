use super::*;
use crate::{VirBorrowRegionId, VirLoanId, VirLoanKind, VirLocation};
mod transplant;
mod fixture {
    use crate as nera;
    include!("../../../../../tests/support/composition.rs");
}

// Use production CFG states: no token, constructor or allocation is supplied
// by a test-only factory. The right sibling owns its own nonempty subpackage.
fn with_states(check: impl FnOnce(&[ResourceState], &crate::VirUnit, usize)) {
    let vir = fixture::program(2, &[(0, 1), (0, 2), (2, 1)])
        .into_validated()
        .unwrap();
    let unit = vir.resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = &unit.runtime().functions[0];
    let b = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let index = b
        .instructions
        .iter()
        .position(|op| matches!(op.instruction, I::PermissionDetachAt { .. }))
        .unwrap();
    check(states, vir.as_unit(), index);
}

const H: PredicateHolder = PredicateHolder(0);
const L: PredicateHolder = PredicateHolder(1);
const R: PredicateHolder = PredicateHolder(2);
const G: PredicateHolder = PredicateHolder(3);

#[test]
fn only_the_selected_slot_moves_and_the_original_generation_is_retired() {
    with_states(|states, unit, index| {
        let input = &states[index - 1];
        let op = &unit.runtime.functions[0].blocks[0].instructions[index].instruction;
        let I::PermissionDetachAt { result, .. } = op else {
            panic!()
        };
        let mut cost = LogicBudget::default();
        let output = input.transport_position(op, &mut cost).unwrap();
        assert_eq!(output, states[index]);
        let before = &input.predicates.compositions;
        let after = &output.predicates.compositions;
        assert_eq!(before.len(), 4);
        assert_eq!(before[&R], after[&R]);
        assert_eq!(before[&G], after[&G]);
        assert_eq!(before[&H].children[1], after[&H].children[1]);
        assert!(after[&H].children[0].slot.is_none());
        let token = before[&H].children[0].slot.unwrap();
        assert_eq!(token.permission, after[&L].permission);
        assert_eq!(token.child, after[&L].id);
        assert_eq!(after[&L].binding.unwrap().permission, result.id);
        assert_eq!(
            output.value(result.id),
            Some(&AbstractValue::Permission(
                token
                    .permission
                    .with_availability(PermissionAvailability::Consumed)
            ))
        );
        assert_eq!(
            input.value(token.source.unwrap()),
            output.value(token.source.unwrap())
        );
        let I::PermissionDetachAt { parent, field, .. } = *op else {
            panic!()
        };
        let old = I::PermissionAttachAt {
            parent,
            field,
            child: token.source.unwrap(),
        };
        assert!(
            output
                .transport_position(&old, &mut Default::default())
                .is_err()
        );
        let mut retry = op.clone();
        let I::PermissionDetachAt { result, .. } = &mut retry else {
            panic!()
        };
        result.id = VirValueId::new(9000);
        assert!(
            output
                .transport_position(&retry, &mut Default::default())
                .is_err()
        );
        let mut late = LogicBudget::default();
        late.charge(cost.remaining() + 1).unwrap();
        let mut state = input.clone();
        assert_eq!(
            state.try_replace(|s| s.transport_position(op, &mut late)),
            Err(E::Budget)
        );
        assert_eq!(state, *input);

        let rebuilt = states[index..]
            .iter()
            .find(|s| {
                s.predicates.compositions.get(&H).is_some_and(|n| {
                    n.id != before[&H].id && n.children.iter().all(|e| e.slot.is_some())
                })
            })
            .unwrap();
        let mut stale = rebuilt.clone();
        let root = stale.predicates.compositions.get_mut(&H).unwrap();
        assert_eq!(root.allocation, before[&H].allocation);
        assert_eq!(root.children[0].target, before[&H].children[0].target);
        root.children[0].slot.as_mut().unwrap().parent = before[&H].id;
        assert_eq!(audit(&stale, &mut Default::default()), Err(BAD));
    });
}

#[test]
fn composition_audits_the_entire_hidden_frame_before_delivery() {
    with_states(|states, unit, index| {
        let input = &states[index - 1];
        let op = &unit.runtime.functions[0].blocks[0].instructions[index].instruction;
        let nodes = &input.predicates.compositions;
        for case in 0..16 {
            let mut bad = input.clone();
            let map = &mut bad.predicates.compositions;
            match case {
                0 => {
                    map.remove(&G);
                }
                1 => map.get_mut(&H).unwrap().children.swap(0, 1),
                2 => map.get_mut(&H).unwrap().children[1].target = nodes[&H].children[0].target,
                3 => map.get_mut(&R).unwrap().children[0].target = Some((H, nodes[&H].id)),
                4 => map.get_mut(&G).unwrap().parent = Some((nodes[&H].id, 1)),
                5 => map.get_mut(&G).unwrap().id = nodes[&R].id,
                6 => map.get_mut(&R).unwrap().children[0].slot = None,
                7 => map.get_mut(&H).unwrap().children[0].slot = nodes[&H].children[1].slot,
                8 => {
                    map.get_mut(&H).unwrap().children[1]
                        .slot
                        .as_mut()
                        .unwrap()
                        .permission = nodes[&L].permission
                }
                9 => map.get_mut(&R).unwrap().binding = nodes[&L].binding,
                10 => map.get_mut(&G).unwrap().attached = false,
                11 => bad
                    .define_value(
                        VirValueId::new(9001),
                        AbstractValue::Permission(nodes[&G].permission),
                    )
                    .unwrap(),
                12..=15 => {
                    let target = &nodes[&PredicateHolder(case - 12)];
                    bad.define_loan(
                        VirLoanId::new(99),
                        AbstractLoan::new(
                            target.pointer.provenance(),
                            ByteRange::from_start_and_length(0, 8).unwrap(),
                            VirLoanKind::Shared,
                            VirBorrowRegionId::new(0),
                            None,
                            LoanActivity::Active,
                        ),
                    )
                    .unwrap();
                }
                _ => unreachable!(),
            }
            let original = bad.clone();
            let err = bad
                .try_replace(|s| s.transport_position(op, &mut Default::default()))
                .expect_err("damaged frame");
            if case >= 12 {
                assert_eq!(err, E::Borrowed);
            }
            assert_eq!(bad, original, "case {case}");
        }
    });
}

#[test]
fn a_late_bad_child_or_one_missing_budget_unit_publishes_no_partial_group() {
    with_states(|states, unit, _| {
        let fold = unit
            .specs
            .predicate_actions()
            .iter()
            .find(|a| {
                matches!(
                    a.kind,
                    Action::Compose {
                        holder: 0,
                        open: false,
                        ..
                    }
                )
            })
            .unwrap();
        let VirLocation::Instruction { ordinal, .. } = fold.location else {
            panic!()
        };
        let input = &states[ordinal as usize - 1];
        let root = &states[ordinal as usize].predicates.compositions[&H];
        let apply = |s: &ResourceState, a: &Action, b: &mut LogicBudget| {
            s.compose(&unit.memory, &root.declaration, a, b)
        };
        let mut cost = LogicBudget::default();
        let valid = apply(input, &fold.kind, &mut cost).unwrap();
        assert_eq!(valid.predicates, states[ordinal as usize].predicates);
        for case in 0..5 {
            let mut limited = LogicBudget::default();
            let mut action = fold.kind.clone();
            let Action::Compose { children, .. } = &mut action else {
                panic!()
            };
            match case {
                0 => children[1] = children[0],
                1 => children[1] = None,
                2 => children[1] = Some(G.0),
                3 => children.swap(0, 1),
                _ => limited.charge(cost.remaining() + 1).unwrap(),
            }
            let mut state = input.clone();
            let error = state
                .try_replace(|s| apply(s, &action, &mut limited))
                .unwrap_err();
            if case == 4 {
                assert_eq!(error, E::Budget);
            }
            assert_eq!(state, *input);
            assert_eq!(state.next_predicate_scope, input.next_predicate_scope);
        }
    });
}

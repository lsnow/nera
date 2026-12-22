use super::*;
use crate::{
    InductivePredicateActionKind as Kind, InductivePredicateCarrier as Carrier,
    VirInstruction as I, VirPredicateActionKind as Action,
};

mod fixture {
    use crate::*;
    include!("../../../../../tests/support/handoff.rs");
}

#[test]
fn a_closed_step_funds_exactly_one_successor_move_or_finishes_the_base() {
    let vir = fixture::handoff_unit();
    let unit = vir.resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = &unit.runtime().functions[0];
    let [block] = main.blocks.as_slice() else {
        panic!()
    };
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut requests = vir
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .filter_map(|a| {
            let Action::Inductive(r) = &a.kind else {
                return None;
            };
            let Kind::Unfold {
                carrier: Carrier::Step { tail, .. },
                ..
            } = r.kind
            else {
                return None;
            };
            Some((r, PredicateHolder(tail)))
        });
    let mut prior = None;
    let mut cursor: Option<(usize, ResourceState)> = None;
    let mut count = 0;
    let mut obsolete = Vec::new();
    for (i, op) in block.instructions.iter().enumerate() {
        if !matches!(op.instruction, I::Free { .. }) {
            continue;
        }
        let (request, tail) = requests.next().unwrap();
        let holder = PredicateHolder(request.holder);
        let start = i - 4;
        // The recorded state immediately preceding the load already includes
        // its located unfold. Replay only runtime instructions up to that point,
        // threading the previous handoff itself, not a fresh CFG snapshot.
        let (from, state) = cursor
            .take()
            .unwrap_or_else(|| (start - 1, states[start - 2].clone()));
        let gap = crate::verifier::transfer::transfer_instruction_sequence_with_memory(
            &state,
            &block.instructions[from..start],
            &vir.as_unit().memory,
        )
        .unwrap();
        assert!(gap.all_obligations_proven());
        let input = gap.state();
        let parent = input.inductive_predicate_instance(holder).unwrap();
        let head = parent.construction.step().unwrap();
        let child = &input.predicates.sealed_inductive[&head.tail];
        let next = child.construction.step();
        if let Some((id, binding)) = prior {
            assert_eq!((parent.id, head.binding), (id, Some(binding)));
        }
        let mut effect = StepEffect::Unfold {
            holder,
            tail,
            instance: parent.id,
            parameters: request
                .parameters
                .iter()
                .zip(&parent.definition.body.parameters)
                .map(|(&id, p)| {
                    let LogicType::Address(access) = p.ty else {
                        panic!()
                    };
                    VirValue {
                        id,
                        ty: VirType::Pointer { access },
                    }
                })
                .collect(),
            witnesses: vec![None; parent.definition.body.step.witnesses.len()],
        };
        // The ordinary CFG keeps the allocating pointer in its spec action.
        // The composed transition threads the saved runtime pointer instead.
        if let StepEffect::Unfold { parameters, .. } = &mut effect {
            parameters[0].id = head.binding.unwrap().pointer;
        }
        let end = i + 1 + usize::from(next.is_some());
        let code = &block.instructions[start..=end];
        let run = |state: &ResourceState,
                   code: &[crate::SpannedVirInstruction],
                   budget: &mut LogicBudget| {
            transfer_segment_head(state, parent.definition.module, &effect, code, budget)
        };
        let before = input.clone();
        let mut budget = LogicBudget::default();
        let mut result = run(input, code, &mut budget).unwrap();
        assert_eq!(result.retired, head.allocation);
        assert_eq!(
            result.state.allocation(head.allocation).unwrap().liveness(),
            LivenessState::Dead
        );
        let mut expected_values = states[end].values().clone();
        for id in &obsolete {
            expected_values.remove(id);
        }
        assert_eq!(result.state.values(), &expected_values);
        assert_eq!(result.state.allocations(), states[end].allocations());
        assert_eq!(
            result.state.predicates.sealed_inductive,
            states[end].predicates.sealed_inductive
        );
        assert_eq!(
            result.state.predicate_instance_count(),
            usize::from(next.is_some())
        );
        if let Some(next) = next {
            let (id, new) = result.remaining.unwrap();
            assert_eq!(id, child.id);
            let old = next.binding.unwrap();
            assert_eq!(new.pointer, result.successor);
            assert_ne!(new.pointer, old.pointer);
            assert_eq!(
                result.state.value(result.successor),
                result.state.value(old.pointer)
            );
            assert_ne!(new.permission, old.permission);
            let mut expected = states[end].predicates.clone();
            expected
                .inductive
                .get_mut(&tail)
                .unwrap()
                .construction
                .carrier_mut()
                .unwrap()
                .binding = Some(new);
            assert_eq!(result.state.predicates, expected);
            assert_eq!(
                result.state.value(old.permission),
                result.state.value(new.permission)
            );
            let mut wrong = code.to_vec();
            let I::PermissionMove { source, .. } = &mut wrong.last_mut().unwrap().instruction
            else {
                panic!()
            };
            *source = head.binding.unwrap().permission;
            assert!(run(input, &wrong, &mut Default::default()).is_err());
            let mut lost = input.clone();
            lost.predicates
                .sealed_inductive
                .get_mut(&child.id)
                .unwrap()
                .construction
                .carrier_mut()
                .unwrap()
                .binding = None;
            assert!(run(&lost, code, &mut Default::default()).is_err());
            // The new binding must suffice even if neither original SSA
            // coordinate survives into the next iteration.
            for id in [old.pointer, old.permission] {
                result.state.values.remove(&id).unwrap();
                obsolete.push(id);
            }
            let mut duplicate = input.clone();
            duplicate
                .define_value(
                    VirValueId::new(999),
                    AbstractValue::Permission(next.permission),
                )
                .unwrap();
            assert!(run(&duplicate, code, &mut Default::default()).is_err());
        } else {
            assert!(result.remaining.is_none());
            assert!(result.state.predicates.sealed_inductive.is_empty());
            let mut extra = code.to_vec();
            let mut fake = block
                .instructions
                .iter()
                .find(|op| matches!(op.instruction, I::PermissionMove { .. }))
                .unwrap()
                .clone();
            if let I::PermissionMove { source, .. } = &mut fake.instruction {
                *source = head.binding.unwrap().permission;
            }
            extra.push(fake);
            assert!(run(input, &extra, &mut Default::default()).is_err());
        }
        assert!(run(&result.state, code, &mut Default::default()).is_err());
        assert!(run(input, &code[..code.len() - 1], &mut Default::default()).is_err());
        let mut wrong = code.to_vec();
        wrong.swap(3, 4);
        assert!(run(input, &wrong, &mut Default::default()).is_err());
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert!(run(input, code, &mut short).is_err());
        assert_eq!(before, *input);
        prior = result.remaining;
        cursor = Some((end + 1, result.state));
        count += 1;
    }
    assert_eq!(count, 3);
    assert!(prior.is_none());
}

#[test]
fn saved_link_to_another_node_does_not_move_its_permission() {
    use crate::verifier::{ObligationStatus, ResourceObligationKind as K};
    let mut raw = fixture::handoff_unit().as_unit().clone();
    let code = &mut raw.runtime.functions[0].blocks[0].instructions;
    let at = code
        .iter()
        .enumerate()
        .filter(|(_, op)| matches!(op.instruction, I::Free { .. }))
        .nth(1)
        .unwrap()
        .0;
    let I::Load { result, .. } = code[at - 3].instruction else {
        panic!()
    };
    let I::Free {
        ref mut pointer, ..
    } = code[at].instruction
    else {
        panic!()
    };
    *pointer = result.id;
    let span = code[at].source_span;
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&unit.runtime().functions[0].id]
            .cfg()
            .obligations()
            .iter()
            .any(|o| {
                let check = o.obligation();
                check.source_span() == span
                    && check.status() == ObligationStatus::Refuted
                    && matches!(check.kind(), K::PermissionMatchesAllocation { .. })
            })
    );
}

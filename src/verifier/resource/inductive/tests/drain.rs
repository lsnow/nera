//! Re-run each head retirement on the actual post-free state, before the
//! next owner move. No new owner, child identity or tail may be introduced.
use super::*;
use crate::VirInstruction as I;

#[test]
fn retained_successors_keep_their_owners_and_only_observe_the_dead_link() {
    let source = include_str!("../../../../../spec/cases/verify/intrusive-drain.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("drain.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = &unit.runtime().functions[0];
    let [block] = main.blocks.as_slice() else {
        panic!()
    };
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut previous = None;
    let mut count = 0;
    let mut links = 0;
    for (ins, s) in block.instructions.iter().zip(states) {
        if let I::Load { result, .. } = ins.instruction
            && let Some(AbstractValue::Pointer(value)) = s.value(result.id)
            && let Some(AddressOrigin::RetiredLink {
                head, predecessor, ..
            }) = value.address_origin
        {
            links += 1;
            assert_eq!(value.provenance(), AbstractProvenance::Unknown);
            let expected = AbstractPointer::new(
                AbstractProvenance::Known(predecessor),
                U64Interval::exact(0),
                GuaranteedAlignment::one(),
            );
            assert_eq!(s.retired_link_matches(*value, expected), Some(true));
            let mut changed = s.clone();
            changed
                .allocation_mut(head)
                .unwrap()
                .clear_address_contents();
            assert_eq!(changed.retired_link_matches(*value, expected), None);
            let mut stale = s.clone();
            stale
                .predicates
                .inductive
                .values_mut()
                .find(|p| !p.folded)
                .unwrap()
                .stale = true;
            assert_eq!(stale.retired_link_matches(*value, expected), None);
            let mut reused = s.clone();
            reused
                .allocation_mut(predecessor)
                .unwrap()
                .set_liveness(LivenessState::Live);
            assert_eq!(reused.retired_link_matches(*value, expected), None);
        }
        if !matches!(ins.instruction, I::Free { .. }) {
            continue;
        }
        count += 1;
        let (&holder, record) = s
            .predicates
            .inductive
            .iter()
            .find(|(_, p)| !p.folded)
            .unwrap();
        let head = record.construction.step().unwrap();
        if let Some((child, owner, prior)) = previous {
            assert_eq!(
                (record.id, head.allocation, head.retired_predecessor),
                (child, owner, Some(prior))
            );
        } else {
            assert!(head.retired_predecessor.is_none());
        }
        let (&tail, child) = s
            .predicates
            .inductive
            .iter()
            .find(|(_, p)| p.id == head.tail)
            .unwrap();
        assert!(child.folded);
        let effect = StepEffect::Finish {
            holder,
            instance: record.id,
            opening: s.inductive_opening(holder).unwrap(),
            tail: TailDisposition::Retain { holder: tail },
        };
        let run = |state: &ResourceState, budget: &mut LogicBudget| {
            step::transfer_step_with_budget(
                state,
                &record.memory,
                &record.definition,
                record.definition.module,
                &effect,
                None,
                budget,
            )
        };
        let before = s.clone();
        let mut budget = LogicBudget::default();
        let after = run(s, &mut budget).unwrap();
        assert_eq!(after.values(), s.values());
        assert_eq!(after.allocations(), s.allocations());
        assert_eq!(
            after.predicates.sealed_inductive,
            s.predicates.sealed_inductive
        );
        assert!(!after.predicates.inductive.contains_key(&holder));
        assert!(run(&after, &mut LogicBudget::default()).is_err());
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert!(run(s, &mut short).is_err());
        assert_eq!(*s, before);
        let mut expected = child.clone();
        if let Some(step) = expected.construction.step_mut() {
            assert!(step.retired_predecessor.is_none());
            step.retired_predecessor = Some(head.allocation);
            previous = Some((child.id, step.allocation, head.allocation));
            let mut bad = s.clone();
            bad.predicates.inductive.get_mut(&tail).unwrap().stale = true;
            assert!(run(&bad, &mut LogicBudget::default()).is_err());
            let mut wrong = s.clone();
            let segment = crate::predicate_logic::auxiliary::induction::segment_shape(
                &record.definition.body,
            )
            .unwrap();
            let (prev, _) = segment.predecessor.unwrap();
            wrong.predicates.inductive.get_mut(&tail).unwrap().arguments[prev] =
                child.arguments[segment.end].clone();
            assert!(run(&wrong, &mut LogicBudget::default()).is_err());
        } else {
            assert_eq!(child.branch(), Some(BranchId::Base));
        }
        assert_eq!(after.predicates.inductive[&tail], expected);
    }
    assert_eq!((count, links), (3, 2));
}

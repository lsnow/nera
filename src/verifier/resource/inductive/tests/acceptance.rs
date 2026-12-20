//! Check actual caller states: moving a carrier does not rename a hidden tail.
use super::*;
use crate::VirInstruction as I;
const MOVE: &str = include_str!("../../../../../spec/cases/verify/inductive-move.nera");

#[test]
fn moves_and_the_call_keep_the_exact_hidden_chain_until_cleanup() {
    let out = crate::analyze(&crate::SourceFile::from_text("move.nera", MOVE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0() && report.trust_report().entries().is_empty());
    let f = &unit.runtime().functions[0];
    let main = &report.functions()[&f.id];
    let [call] = main.summary().call_uses.as_slice() else {
        panic!()
    };
    assert_eq!(
        call.outcome,
        crate::verifier::summary::CallSummaryOutcome::Applied
    );
    let [block] = f.blocks.as_slice() else {
        panic!()
    };
    let states = main.cfg().blocks()[&block.id].instruction_states().unwrap();
    let transitions = block
        .instructions
        .iter()
        .enumerate()
        .filter(|(_, ins)| matches!(ins.instruction, I::PermissionMove { .. } | I::Call { .. }))
        .collect::<Vec<_>>();
    assert_eq!(transitions.len(), 4);
    let closed = &states[transitions[0].0 - 1];
    // A movable constructed package is not a stable opaque loop frame.
    assert!(!closed.stable_inductive_loop_frame());
    assert!(!closed.inductive_loop_resources_match(closed));
    let mut destination = ResourceState::new();
    assert!(!destination.inherit_inductive_loop_frame(closed));
    assert_eq!(destination, ResourceState::new());
    let original = &closed.predicates;
    let (&holder, root) = original.inductive.first_key_value().unwrap();
    let head = root.construction.step().unwrap();
    let tail = &original.sealed_inductive[&head.tail];
    let child = tail.construction.step().unwrap();
    let base = &original.sealed_inductive[&child.tail];
    assert_eq!(base.branch(), Some(BranchId::Base));
    assert_eq!(original.sealed_inductive.len(), 2);
    assert_ne!(head.allocation, child.allocation);
    let mut prior = head.binding.unwrap().permission;
    let mut carriers = BTreeSet::from([prior]);
    for (index, ins) in transitions {
        let state = &states[index];
        assert_eq!(state.predicates.sealed_inductive, original.sealed_inductive);
        assert_eq!(state.predicates.inductive.len(), 1);
        let current = &state.predicates.inductive[&holder];
        assert!(current.is_folded());
        assert_eq!(current.id, root.id);
        let step = current.construction.step().unwrap();
        assert_eq!((step.allocation, step.tail), (head.allocation, tail.id));
        let next = step.binding.unwrap().permission;
        assert!(carriers.insert(next));
        match &ins.instruction {
            I::PermissionMove { source, result } => assert_eq!((*source, result.id), (prior, next)),
            I::Call {
                arguments, results, ..
            } => {
                assert!(arguments.contains(&prior));
                assert!(
                    results
                        .iter()
                        .any(|r| r.id == next && r.ty == VirType::Permission)
                );
            }
            _ => unreachable!(),
        }
        assert_eq!(state.inductive_carrier_claims(prior), 0);
        assert_eq!(state.inductive_carrier_claims(next), 1);
        assert!(
            matches!(state.value(prior),Some(AbstractValue::Permission(p)) if p.availability()==PermissionAvailability::Consumed)
        );
        prior = next;
    }
    let releases = block
        .instructions
        .iter()
        .zip(states)
        .filter_map(|(ins, s)| matches!(ins.instruction, I::Free { .. }).then_some(s))
        .collect::<Vec<_>>();
    let [outer, both] = releases[..] else {
        panic!()
    };
    assert_eq!(
        outer.allocation(head.allocation).unwrap().liveness(),
        LivenessState::Dead
    );
    assert_eq!(
        outer.allocation(child.allocation).unwrap().liveness(),
        LivenessState::Live
    );
    for state in [outer, both] {
        let parent = &state.predicates.inductive[&holder];
        let step = parent.construction.step().unwrap();
        let opening = parent.opening.as_ref().unwrap();
        assert_eq!(opening.tail, cleanup::TailReceipt::Pending);
        assert_eq!(
            cleanup::check_finish(state, step, opening, TailDisposition::Finished),
            Err(PredicateError::OutstandingCleanup)
        );
        // Retention requires the direct child, not another open responsibility.
        let (&direct, _) = state
            .predicates
            .inductive
            .iter()
            .find(|(_, p)| p.id == tail.id)
            .unwrap();
        assert_eq!(
            cleanup::check_finish(
                state,
                step,
                opening,
                TailDisposition::Retain { holder: direct }
            ),
            Ok(())
        );
        assert_eq!(
            cleanup::check_finish(state, step, opening, TailDisposition::Retain { holder }),
            Err(PredicateError::OutstandingCleanup)
        );
    }
    let [exit] = main.cfg().returns() else {
        panic!()
    };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    assert!(exit.state().predicates.sealed_inductive.is_empty());
    for id in [head.allocation, child.allocation] {
        let a = exit.state().allocation(id).unwrap();
        assert_eq!(
            (a.liveness(), a.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    }
}

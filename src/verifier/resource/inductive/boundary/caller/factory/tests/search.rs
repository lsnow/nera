use super::*;
use crate::{
    VirLocation,
    verifier::inductive::extraction::{Case, ExtractionFailure, transfer_segment_extraction},
};

fn program() -> crate::ValidatedVirUnit {
    modules(
        [
            (
                "search",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/search.nera"
                )),
            ),
            (
                "found",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/found.nera"
                )),
            ),
        ],
        "found",
    )
}

#[test]
fn search_unknown_comparison_restricted_domain_and_late_budget_never_publish_a_miss() {
    let unit = program();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let entry = unit.as_unit().runtime.entry;
    let block = &resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == entry)
        .unwrap()
        .blocks[0];
    let (index, args) = block
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match &op.instruction {
            VirInstruction::Call { arguments, .. } => Some((i, arguments)),
            _ => None,
        })
        .nth(2)
        .unwrap();
    let site = VirLocation::Instruction {
        function: entry,
        block: block.id,
        ordinal: index as u64,
    };
    let state = &report.functions()[&entry].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap()[index - 1];
    let holder = *state
        .predicates
        .inductive
        .iter()
        .find(|(_, r)| r.construction.step().unwrap().binding.unwrap().permission == args[1])
        .unwrap()
        .0;
    let other = *state
        .predicates
        .inductive
        .keys()
        .find(|h| **h != holder)
        .unwrap();
    let selected = checked(state, holder, &mut LogicBudget::default()).unwrap();
    let frame = checked(state, other, &mut LogicBudget::default()).unwrap();
    let instance = state.predicates.inductive[&holder].id;
    let run = |state: &ResourceState, budget: &mut LogicBudget| {
        transfer_segment_extraction(
            state,
            &resolved,
            site,
            holder,
            instance,
            PredicateHolder(999),
            budget,
        )
    };
    let mut budget = LogicBudget::default();
    let ok = run(state, &mut budget).unwrap();
    assert!(ok.detached.is_some());
    let mut late = LogicBudget::default();
    late.charge(budget.remaining() + 1).unwrap();
    let original = state.clone();
    assert_eq!(
        run(state, &mut late).unwrap_err(),
        ExtractionFailure::Budget
    );
    assert_eq!(*state, original);
    let first = state.predicates.sealed_inductive[&selected.hidden[0]]
        .construction
        .step()
        .unwrap();
    let second = state.predicates.sealed_inductive[&selected.hidden[1]]
        .construction
        .step()
        .unwrap();
    // Forget the key only. clear_scalar_contents also removes the two
    // address cells, which would fail the earlier spine audit instead.
    let key = ByteRange::from_start_and_length(0, 8).unwrap();
    for case in 0..8 {
        let mut changed = state.clone();
        match case {
            0 => {
                *changed.value_mut(args[2]).unwrap() =
                    AbstractValue::U64(U64Interval::new(10, 50).unwrap())
            }
            1 => changed
                .allocation_mut(first.allocation)
                .unwrap()
                .forget_scalar_contents(key),
            2 => changed
                .allocation_mut(second.allocation)
                .unwrap()
                .forget_scalar_contents(key),
            3 => {
                let a = changed.allocation_mut(first.allocation).unwrap();
                let (range, access, p) = a
                    .raw_observations(resolved.runtime().memory)
                    .find(|(_, _, p)| *p == second.pointer)
                    .unwrap();
                a.record_address_content(
                    range,
                    access,
                    p.with_domain(crate::VirPointerDomain::Unknown),
                );
            }
            4 => {
                changed
                    .predicates
                    .sealed_inductive
                    .get_mut(&selected.hidden[1])
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = None
            }
            5 => {
                changed
                    .predicates
                    .sealed_inductive
                    .get_mut(frame.hidden.last().unwrap())
                    .unwrap()
                    .stale = true
            }
            6 => {
                changed
                    .predicates
                    .sealed_inductive
                    .get_mut(&frame.hidden[1])
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = Some(instance)
            }
            _ => changed.next_predicate_scope = instance.0,
        }
        let frozen = changed.clone();
        let err = run(&changed, &mut LogicBudget::default()).unwrap_err();
        if case <= 2 {
            assert_eq!(err, ExtractionFailure::Instruction(site))
        }
        assert_eq!(changed, frozen);
    }
    // A decided earlier hit does not require an equality on a later key.
    let mut early = state.clone();
    *early.value_mut(args[2]).unwrap() = AbstractValue::U64(U64Interval::exact(11));
    early
        .allocation_mut(second.allocation)
        .unwrap()
        .forget_scalar_contents(key);
    assert!(
        run(&early, &mut LogicBudget::default())
            .unwrap()
            .detached
            .is_some()
    );
    let extraction = report
        .functions()
        .values()
        .find_map(|f| f.summary().extraction.as_ref())
        .unwrap();
    assert_eq!(extraction.exits[4].0, Case::ThereHit);
}

#[test]
fn search_residual_requires_the_exact_new_edges_and_cannot_be_lent_to_the_frame() {
    let unit = program();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let entry = unit.as_unit().runtime.entry;
    let f = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == entry)
        .unwrap();
    let (b,index)=f.blocks.iter().find_map(|b|b.instructions.iter().position(|op|matches!(&op.instruction,VirInstruction::Call{arguments,..} if arguments.len()==5)).map(|i|(b,i))).unwrap();
    let state = &report.functions()[&entry].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap()[index - 1];
    check_frame(state).unwrap();
    let (&holder, record) = state
        .predicates
        .inductive
        .iter()
        .find(|(_, r)| r.construction.step().unwrap().residual.is_some())
        .unwrap();
    let other = *state
        .predicates
        .inductive
        .keys()
        .find(|h| **h != holder)
        .unwrap();
    let selected = checked(state, holder, &mut LogicBudget::default()).unwrap();
    let receipt = record.construction.step().unwrap().residual.clone();
    for case in 0..3 {
        let mut bad = state.clone();
        match case {
            0 => {
                bad.predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .residual = None
            }
            1 => {
                bad.predicates
                    .inductive
                    .get_mut(&other)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .residual = receipt.clone()
            }
            _ => {
                // Consistently rename only the Base and its unique incoming
                // edge. Shape and owner numbers still agree, generation does not.
                let new = bad.fresh_inductive_id().unwrap();
                let mut base = bad
                    .predicates
                    .sealed_inductive
                    .remove(selected.hidden.last().unwrap())
                    .unwrap();
                base.id = new;
                bad.predicates.sealed_inductive.insert(new, base);
                bad.predicates
                    .sealed_inductive
                    .get_mut(&selected.hidden[selected.hidden.len() - 2])
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .tail = new;
            }
        }
        assert!(check_frame(&bad).is_err(), "{case}");
    }
}

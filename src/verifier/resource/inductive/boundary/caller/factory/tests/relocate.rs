use super::*;
use crate::{
    VirBorrowRegionId, VirLoanId, VirLoanKind, VirLocation,
    verifier::inductive::extraction::{self, ExtractionFailure, Obligation},
};

fn unit() -> crate::ValidatedVirUnit {
    modules(
        [
            (
                "relocate",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/relocate.nera"
                )),
            ),
            (
                "rehome",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/rehome.nera"
                )),
            ),
        ],
        "rehome",
    )
}

#[test]
fn relocate_uses_both_exact_tokens_retires_the_old_edges_and_preserves_the_frame_atomically() {
    let unit = unit();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let entry = unit.as_unit().runtime.entry;
    let (id, proof) = report
        .functions()
        .iter()
        .find_map(|(id, f)| Some((*id, f.summary().insertion.as_ref()?)))
        .unwrap();
    let f = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == entry)
        .unwrap();
    let (block, index, arguments) = f
        .blocks
        .iter()
        .find_map(|b| {
            b.instructions
                .iter()
                .enumerate()
                .find_map(|(i, op)| match &op.instruction {
                    VirInstruction::Call {
                        target, arguments, ..
                    } if resolved.runtime().call_target_id(target) == Some(id) => {
                        Some((b, i, arguments))
                    }
                    _ => None,
                })
        })
        .unwrap();
    let site = VirLocation::Instruction {
        function: entry,
        block: block.id,
        ordinal: index as u64,
    };
    let states = report.functions()[&entry].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let input = &states[index - 1];
    let Some(Obligation::Detached(receipt, generation)) = input.predicates.extraction else {
        panic!()
    };
    let binding = PredicateBinding {
        pointer: arguments[0],
        permission: arguments[1],
    };
    let roots = &input.predicates.inductive;
    let (&target, root) = roots
        .iter()
        .find(|(_, r)| r.construction.step().unwrap().binding == Some(binding))
        .unwrap();
    let (&other, frame) = roots
        .iter()
        .find(|(h, _)| **h != target && **h != receipt)
        .unwrap();
    let item = roots[&receipt].construction.step().unwrap();
    let destination = root.construction.step().unwrap();
    let neighbour = &input.predicates.sealed_inductive[&destination.tail];
    let frame_child = frame.construction.step().unwrap().tail;
    let original = input.clone();
    let run = |s: &ResourceState, budget: &mut LogicBudget| {
        extraction::insert(s, &resolved, site, proof, budget)
    };
    let mut budget = LogicBudget::default();
    let valid = run(input, &mut budget).unwrap();
    let result = &valid.state;
    assert_eq!(result, &states[index]);
    assert_eq!(*input, original);
    assert_eq!(
        input.delivery_originals(item.binding.unwrap()).unwrap(),
        [(item.pointer, item.permission)]
    );
    assert_eq!(input.delivery_originals(binding).unwrap().len(), 2);
    assert!(result.predicates.extraction.is_none());
    assert!(!result.predicates.inductive.contains_key(&receipt));
    assert_eq!(&result.predicates.inductive[&other], frame);
    let held = checked(input, other, &mut LogicBudget::default()).unwrap();
    for id in held.hidden {
        assert_eq!(
            input.predicates.sealed_inductive[&id],
            result.predicates.sealed_inductive[&id]
        );
    }
    let checked = checked(result, target, &mut LogicBudget::default()).unwrap();
    assert_eq!(checked.hidden.len(), 3);
    let new_head = &result.predicates.inductive[&target];
    let inserted = &result.predicates.sealed_inductive[&checked.hidden[0]];
    let right = &result.predicates.sealed_inductive[&checked.hidden[1]];
    assert_eq!(
        inserted.construction.step().unwrap().permission,
        item.permission
    );
    assert_eq!(
        inserted.construction.step().unwrap().attached_to,
        Some(new_head.id)
    );
    assert_eq!(
        right.construction.step().unwrap().attached_to,
        Some(inserted.id)
    );
    assert_eq!(
        right.construction.step().unwrap().tail,
        neighbour.construction.step().unwrap().tail
    );
    for stale in [root.id, generation, neighbour.id] {
        assert!(!result.predicates.sealed_inductive.contains_key(&stale));
        assert!(result.predicates.inductive.values().all(|r| r.id != stale));
    }
    assert_eq!(result.allocations().len(), input.allocations().len());
    assert!(run(result, &mut LogicBudget::default()).is_err());
    let mut late = LogicBudget::default();
    late.charge(budget.remaining() + 1).unwrap();
    assert_eq!(run(input, &mut late).err(), Some(ExtractionFailure::Budget));
    assert_eq!(*input, original);
    for case in 0..12 {
        let mut bad = input.clone();
        match case {
            0 => bad.predicates.extraction = None,
            1 => bad.predicates.extraction = Some(Obligation::Detached(receipt, root.id)),
            2 => bad.predicates.inductive.get_mut(&receipt).unwrap().stale = true,
            3 => {
                *bad.value_mut(arguments[3]).unwrap() = AbstractValue::Permission(
                    item.permission
                        .with_availability(PermissionAvailability::Consumed),
                )
            }
            4 => {
                bad.predicates
                    .sealed_inductive
                    .get_mut(&frame_child)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = Some(root.id)
            }
            5 => {
                bad.predicates
                    .sealed_inductive
                    .get_mut(&destination.tail)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = None
            }
            6 => bad.next_predicate_scope = generation.0,
            7 => bad
                .allocation_mut(item.allocation)
                .unwrap()
                .clear_address_contents(),
            8 => bad
                .define_value(
                    crate::VirValueId::new(900),
                    AbstractValue::Permission(item.permission),
                )
                .unwrap(),
            9 => {
                *bad.value_mut(arguments[2]).unwrap() = AbstractValue::Pointer(destination.pointer)
            }
            _ => {
                let target = if case == 10 { item } else { destination };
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
        }
        let frozen = bad.clone();
        assert!(run(&bad, &mut LogicBudget::default()).is_err(), "{case}");
        assert_eq!(bad, frozen);
    }
    let mut wrong = proof.clone();
    wrong.exits.swap(0, 1);
    assert!(
        extraction::insert(input, &resolved, site, &wrong, &mut LogicBudget::default()).is_err()
    );
    assert_eq!(*input, original);
}

#[test]
fn relocate_both_dispositions_and_each_input_footprint_must_be_sealed() {
    use crate::verifier::summary::SummaryValue;
    let unit = unit();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let (&id, f) = report
        .functions()
        .iter()
        .find(|(_, f)| f.summary().insertion.is_some())
        .unwrap();
    let summary = f.summary();
    assert_eq!(summary.segment_exit(), Some(SegmentExit::Inserted));
    for case in 0..10 {
        let mut bad = summary.clone();
        let Knowledge::Known(alts) = &mut bad.normal_returns else {
            panic!()
        };
        let w = &mut alts[0].worlds[1];
        match case {
            0 => w.resources.swap(0, 1),
            1 => w.resources[1].ownership = OwnershipState::Unowned,
            2 => w.resources[1].liveness = LivenessState::Dead,
            3 => w.return_evidence = 0,
            4 => w.effects.may_free = Knowledge::Unknown,
            5 => {
                let SummaryValue::Permission(p) = &mut w.values[1].value else {
                    panic!()
                };
                p.resource = Knowledge::Known(w.resources[1].name.clone());
            }
            6 => bad.inputs.swap(0, 2),
            7 => bad.insertion.as_mut().unwrap().exits.swap(0, 1),
            8 => bad.input_resources[1].ownership = OwnershipState::Unowned,
            _ => bad.effects.may_write = Knowledge::Known(vec![]),
        }
        assert!(bad.segment_exit().is_none(), "{case}");
        assert!(
            bad.validate_structure(&resolved, id, Default::default())
                .is_err(),
            "{case}"
        );
    }
}

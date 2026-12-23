use super::*;
use crate::VirInstruction;
use crate::verifier::contract::inductive::Interface;
use decomposition::{DecompositionRequest, check_decomposition};

#[test]
fn detached_owner_frames_the_same_call_but_its_membership_must_be_reestablished() {
    let src = include_str!("../../../../../spec/cases/verify/intrusive-membership.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("membership.nera", src));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let [main, scan, _] = unit.runtime().functions else {
        panic!()
    };
    let interface = Interface::instantiate(unit.as_unit(), scan.id)
        .unwrap()
        .unwrap();
    let b = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let calls = b
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match &op.instruction {
            VirInstruction::Call {
                target,
                arguments,
                results,
            } if target.symbol == scan.name => Some((i, arguments, results)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(first, _, _), (i, args, results), (last, _, _)] = calls[..] else {
        panic!()
    };
    let original = &states[first - 1];
    let input = &states[i - 1];
    let final_list = &states[last - 1];
    let before = input.clone();
    let (&holder, receipt) = input
        .predicates
        .inductive
        .iter()
        .find(|(h, _)| input.has_detached_head(**h))
        .unwrap();
    let owner = receipt.construction.step().unwrap();
    let binding = owner.binding.unwrap();
    let after = PredicateBinding {
        pointer: results[0].id,
        permission: results[1].id,
    };
    let replay = |s: &ResourceState, budget: &mut LogicBudget| {
        let prepared = interface
            .prepare_call(s, args, budget)
            .map_err(InductiveCheckError::Resource)?;
        prepared.return_unchanged(after, budget)
    };
    let mut budget = LogicBudget::default();
    let restored = replay(input, &mut budget).unwrap();
    assert_eq!(restored.predicates, states[i].predicates);
    assert_eq!(restored.predicates.inductive[&holder], *receipt);
    assert_eq!(
        restored.predicates.sealed_inductive,
        input.predicates.sealed_inductive
    );
    assert_eq!(restored.allocations(), input.allocations());
    assert_eq!(
        restored.value(binding.permission),
        Some(&AbstractValue::Permission(owner.permission))
    );
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(replay(input, &mut short).is_err());
    for mutation in 0..8 {
        let mut bad = input.clone();
        let record = bad.predicates.inductive.get_mut(&holder).unwrap();
        match mutation {
            0 => record.opening.as_mut().unwrap().tail = cleanup::TailReceipt::Pending,
            1 => record.opening.as_mut().unwrap().tail = cleanup::TailReceipt::Finished,
            2 => record.opening.as_mut().unwrap().id.0 += 1,
            3 => record.stale = true,
            4 => record.construction.step_mut().unwrap().binding = None,
            5 => record.construction.step_mut().unwrap().tail = receipt.id,
            6 => bad
                .define_value(
                    VirValueId::new(900),
                    AbstractValue::Permission(owner.permission),
                )
                .unwrap(),
            _ => bad
                .allocation_mut(owner.allocation)
                .unwrap()
                .clear_address_contents(),
        }
        let frozen = bad.clone();
        assert!(replay(&bad, &mut Default::default()).is_err(), "{mutation}");
        assert_eq!(bad, frozen);
    }
    let prepared = || {
        interface
            .prepare_call(input, args, &mut Default::default())
            .unwrap()
    };
    assert!(
        prepared()
            .check_attached_segment(&mut Default::default())
            .is_err()
    );
    assert!(
        prepared()
            .consume_head(
                interface.entry_parameters(args).unwrap(),
                &mut Default::default()
            )
            .is_err()
    );
    // Search only in the test oracle. Authorization comes from replaying
    // the complete path under the *current* root and generation.
    let member = |s: &ResourceState| {
        s.predicates.sealed_inductive.values().find_map(|r| {
            r.construction
                .step()
                .filter(|step| step.allocation == owner.allocation)
                .map(|step| {
                    assert_eq!(step.binding, Some(binding));
                    assert_eq!(step.permission, owner.permission);
                    r.id
                })
        })
    };
    let old = member(original).unwrap();
    let new = member(final_list).unwrap();
    assert_ne!(old, new);
    assert_ne!(old, receipt.id);
    assert_ne!(new, receipt.id);
    assert_eq!(member(input), None);
    let check = |s: &ResourceState, cut| {
        let (&h, root) = s
            .predicates
            .inductive
            .iter()
            .find(|(_, r)| r.folded)
            .unwrap();
        check_decomposition(
            s,
            DecompositionRequest {
                holder: h,
                instance: root.id,
                cut,
                module: root.definition.module,
            },
            &mut Default::default(),
        )
        .map(|proof| proof.prefix_steps())
    };
    assert_eq!(check(original, old).unwrap(), 3);
    for current in [input, &restored, final_list] {
        assert!(check(current, old).is_err());
        assert!(check(current, receipt.id).is_err());
    }
    assert_eq!(check(final_list, new).unwrap(), 5);
    assert_eq!(*input, before);
}

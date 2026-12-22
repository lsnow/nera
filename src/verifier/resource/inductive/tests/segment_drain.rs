use super::*;
use crate::VirInstruction as I;
use crate::verifier::contract::inductive::Interface;

#[test]
fn segment_cut_replays_the_original_attachment_opening_and_death_atomically() {
    let source = include_str!("../../../../../spec/cases/verify/intrusive-destroy.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("destroy.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let [main, leaf] = unit.runtime().functions else {
        panic!()
    };
    let interface = Interface::instantiate(unit.as_unit(), leaf.id)
        .unwrap()
        .unwrap();
    let cfg = report.functions()[&leaf.id].cfg();
    let entry = cfg.function_entry_state();
    let holder = PredicateHolder(interface.metadata().0.holder);
    let (cut, target) = leaf
        .blocks
        .iter()
        .find_map(|b| match &b.terminator.terminator {
            crate::VirTerminator::Jump { target } if target.block == leaf.entry => {
                Some((b, target))
            }
            _ => None,
        })
        .unwrap();
    let block = &cfg.blocks()[&cut.id];
    let before = block.entry_state().unwrap();
    let original = before.clone();
    assert!(before.covers_drain_guard(before));
    let I::PermissionDetach {
        parent,
        pointer,
        result,
    } = cut.instructions[0].instruction
    else {
        panic!()
    };
    let detach =
        |s: &ResourceState, b: &mut LogicBudget| s.detach_permission(parent, pointer, result, b);
    let mut budget = LogicBudget::default();
    let taken = detach(before, &mut budget).unwrap();
    assert_eq!(taken, block.instruction_states().unwrap()[0]);
    assert_eq!(taken.allocations(), before.allocations());
    assert!(
        matches!(taken.value(result.id),Some(AbstractValue::Permission(p)) if p.availability()==PermissionAvailability::Consumed && p.provenance()==AbstractProvenance::Unknown)
    );
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(detach(before, &mut short).is_err());
    assert!(
        taken
            .detach_permission(
                parent,
                pointer,
                VirValue {
                    id: VirValueId::new(600),
                    ..result
                },
                &mut Default::default()
            )
            .is_err()
    );
    assert!(!before.covers_drain_guard(&taken));
    let mut stale = before.clone();
    stale
        .predicates
        .inductive
        .get_mut(&holder)
        .unwrap()
        .opening
        .as_mut()
        .unwrap()
        .id
        .0 += 1;
    assert!(detach(&stale, &mut Default::default()).is_err());
    assert!(!stale.covers_drain_guard(&stale));
    assert_eq!(*before, original);
    let jump = |s: &ResourceState| interface.check_segment_backedge(s, entry, &target.arguments);
    assert!(jump(before).is_err());
    assert!(jump(&taken).is_err());
    let after = block.exit_state().unwrap();
    jump(after).unwrap();
    assert!(
        after
            .finish_segment_iteration(entry, holder, None, &mut Default::default())
            .is_err()
    );
    assert!(detach(after, &mut Default::default()).is_err());
    let mut args = target.arguments.clone();
    args[1] = parent;
    assert!(
        interface
            .check_segment_backedge(after, entry, &args)
            .is_err()
    );
    let mut replacement = after.clone();
    let alias = VirValueId::new(601);
    replacement
        .define_value(alias, *after.value(result.id).unwrap())
        .unwrap();
    args[1] = alias;
    assert!(
        interface
            .check_segment_backedge(&replacement, entry, &args)
            .is_err()
    );
    for mutation in 0..4 {
        let mut changed = after.clone();
        match mutation {
            0 => {
                changed
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .id
                    .0 += 1
            }
            1 => changed.predicates.inductive.retain(|h, _| *h == holder),
            2 => {
                changed
                    .predicates
                    .inductive
                    .iter_mut()
                    .find(|(h, _)| **h != holder)
                    .unwrap()
                    .1
                    .stale = true
            }
            _ => *changed.value_mut(parent).unwrap() = *before.value(parent).unwrap(),
        }
        assert!(jump(&changed).is_err(), "{mutation}");
    }
    let b = &main.blocks[0];
    let (i, args) = b
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| match &op.instruction {
            I::Call { arguments, .. } => Some((i, arguments)),
            _ => None,
        })
        .unwrap();
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let input = &states[i - 1];
    let frozen = input.clone();
    let replay = |s: &ResourceState, b: &mut LogicBudget| {
        let frame = interface
            .prepare_call(s, args, b)
            .map_err(InductiveCheckError::Resource)?;
        frame.consume_segment(b)
    };
    let mut budget = LogicBudget::default();
    let output = replay(input, &mut budget).unwrap();
    assert_eq!(output.allocations(), states[i].allocations());
    assert_eq!(output.predicate_instance_count(), 0);
    assert!(replay(&output, &mut Default::default()).is_err());
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(replay(input, &mut short).is_err());
    let root = input.predicates.inductive.values().next().unwrap();
    let middle = &input.predicates.sealed_inductive[&root.construction.step().unwrap().tail];
    let last = middle.construction.step().unwrap().tail;
    for mutation in 0..5 {
        let mut changed = input.clone();
        let child = changed.predicates.sealed_inductive.get_mut(&last).unwrap();
        match mutation {
            0 => child.construction.step_mut().unwrap().attached_to = Some(root.id),
            1 => child.construction.step_mut().unwrap().attached_to = None,
            2 => child.stale = true,
            3 => child.arguments = middle.arguments.clone(),
            _ => {
                let p = child.construction.step().unwrap().permission;
                changed
                    .define_value(alias, AbstractValue::Permission(p))
                    .unwrap();
            }
        }
        assert!(
            replay(&changed, &mut Default::default()).is_err(),
            "{mutation}"
        );
    }
    assert_eq!(input, &frozen);
}

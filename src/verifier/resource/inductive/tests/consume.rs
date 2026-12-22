use super::*;
use crate::VirInstruction as I;
use crate::verifier::contract::inductive::Interface;

#[test]
fn attachment_survives_loss_of_child_ssa_but_not_loss_of_parent_or_identity() {
    let src = include_str!("../../../../../spec/cases/verify/intrusive-successor.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("attach.nera", src));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    let [main, leaf] = unit.runtime().functions else {
        panic!()
    };
    let interface = Interface::instantiate(unit.as_unit(), leaf.id)
        .unwrap()
        .unwrap();
    let block = &main.blocks[0];
    let (i, args) = block
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| match &op.instruction {
            I::Call { arguments, .. } => Some((i, arguments)),
            _ => None,
        })
        .unwrap();
    let input = &report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap()[i - 1];
    let (&holder, a) = input.predicates.inductive.iter().next().unwrap();
    let root = a.construction.step().unwrap();
    let b = &input.predicates.sealed_inductive[&root.tail];
    let middle = b.construction.step().unwrap();
    let last = input.predicates.sealed_inductive[&middle.tail]
        .construction
        .step()
        .unwrap();
    let parent = args[1];
    let old = middle.binding.unwrap();
    let mut budget = LogicBudget::default();
    let attached = input
        .attach_permission(parent, old.permission, &mut budget)
        .unwrap();
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert_eq!(
        input.attach_permission(parent, old.permission, &mut short),
        Err(PredicateError::Budget)
    );
    assert!(
        input
            .attach_permission(
                parent,
                last.binding.unwrap().permission,
                &mut Default::default()
            )
            .is_err()
    );
    assert!(
        attached
            .attach_permission(parent, old.permission, &mut Default::default())
            .is_err()
    );
    let nested = &attached.predicates.sealed_inductive[&b.id];
    assert_eq!(nested.construction.step().unwrap().attached_to, Some(a.id));
    assert!(nested.construction.step().unwrap().binding.is_none());
    assert!(closed::check(&attached, nested, &mut Default::default()).is_err());
    assert_eq!(
        interface
            .prepare_call(&attached, args, &mut Default::default())
            .unwrap_err(),
        PredicateError::OutstandingCleanup
    );
    let alias = VirValueId::new(700);
    let mut forwarded = attached.clone();
    forwarded
        .define_value(alias, AbstractValue::Pointer(middle.pointer))
        .unwrap();
    let edge = forwarded
        .values()
        .keys()
        .filter(|&&id| id != old.permission && id != old.pointer)
        .map(|&id| (id, id))
        .collect::<Vec<_>>();
    let projected = forwarded.project_cfg_case(&edge).unwrap();
    assert!(projected.value(old.permission).is_none() && projected.value(old.pointer).is_none());
    let result = VirValue {
        id: VirValueId::new(701),
        ty: VirType::Permission,
    };
    let detach = |s: &ResourceState, budget: &mut LogicBudget| {
        s.detach_permission(parent, alias, result, budget)
    };
    let frozen = projected.clone();
    let mut budget = LogicBudget::default();
    let restored = detach(&projected, &mut budget).unwrap();
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert_eq!(detach(&projected, &mut short), Err(PredicateError::Budget));
    assert!(detach(&restored, &mut Default::default()).is_err());
    assert!(
        detach(
            &forwarded
                .project_cfg_case(
                    &edge
                        .into_iter()
                        .filter(|(id, _)| *id != parent)
                        .collect::<Vec<_>>()
                )
                .unwrap(),
            &mut Default::default()
        )
        .is_err()
    );
    let mut wrong = projected.clone();
    wrong
        .predicates
        .sealed_inductive
        .get_mut(&b.id)
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .attached_to = Some(b.id);
    assert!(detach(&wrong, &mut Default::default()).is_err());
    let mut duplicate = projected.clone();
    duplicate
        .define_value(old.permission, AbstractValue::Permission(middle.permission))
        .unwrap();
    assert!(detach(&duplicate, &mut Default::default()).is_err());
    let mut stale = projected.clone();
    stale
        .predicates
        .sealed_inductive
        .get_mut(&b.id)
        .unwrap()
        .stale = true;
    assert!(detach(&stale, &mut Default::default()).is_err());
    assert_eq!(projected, frozen);
    assert_eq!(restored.allocations(), input.allocations());
    assert_eq!(restored.value(result.id), input.value(old.permission));
    let frame = interface
        .prepare_call(&restored, args, &mut Default::default())
        .unwrap();
    let after = frame
        .consume_head(
            interface.entry_parameters(args).unwrap(),
            &mut Default::default(),
        )
        .unwrap();
    let retained = after.inductive_predicate_instance(holder).unwrap();
    assert_eq!(retained.id, b.id);
    assert_eq!(
        retained.construction.step().unwrap().binding,
        Some(PredicateBinding {
            pointer: alias,
            permission: result.id
        })
    );
}

#[test]
fn successor_projection_keeps_the_original_permission_and_only_the_proven_result() {
    let source = include_str!("../../../../../spec/cases/verify/intrusive-successor.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("successor.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let [main, leaf] = unit.runtime().functions else {
        panic!()
    };
    let interface = Interface::instantiate(unit.as_unit(), leaf.id)
        .unwrap()
        .unwrap();
    let block = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut calls =
        block
            .instructions
            .iter()
            .enumerate()
            .filter_map(|(i, op)| match &op.instruction {
                I::Call {
                    arguments, results, ..
                } => Some((i, arguments.clone(), results[0].id)),
                _ => None,
            });
    let (_, _, link) = calls.next().unwrap();
    let (i, mut args, result) = calls.next().unwrap();
    let state = &states[i - 1];
    let (&holder, parent) = state.predicates.inductive.iter().next().unwrap();
    let step = parent.construction.step().unwrap();
    assert_eq!(step.returned_root, Some(link));
    let binding = step.binding.unwrap();
    assert_eq!((binding.pointer, binding.permission), (args[0], args[1]));
    assert_ne!(binding.pointer, link);
    let before = state.clone();
    args[0] = link;
    let run = |s: &ResourceState, args: &[VirValueId], budget: &mut LogicBudget| {
        let frame = interface
            .prepare_call(s, args, budget)
            .map_err(InductiveCheckError::Resource)?;
        frame.consume_returning_successor(interface.entry_parameters(args).unwrap(), result, budget)
    };
    let mut budget = LogicBudget::default();
    let next = run(state, &args, &mut budget).unwrap();
    assert_eq!(next.predicates, states[i].predicates);
    assert_eq!(next.allocations(), states[i].allocations());
    assert_eq!(next.value(result), states[i].value(result));
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(run(state, &args, &mut short).is_err());
    let mut copy = state.clone();
    let duplicate = VirValueId::new(999);
    copy.define_value(duplicate, *state.value(link).unwrap())
        .unwrap();
    let mut wrong = args.clone();
    wrong[0] = duplicate;
    assert!(run(&copy, &wrong, &mut Default::default()).is_err());
    let renamed = VirValueId::new(1000);
    let permission = VirValueId::new(1001);
    let edge: Vec<_> = state
        .values()
        .keys()
        .filter(|&&id| id != binding.pointer)
        .map(|&id| {
            (
                id,
                if id == link {
                    renamed
                } else if id == binding.permission {
                    permission
                } else {
                    id
                },
            )
        })
        .collect();
    let projected = state.project_cfg_case(&edge).unwrap();
    assert!(projected.value(binding.pointer).is_none());
    let projected_head = projected
        .inductive_predicate_instance(holder)
        .unwrap()
        .construction
        .step()
        .unwrap();
    assert_eq!(
        projected_head.binding,
        Some(PredicateBinding {
            pointer: renamed,
            permission
        })
    );
    args[0] = renamed;
    args[1] = permission;
    let after = run(&projected, &args, &mut Default::default()).unwrap();
    assert_eq!(after.predicates, next.predicates);
    assert_eq!(after.allocations(), next.allocations());
    for lost in [link, binding.permission] {
        let mut broken = edge.clone();
        broken.retain(|(from, _)| *from != lost);
        let state = state.project_cfg_case(&broken).unwrap();
        assert!(run(&state, &args, &mut Default::default()).is_err());
        let mut repeated = edge.clone();
        repeated.push((lost, duplicate));
        let state = before.project_cfg_case(&repeated).unwrap();
        assert!(run(&state, &args, &mut Default::default()).is_err());
    }
    assert_eq!(*state, before);
}

#[test]
fn opaque_exit_and_concrete_call_preserve_the_exact_suspended_tail() {
    let source = include_str!("../../../../../spec/cases/verify/intrusive-consume.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("consume.nera", source));
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let [main, leaf] = unit.runtime().functions else {
        panic!()
    };
    let interface = Interface::instantiate(unit.as_unit(), leaf.id)
        .unwrap()
        .unwrap();
    let cfg = report.functions()[&leaf.id].cfg();
    let entry = cfg.function_entry_state();
    let holder = PredicateHolder(interface.metadata().0.holder);
    let mut branches = 0;
    for block in &leaf.blocks {
        let Some(i) = block
            .instructions
            .iter()
            .position(|op| matches!(op.instruction, I::Free { .. }))
        else {
            continue;
        };
        let states = cfg.blocks()[&block.id].instruction_states().unwrap();
        let before = &states[i - 1];
        let after = &states[i];
        assert_eq!(
            before.export_consumed_head(entry, holder),
            Err(PredicateError::OutstandingCleanup)
        );
        assert_eq!(
            after
                .export_consumed_head(entry, holder)
                .unwrap()
                .predicate_instance_count(),
            0
        );
        let mut stale = after.clone();
        let parent = stale.predicates.inductive.get_mut(&holder).unwrap();
        parent.stale = true;
        assert!(stale.export_consumed_head(entry, holder).is_err());
        if after.predicate_instance_count() == 2 {
            let mut missing = after.clone();
            missing.predicates.inductive.retain(|h, _| *h == holder);
            assert!(missing.export_consumed_head(entry, holder).is_err());
            let mut late = after.clone();
            late.predicates
                .inductive
                .get_mut(&holder)
                .unwrap()
                .opening
                .as_mut()
                .unwrap()
                .id
                .0 += 1;
            assert!(late.export_consumed_head(entry, holder).is_err());
        }
        branches += 1;
    }
    assert_eq!(branches, 2);
    let block = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut calls = 0;
    for (i, op) in block.instructions.iter().enumerate() {
        let I::Call { arguments, .. } = &op.instruction else {
            continue;
        };
        let before = &states[i - 1];
        let after = &states[i];
        let (&holder, parent) = before.predicates.inductive.iter().next().unwrap();
        let head = parent.construction.step().unwrap();
        let mut expected = before.predicates.sealed_inductive.clone();
        let mut child = expected.remove(&head.tail).unwrap();
        assert_eq!(after.predicates.sealed_inductive, expected);
        assert_eq!(
            after.allocation(head.allocation).unwrap().liveness(),
            LivenessState::Dead
        );
        for (id, allocation) in before.allocations() {
            if *id != head.allocation {
                assert_eq!(after.allocation(*id), Some(allocation));
            }
        }
        if let Some(next) = child.construction.step_mut() {
            next.retired_predecessor = Some(head.allocation);
            assert_eq!(after.inductive_predicate_instance(holder), Some(&child));
        } else {
            assert_eq!(child.branch(), Some(BranchId::Base));
            assert_eq!(after.predicate_instance_count(), 0);
        }
        let replay = |s: &ResourceState, budget: &mut LogicBudget| {
            let frame = interface
                .prepare_call(s, arguments, budget)
                .map_err(InductiveCheckError::Resource)?;
            frame.consume_head(interface.entry_parameters(arguments).unwrap(), budget)
        };
        let mut budget = LogicBudget::default();
        let copy = before.clone();
        let replayed = replay(before, &mut budget).unwrap();
        assert_eq!(replayed.predicates, after.predicates);
        assert_eq!(replayed.allocations(), after.allocations());
        assert!(replay(&replayed, &mut Default::default()).is_err());
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert!(replay(before, &mut short).is_err());
        let mut stale = before.clone();
        stale
            .predicates
            .sealed_inductive
            .get_mut(&head.tail)
            .unwrap()
            .stale = true;
        assert!(replay(&stale, &mut Default::default()).is_err());
        assert_eq!(*before, copy);
        calls += 1;
    }
    assert_eq!(calls, 3);
}

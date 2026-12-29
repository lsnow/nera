use super::*;
mod transfer;

const SOURCE: &str = include_str!("../../../../../tests/support/intrusive-extract.nera");
const SEGMENT: &str = include_str!("../../../../../spec/cases/verify/intrusive-destroy.nera");
fn definition() -> InductiveDefinition<VirMemoryAccess> {
    let out = crate::analyze(&crate::SourceFile::from_text("shape.nera", SEGMENT));
    let d = &out.vir().unwrap().as_unit().specs.predicates()[0];
    let Some(crate::PredicateBody::Inductive(body)) = &d.representation else {
        panic!()
    };
    body.as_ref().clone()
}

#[test]
fn extraction_replays_actual_input_and_each_constructor_with_one_budget() {
    let def = definition();
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let mut budget = LogicBudget::default();
    let proof = replay_extraction_boundary(&unit, &def, &mut budget).unwrap();
    assert_eq!(proof.input_steps, 5);
    assert_eq!(
        proof.body.descent.function(),
        unit.runtime().functions[1].id
    );
    assert_eq!(proof.call.function(), unit.runtime().entry);
    assert_eq!(proof.miss.removed, None);
    let item = proof.hit.removed.unwrap();
    let VirLocation::Instruction { block, ordinal, .. } = proof.hit.location else {
        panic!()
    };
    let hit = unit.runtime().functions[0]
        .blocks
        .iter()
        .find(|b| b.id == block)
        .unwrap();
    let I::PermissionDetach {
        parent,
        pointer,
        result,
    } = hit.instructions[ordinal as usize].instruction
    else {
        panic!()
    };
    assert_eq!(
        proof.hit.root,
        PredicateBinding {
            pointer,
            permission: result.id
        }
    );
    assert_eq!(item.permission, parent);
    assert_ne!(item.pointer, pointer);
    assert_ne!(item.permission, result.id);
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert_eq!(
        replay_extraction_boundary(&unit, &def, &mut short),
        Err(Error::Budget)
    );
    // Never use a partially replayed discharge, even within the last block.
    for remaining in 0..=4 {
        let mut partial = LogicBudget::default();
        partial.charge(partial.remaining() - remaining).unwrap();
        assert_eq!(
            replay_extraction_boundary(&unit, &def, &mut partial),
            Err(Error::Budget)
        );
    }
}

#[test]
fn explicit_constructor_guidance_is_not_a_required_enumeration_order() {
    use Case::*;
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let def = definition();
    let mut labels = vec![ThereHit, Here, LastChild, ThereMiss, Singleton];
    let run =
        |cases, b: &mut LogicBudget| check_cases(&unit, f.id, &def, cases, b, |_, _, _, _| Ok(()));
    let mut budget = LogicBudget::default();
    let (report, plan) = run(labels.clone(), &mut budget).unwrap();
    assert!(plan.paths().map(|(c, _)| c).eq(labels.iter().copied()));
    assert_eq!(
        plan.select(4, |i| Ok(i == 2), &mut budget).unwrap().case,
        ThereHit
    );
    assert_eq!(
        plan.select(4, |_| Ok(false), &mut budget).unwrap().case,
        ThereMiss
    );
    assert_eq!(
        report,
        replay_segment_extraction(&unit, f.id, &def, &mut LogicBudget::default()).unwrap()
    );
    for i in 0..labels.len() {
        let mut bad = labels.clone();
        bad.remove(i);
        assert!(matches!(
            run(bad, &mut LogicBudget::default()),
            Err(Error::Profile)
        ));
    }
    labels.push(Here);
    assert!(matches!(
        run(labels, &mut LogicBudget::default()),
        Err(Error::Profile)
    ));
}

#[test]
fn frozen_routes_stop_at_the_first_defined_match_and_retain_the_body_budget() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let mut b = LogicBudget::default();
    let (proof, plan) = replay(&unit, f.id, &definition(), &mut b, |_, _, _, _| Ok(())).unwrap();
    let exits = [
        (Case::Singleton, proof.singleton),
        (Case::LastChild, proof.last_child),
        (Case::Here, proof.local_hit),
        (Case::ThereMiss, proof.deeper_miss),
        (Case::ThereHit, proof.deeper_hit),
    ];
    let mut short = LogicBudget::default();
    short.charge(b.remaining() + 1).unwrap();
    assert_eq!(
        plan.bind(f, &exits, &proof.effects, &mut short),
        Err(Error::Budget)
    );
    let mut exact = LogicBudget::default();
    exact.charge(b.remaining()).unwrap();
    plan.bind(f, &exits, &proof.effects, &mut exact).unwrap();
    assert_eq!(exact.remaining(), 0);
    let mut wrong = f.clone();
    let VirLocation::Instruction { block, ordinal, .. } = proof.descent else {
        panic!()
    };
    let bb = wrong.blocks.iter_mut().find(|b| b.id == block).unwrap();
    let I::Call { arguments, .. } = &mut bb.instructions[ordinal as usize].instruction else {
        panic!()
    };
    arguments[0] = bb.parameters[0].id;
    assert!(!plan.matches(&wrong, &exits, &proof.effects));
    assert!(matches!(
        plan.select(0, |_| unreachable!(), &mut b),
        Err(Error::Profile)
    ));
    for n in 1usize..=10 {
        for mask in 0..(1usize << n) {
            let mut b = LogicBudget::default();
            let start = b.remaining();
            let mut tested = Vec::new();
            let hit = (1..n - 1).find(|i| mask & (1 << i) != 0);
            let actual = plan
                .select(
                    n,
                    |i| {
                        tested.push(i);
                        if hit.is_some_and(|x| i > x) {
                            return Err(Error::Profile);
                        }
                        Ok(mask & (1 << i) != 0)
                    },
                    &mut b,
                )
                .unwrap();
            let last = hit.unwrap_or(n.saturating_sub(2));
            assert_eq!(tested, (1..=last).collect::<Vec<_>>());
            assert_eq!(start - b.remaining(), last);
            assert_eq!(actual.selected, hit);
            assert_eq!(actual.stores.len(), if hit.is_some() { 4 } else { 0 });
            let expected = match (n, hit) {
                (1, _) => Case::Singleton,
                (2, _) => Case::LastChild,
                (_, Some(1)) => Case::Here,
                (_, Some(_)) => Case::ThereHit,
                _ => Case::ThereMiss,
            };
            assert_eq!(actual.case, expected);
        }
    }
    assert!(matches!(
        plan.select(
            5,
            |i| if i == 1 {
                Err(Error::Profile)
            } else {
                Ok(true)
            },
            &mut LogicBudget::default()
        ),
        Err(Error::Profile)
    ));
}

#[test]
fn typed_calls_and_forwarded_aliases_are_not_membership_or_slot_evidence() {
    let def = definition();
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let original = out.vir().unwrap();
    let unit = original.resolve().unwrap();
    let proof = replay_extraction_boundary(&unit, &def, &mut Default::default()).unwrap();
    for mutation in 0..4 {
        let mut raw = original.as_unit().clone();
        let [main, take, _] = raw.runtime.functions.as_mut_slice() else {
            panic!()
        };
        let expected = if mutation < 2 {
            let VirLocation::Instruction { block, ordinal, .. } = proof.body.descent else {
                panic!()
            };
            let b = take.blocks.iter_mut().find(|b| b.id == block).unwrap();
            let I::Call { arguments, .. } = &mut b.instructions[ordinal as usize].instruction
            else {
                panic!()
            };
            // Keep the physical signature and direct self call. Supply the
            // framed parent pointer or its token in place of the child.
            arguments[mutation] = b.parameters[mutation].id;
            Error::Instruction(proof.body.descent)
        } else {
            let b = &mut main.blocks[0];
            let T::Branch {
                then_target,
                else_target,
                ..
            } = &mut b.terminator.terminator
            else {
                panic!()
            };
            let branch = if mutation == 2 {
                then_target
            } else {
                else_target
            };
            let VirLocation::Instruction { ordinal, .. } = proof.call else {
                panic!()
            };
            let I::Call {
                arguments, results, ..
            } = &b.instructions[ordinal as usize].instruction
            else {
                panic!()
            };
            // Retain the genuine result permission, substitute only its
            // pointer with the raw selector on either outgoing edge.
            let arg = branch
                .arguments
                .iter_mut()
                .find(|id| **id == results[0].id)
                .unwrap();
            *arg = arguments[2];
            Error::Edge(VirLocation::Terminator {
                function: main.id,
                block: branch.block,
            })
        };
        let bad = raw.into_validated().unwrap();
        assert_eq!(
            replay_extraction_boundary(&bad.resolve().unwrap(), &def, &mut Default::default()),
            Err(expected)
        );
    }
}

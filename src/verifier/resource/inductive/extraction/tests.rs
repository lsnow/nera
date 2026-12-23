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

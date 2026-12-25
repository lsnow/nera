use super::*;
use crate::verifier::inductive::boundary::caller::factory::Factory;
use crate::verifier::summary::{Knowledge, SummaryValue};

const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/intrusive-tree-empty.nera"
));

#[test]
fn importing_a_null_replays_the_frozen_base_and_checks_the_entire_retained_frame() {
    let src = SOURCE.replace(
        "==end) { }",
        "==end) { exists p:ptr<Node>=prior; p==prior; }",
    );
    let v = crate::verification::verify_source(
        &crate::SourceFile::from_text("base.nera", src),
        Default::default(),
    );
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    let unit = v.validated_unit().unwrap();
    let [main, empty, make] = unit.as_unit().runtime.functions.as_slice() else {
        panic!()
    };
    let report = v.verification().unwrap();
    let summary = report.functions()[&empty.id].summary();
    assert!(summary.segment_exit().is_none());
    assert!(summary.tree_exit().is_none());
    let Some(Factory::Empty(base)) = &summary.factory else {
        panic!()
    };
    let b = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let (i, results) = b
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match &op.instruction {
            I::Call { results, .. } => Some((i, results)),
            _ => None,
        })
        .nth(2)
        .unwrap();
    let before = &states[i - 1];
    let after = &states[i];
    let mut mapped = after.clone();
    mapped.predicates = before.predicates.clone();
    mapped.next_predicate_scope = before.next_predicate_scope;
    assert!(factory::preserves_frame(before, &mapped, &[]));
    assert_eq!(base.import(&mapped, &[], results).unwrap(), *after);
    assert!(base.import(after, &[], results).is_err());
    let first = *mapped.predicates.inductive.keys().next().unwrap();
    let (&root, n) = mapped
        .predicates
        .compositions
        .iter()
        .find(|(_, n)| n.parent.is_none())
        .unwrap();
    let address = n.pointer;
    let generation = n.id;
    let extra = [(n.allocation, 1)];
    let mut lost = mapped.clone();
    lost.predicates.inductive.clear();
    factory::check_frame(&lost).unwrap();
    assert!(!factory::preserves_frame(before, &lost, &[]));
    for case in 0..9 {
        let mut state = mapped.clone();
        let mut proof = base.clone();
        let mut targets = results.clone();
        let mut fresh = &[][..];
        match case {
            0 => state.predicates.inductive.get_mut(&first).unwrap().id = generation,
            1 => state
                .predicates
                .inductive
                .get_mut(&first)
                .unwrap()
                .witnesses
                .clear(),
            2 => {
                state
                    .predicates
                    .compositions
                    .get_mut(&root)
                    .unwrap()
                    .children[1]
                    .slot = None
            }
            3 => *state.value_mut(targets[0].id).unwrap() = AbstractValue::Pointer(address),
            4 => targets[0].ty = VirType::Permission,
            5 => fresh = &extra,
            6 => state.next_predicate_scope = u64::MAX,
            7 => proof.arguments.clear(),
            _ => proof.witnesses.clear(),
        }
        let frozen = state.clone();
        assert!(
            state
                .try_replace(|s| proof.import(s, fresh, &targets))
                .is_err(),
            "case {case}"
        );
        assert_eq!(state, frozen);
    }
    // Neither the null DTO on its own, nor a valid proof for another
    // constructor in the very same unit, can be substituted at publication.
    let resolved = unit.resolve().unwrap();
    summary
        .validate_structure(&resolved, empty.id, Default::default())
        .unwrap();
    for case in 0..4 {
        let mut bad = summary.clone();
        let Knowledge::Known(alts) = &mut bad.normal_returns else {
            panic!()
        };
        match case {
            0 => bad.factory = None,
            1 => bad.factory = report.functions()[&make.id].summary().factory.clone(),
            2 => {
                alts[0].worlds[0].values[0].value =
                    SummaryValue::Bool(crate::verifier::AbstractBool::Unknown)
            }
            _ => bad.effects.may_write = Knowledge::Unknown,
        }
        assert!(
            bad.validate_structure(&resolved, empty.id, Default::default())
                .is_err()
        );
    }
}

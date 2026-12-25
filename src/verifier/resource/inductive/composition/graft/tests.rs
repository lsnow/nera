use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verifier::summary::{Knowledge, TreeExit},
};

#[test]
fn graft_rebinds_only_the_changed_frontier_and_never_publishes_a_partial_transition() {
    let provider = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/modules/intrusive/nursery.nera"
    ));
    let client = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/modules/intrusive/garden.nera"
    ))
    .replace("let a=create();", "let retained=create();let a=create();")
    .replace(
        "return value;",
        "let other=destroy(retained); return value;",
    );
    let db = SourceDatabase::new(
        [("nursery", provider), ("garden", client.as_str())]
            .into_iter()
            .map(|(name, s)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), s))
            })
            .collect(),
    )
    .unwrap();
    let session = CompilerSession::modules(db, Default::default(), "garden::main").unwrap();
    let preview = session.verify("garden").unwrap();
    assert!(preview.is_checked());
    let unit = preview.validated_unit().unwrap().resolve().unwrap();
    let report = preview.verification().unwrap();
    let (function, graft) = report
        .functions()
        .iter()
        .find(|(_, f)| f.summary().graft.is_some())
        .unwrap();
    let s = graft.summary();
    let proof = s.graft.as_ref().unwrap();
    assert_eq!(s.tree_exit(), Some(TreeExit::Transferred));
    assert!(s.segment_exit().is_none());
    assert_eq!(proof.exits.len(), 4);
    assert_eq!(graft.cfg().returns().len(), 4);
    for case in 0..11 {
        let mut bad = s.clone();
        let Knowledge::Known(alts) = &mut bad.normal_returns else {
            panic!()
        };
        let worlds = &mut alts[0].worlds;
        let g = bad.graft.as_mut().unwrap();
        match case {
            0 => g.positions.swap(0, 1),
            1 => g.cells.swap(1, 2),
            2 => g.keys.swap(0, 1),
            3 => {
                g.exits.pop();
            }
            4 => {
                worlds.pop();
            }
            5 => worlds[3].resources[2].payloads.swap(0, 1),
            6 => worlds[0].return_evidence = 1,
            7 => bad.effects.may_write = Knowledge::Unknown,
            8 => {
                bad.inputs.swap(1, 3);
            }
            9 => {
                bad.input_resources[1].ownership = OwnershipState::Unowned;
            }
            _ => bad.graft = None,
        }
        assert!(bad.tree_exit().is_none(), "summary {case}");
        assert!(
            bad.validate_structure(&unit, *function, Default::default())
                .is_err(),
            "summary {case}"
        );
    }
    let runtime = unit.runtime();
    let main = runtime
        .functions
        .iter()
        .find(|f| f.id == runtime.entry)
        .unwrap();
    let b = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let (index, args, results) = b
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| match &op.instruction {
            I::Call {
                arguments, results, ..
            } if arguments.len() == 6 => Some((i, arguments, results)),
            _ => None,
        })
        .unwrap();
    let before = &states[index - 1];
    let after = &states[index];
    let nodes = &before.predicates.compositions;
    let changed = &after.predicates.compositions;
    let [a, b] = [0, 2].map(|i| PredicateHolder(args[i].get()));
    let child = |h| nodes[&h].children.iter().find_map(|e| e.target).unwrap().0;
    let c = child(a);
    let leaf = child(c);
    let sibling = child(b);
    let mut cost = LogicBudget::default();
    let (accepted, split) = apply(before, args, results, proof, &mut cost).unwrap();
    assert_eq!(split, 3);
    assert_eq!(accepted.evidence, 1);
    assert_eq!(&accepted.state, after);
    assert_eq!(nodes.len(), 9);
    assert_eq!(changed.len(), 9);
    for (&h, old) in nodes {
        let new = &changed[&h];
        assert_eq!(new.allocation, old.allocation);
        assert_eq!(new.permission, old.permission);
        if [a, b, c].contains(&h) {
            assert!(new.id > old.id);
        } else {
            assert_eq!(
                after.allocation(old.allocation),
                before.allocation(old.allocation)
            );
            let mut expected = old.clone();
            if h == leaf || h == sibling {
                expected.parent.as_mut().unwrap().0 = changed[&if h == leaf { c } else { b }].id;
            }
            assert_eq!(new, &expected);
        }
    }
    assert_eq!(
        changed[&c].parent,
        Some((changed[&b].id, proof.positions[1]))
    );
    assert!(
        changed[&a]
            .children
            .iter()
            .all(|e| e.target.is_none() && e.slot.is_none())
    );
    assert_eq!(changed[&b].children[1].target, Some((c, changed[&c].id)));
    for case in 0..12 {
        let mut state = before.clone();
        let mut inputs = args.clone();
        let mut budget = LogicBudget::default();
        let alter = |s: &mut ResourceState, h| {
            s.predicates.compositions.get_mut(&h).unwrap().children[0].slot = None
        };
        match case {
            0 => inputs[3] = inputs[1],
            1 => inputs[2] = inputs[0],
            2 => inputs[5] = inputs[1],
            3 => alter(&mut state, a),
            4 => state.predicates.compositions.get_mut(&c).unwrap().children[1].slot = None,
            5 => state
                .predicates
                .compositions
                .get_mut(&b)
                .unwrap()
                .children
                .swap(0, 1),
            6 => state.predicates.compositions.get_mut(&leaf).unwrap().id = nodes[&c].id,
            7 => {
                let retained = nodes
                    .iter()
                    .find(|(h, n)| n.parent.is_none() && **h != a && **h != b)
                    .unwrap()
                    .0;
                alter(&mut state, *retained);
            }
            8 => {
                state
                    .predicates
                    .compositions
                    .get_mut(&c)
                    .unwrap()
                    .frozen
                    .as_mut()
                    .unwrap()[2] = nodes[&b].pointer
            }
            9 | 10 => {
                let active = &nodes[&if case == 9 { leaf } else { sibling }];
                state
                    .define_loan(
                        crate::VirLoanId::new(0),
                        crate::verifier::AbstractLoan::new(
                            active.pointer.provenance(),
                            ByteRange::new(
                                0,
                                state.allocation(active.allocation).unwrap().size_bytes(),
                            )
                            .unwrap(),
                            crate::VirLoanKind::Shared,
                            crate::VirBorrowRegionId::new(0),
                            None,
                            LoanActivity::Active,
                        ),
                    )
                    .unwrap();
            }
            _ => budget.charge(cost.remaining() + 1).unwrap(),
        }
        let original = state.clone();
        let failure = apply(&state, &inputs, results, proof, &mut budget);
        assert!(failure.is_err(), "transition {case}");
        assert_eq!(state, original);
        if case == 11 {
            assert!(matches!(
                failure,
                Err(extraction::ExtractionFailure::Budget)
            ));
        }
    }
}

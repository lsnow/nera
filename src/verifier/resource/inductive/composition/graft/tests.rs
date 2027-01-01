use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verifier::summary::{Knowledge, TreeExit},
};

fn session() -> CompilerSession {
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
    CompilerSession::modules(db, Default::default(), "garden::main").unwrap()
}

#[test]
fn explicit_position_premises_cover_the_product_without_encoding_a_move() {
    let preview = session().verify("garden").unwrap();
    let unit = preview.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap();
    let entry = preview.verification().unwrap().functions()[&f.id]
        .cfg()
        .function_entry_state();
    let run = |rows: &[[bool; 2]], limit| check_cases(&unit, f, entry, limit, rows);
    let mut rows = [[true, true], [false, true], [true, false], [false, false]];
    assert!(run(&rows, 3).is_none());
    for _ in 0..4 {
        let (proof, paths) = run(&rows, 4).unwrap();
        assert_eq!(paths.len(), 4);
        for (i, occupied) in rows.iter().enumerate() {
            assert_eq!(proof.exits[i].0, *occupied);
            assert_eq!(
                proof.frontiers[i].relocation().is_some(),
                *occupied == [true, false]
            );
        }
        assert!(run(&rows[1..], 4).is_none());
        let mut duplicate = rows;
        duplicate[0] = rows[1];
        assert!(run(&duplicate, 4).is_none());
        rows.rotate_left(1);
    }
}

#[test]
fn declared_backlink_and_endpoint_follow_the_child_substitution() {
    use crate::predicate_logic::delivery::slots::Branch;
    use InductiveTerm::Parameter;
    let preview = session().verify("garden").unwrap();
    let unit = preview.validated_unit().unwrap().as_unit();
    let Some(crate::PredicateBody::Inductive(body)) = &unit.specs.predicates()[0].representation
    else {
        panic!()
    };
    let compile = |d: &InductiveDefinition<VirMemoryAccess>| {
        Branch::compile(
            d,
            &crate::vir::inductive_schema::Schema(&unit.memory),
            &mut Default::default(),
        )
    };
    let initial = compile(body).unwrap();
    assert_eq!(initial.application(4, 8, 9), [4, 8, 9]);
    let mut d = body.as_ref().clone();
    d.parameters.swap(1, 2);
    d.guard.right = Parameter(2);
    d.step.relations[0].right = Parameter(1);
    for child in &mut d.step.children {
        child[1] = Parameter(0);
        child[2] = Parameter(2);
    }
    let changed = compile(&d).unwrap();
    assert_eq!(initial.backlink, changed.backlink);
    assert_eq!(changed.application(4, 8, 9), [4, 9, 8]);
    for i in 0..d.step.children.len() {
        for j in 1..=2 {
            let mut bad = d.clone();
            bad.step.children[i][j] = Parameter(1);
            assert!(compile(&bad).is_none());
        }
    }
}

#[test]
fn block_coordinates_check_live_tree_arguments_before_projection_can_erase_them() {
    let preview = session().verify("garden").unwrap();
    let runtime = preview.validated_unit().unwrap().runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap();
    let cfg = preview.verification().unwrap().functions()[&f.id].cfg();
    let entry = f.blocks.iter().find(|b| b.id == f.entry).unwrap();
    let T::Branch {
        then_target,
        else_target,
        ..
    } = &entry.terminator.terminator
    else {
        panic!()
    };
    let cases = cfg.block(f.entry).unwrap().exit_conditional_state().cases();
    assert_eq!(cases.len(), 4);
    for target in [then_target, else_target] {
        let block = f.blocks.iter().find(|b| b.id == target.block).unwrap();
        let pairs: Vec<_> = target
            .arguments
            .iter()
            .zip(&block.parameters)
            .map(|(&a, b)| (a, b.id))
            .collect();
        for state in cases {
            let valid = state.project_linear_edge(target, block).unwrap();
            assert_eq!(valid, state.project_cfg_case(&pairs).unwrap());
            let mut extra = state.clone();
            let token = target
                .arguments
                .iter()
                .find_map(|&a| match state.value(a)? {
                    AbstractValue::Permission(p)
                        if p.availability() == PermissionAvailability::Available =>
                    {
                        Some(*p)
                    }
                    _ => None,
                })
                .unwrap();
            let alias = VirValueId::new(90000);
            extra
                .define_value(alias, AbstractValue::Permission(token))
                .unwrap();
            assert_eq!(extra.project_cfg_case(&pairs).unwrap(), valid);
            assert!(extra.project_linear_edge(target, block).is_none());
            *extra.value_mut(alias).unwrap() = AbstractValue::Permission(
                token.with_availability(PermissionAvailability::Consumed),
            );
            assert_eq!(extra.project_linear_edge(target, block).unwrap(), valid);
        }
    }
}

#[test]
fn frozen_frontier_rejects_reassigning_the_same_fresh_stamps_to_other_originals() {
    let preview = session().verify("garden").unwrap();
    let runtime = preview.validated_unit().unwrap().runtime();
    let states = preview.verification().unwrap().functions()[&runtime.entry]
        .cfg()
        .blocks()
        .values()
        .next()
        .unwrap()
        .instruction_states()
        .unwrap();
    let [before, after] = states
        .windows(2)
        .find(|w| {
            w[0].predicates.compositions.len() == 9
                && w[1]
                    .next_predicate_scope
                    .checked_sub(w[0].next_predicate_scope)
                    == Some(3)
        })
        .unwrap()
    else {
        panic!()
    };
    let mut attempts = 0;
    let mut packed = 0;
    let nodes = &after.predicates.compositions;
    let prior = &before.predicates.compositions;
    for (&moved, n) in nodes {
        if n.id == prior[&moved].id {
            continue;
        }
        for (&held, u) in nodes {
            if u.id != prior[&held].id {
                continue;
            }
            // Retain a changed node, give its fresh stamp to an untouched
            // original. Repair all references, including physical slots.
            let rename = |id| {
                if id == n.id {
                    prior[&moved].id
                } else if id == u.id {
                    n.id
                } else {
                    id
                }
            };
            let mut bad = after.clone();
            for row in bad.predicates.compositions.values_mut() {
                row.id = rename(row.id);
                if let Some((p, _)) = &mut row.parent {
                    *p = rename(*p);
                }
                for edge in &mut row.children {
                    if let Some((_, c)) = &mut edge.target {
                        *c = rename(*c);
                    }
                    if let Some(slot) = &mut edge.slot {
                        slot.parent = rename(slot.parent);
                        slot.child = rename(slot.child);
                    }
                }
            }
            // Some replacements also break the strict child-before-parent
            // order. Distinguish those from valid but wrongly renewed trees.
            let ordered = bad.predicates.compositions.values().all(|parent| {
                parent
                    .children
                    .iter()
                    .filter_map(|e| e.target)
                    .all(|(_, child)| child < parent.id)
            });
            let audit = factory::check_packed(&bad, &mut LogicBudget::default());
            if ordered {
                audit.unwrap();
                packed += 1;
            } else {
                assert_eq!(audit, Err(E::InvalidBinding));
            }
            assert_eq!(bad.next_predicate_scope, after.next_predicate_scope);
            assert!(before.check_rebinding(&bad).is_err());
            attempts += 1;
        }
    }
    assert_eq!(attempts, 18);
    assert!(packed > 0 && packed < attempts);
}

#[test]
fn graft_rebinds_only_the_changed_frontier_and_never_publishes_a_partial_transition() {
    let preview = session().verify("garden").unwrap();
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
    for (frontier, (occupied, _)) in proof.frontiers.iter().zip(&proof.exits) {
        assert_eq!(frontier.relocation().is_some(), *occupied == [true, false]);
    }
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
    let accepted = apply(before, &unit, *function, args, results, s, &mut cost).unwrap();
    for h in [a, b] {
        let group = before
            .delivery_originals(nodes[&h].binding.unwrap())
            .unwrap();
        assert_eq!(group.len(), 3);
        assert_eq!(group[0], (nodes[&h].pointer, nodes[&h].permission));
    }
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
            // Ordinary Write invalidates both the possible range and the
            // definite initialized range. The child's back-link is written twice.
            let revision = |s: &ResourceState| {
                s.allocation(old.allocation)
                    .unwrap()
                    .initialization_revision
                    .unwrap()
            };
            assert_eq!(
                revision(after) - revision(before),
                if h == c { 4 } else { 2 }
            );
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
    let frame = |post: &ResourceState| before.closed_frame(post, &mut LogicBudget::default());
    frame(after).unwrap();
    let accepted_world = |post: &ResourceState| {
        crate::verifier::summary::transition::substitute(
            s,
            before,
            post,
            args,
            results,
            accepted.evidence,
        )
        .is_some()
    };
    assert!(accepted_world(after));
    for node in changed.values() {
        for availability in [
            PermissionAvailability::Available,
            PermissionAvailability::MaybeConsumed,
        ] {
            let mut bad = after.clone();
            bad.define_value(
                VirValueId::new(90000),
                AbstractValue::Permission(node.permission.with_availability(availability)),
            )
            .unwrap();
            assert!(!accepted_world(&bad));
        }
    }
    for case in 0..11 {
        let mut bad = after.clone();
        match case {
            0 => {
                bad.predicates.compositions.remove(&leaf);
            }
            1 => bad.predicates.compositions.get_mut(&leaf).unwrap().children[0].field += 1,
            2 => bad.predicates.compositions.get_mut(&c).unwrap().id = nodes[&a].id,
            3 => bad
                .allocation_mut(nodes[&leaf].allocation)
                .unwrap()
                .clear_address_contents(),
            4 => bad.predicates.compositions.get_mut(&b).unwrap().children[1].slot = None,
            5 => {
                bad.predicates.compositions.get_mut(&a).unwrap().children[0].slot =
                    nodes[&a].children[0].slot
            }
            6 => bad.next_predicate_scope += 1,
            7 => {
                bad.predicates
                    .compositions
                    .get_mut(&c)
                    .unwrap()
                    .frozen
                    .as_mut()
                    .unwrap()[2] = nodes[&a].pointer
            }
            8 => bad.predicates.compositions.get_mut(&a).unwrap().storage = changed[&b].storage,
            9 => bad
                .allocation_mut(nodes[&b].allocation)
                .unwrap()
                .clear_address_contents(),
            _ => bad.predicates.compositions.get_mut(&b).unwrap().children[1].target = None,
        }
        if case < 7 {
            assert!(frame(&bad).is_err(), "frame {case}");
        }
        assert!(!accepted_world(&bad), "hidden forest {case}");
    }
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
        let failure = apply(&state, &unit, *function, &inputs, results, s, &mut budget);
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

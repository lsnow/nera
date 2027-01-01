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
fn demanded_inputs_consume_only_the_supplied_answers_and_check_every_sibling() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let def = definition();
    let mut budget = LogicBudget::default();
    let (_, plan) = replay(&unit, f.id, &def, &mut budget, |_, _, _, _| Ok(())).unwrap();
    let rows: Vec<_> = plan.answers().rev().collect();
    let check = |rows: Vec<Vec<bool>>, b: &mut LogicBudget| {
        check_cases(&unit, f.id, &def, walk::supplied(rows), b, |_, _, _, _| {
            Ok(())
        })
    };
    let mut exact = LogicBudget::default();
    exact.charge(budget.remaining()).unwrap();
    let (_, reversed) = check(rows.clone(), &mut exact).unwrap();
    assert_eq!(exact.remaining(), 0);
    assert!(reversed.answers().eq(rows.iter().cloned()));
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(matches!(
        check(rows.clone(), &mut short),
        Err(Error::Budget)
    ));
    // Include all short and overlong continuations, not only wrong
    // labels. Even a correct prefix with one unused bit must be rejected.
    for i in 0..rows.len() {
        for bits in 1u32..64 {
            let mut candidate = rows.clone();
            candidate[i] = (0..bits.ilog2()).map(|n| bits & (1 << n) != 0).collect();
            assert_eq!(
                check(candidate.clone(), &mut LogicBudget::default()).is_ok(),
                candidate == rows
            );
        }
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
    let run = |labels: Vec<Case>, b: &mut LogicBudget| {
        let rows = labels.into_iter().map(|label| match label {
            Singleton => vec![false],
            LastChild => vec![true, false],
            Here => vec![true, true, true],
            ThereMiss => vec![true, true, false, false],
            ThereHit => vec![true, true, false, true],
        });
        check_cases(&unit, f.id, &def, walk::supplied(rows), b, |_, _, _, _| {
            Ok(())
        })
    };
    let mut budget = LogicBudget::default();
    let (descent, plan) = run(labels.clone(), &mut budget).unwrap();
    let report = plan.report(descent).unwrap();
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
fn bound_rows_follow_the_submitted_leaf_and_rebuild_every_strict_continuation() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let def = definition();
    let (_, plan) = replay(
        &unit,
        f.id,
        &def,
        &mut LogicBudget::default(),
        |_, _, _, _| Ok(()),
    )
    .unwrap();
    let rows: Vec<_> = plan.answers().collect();
    let labels: Vec<_> = plan.paths().map(|(c, _)| c).collect();
    let mut seen = BTreeSet::new();
    for mut rank in 0..120 {
        let mut order = [0, 1, 2, 3, 4];
        for i in (1..order.len()).rev() {
            order.swap(i, rank % (i + 1));
            rank /= i + 1;
        }
        assert!(seen.insert(order));
        let (_, proof) = check_cases(
            &unit,
            f.id,
            &def,
            walk::supplied(order.map(|i| rows[i].clone())),
            &mut LogicBudget::default(),
            |_, _, _, _| Ok(()),
        )
        .unwrap();
        // The parent world is not the call block's case ordinal. Check the
        // actual evidence even when the recursive hit is the first row.
        let exits = order.map(|i| labels[i]);
        if exits
            == [
                Case::ThereHit,
                Case::Singleton,
                Case::LastChild,
                Case::Here,
                Case::ThereMiss,
            ]
        {
            assert_eq!(proof.child_evidence(0, true), Some(vec![0, 3]));
            assert_eq!(proof.child_evidence(4, false), Some(vec![2, 4]));
            assert_eq!(proof.child_evidence(3, true), None);
        }
        for (parent, &label) in exits.iter().enumerate() {
            for detached in [false, true] {
                let expected = (label
                    == if detached {
                        Case::ThereHit
                    } else {
                        Case::ThereMiss
                    })
                .then(|| {
                    exits
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &child)| {
                            (child != Case::Singleton
                                && matches!(child, Case::Here | Case::ThereHit) == detached)
                                .then_some(i)
                        })
                        .collect::<Vec<_>>()
                });
                assert_eq!(proof.child_evidence(parent, detached), expected);
            }
        }
        assert!(proof.child_evidence(usize::MAX, false).is_none());
        for n in [1usize, 2, 3, 4, 7] {
            for hit in std::iter::once(None).chain((1..n - 1).map(Some)) {
                let mut skipped = 0;
                let result = proof
                    .select(
                        n,
                        |i| {
                            if Some(i) == hit {
                                Ok(true)
                            } else {
                                skipped += 1;
                                Ok(false)
                            }
                        },
                        &mut LogicBudget::default(),
                    )
                    .unwrap();
                let expected = Case::at(n, hit).unwrap(); // old, test-only diagnostic oracle
                let index = order.iter().position(|&i| labels[i] == expected).unwrap();
                assert_eq!(result.evidence, index);
                assert_eq!(result.start, skipped);
                assert_eq!(proof.result_row(n, hit, skipped), Some(index));
                assert_eq!(proof.result_row(n, hit, skipped + 1), None);
                if skipped > 0 {
                    assert_eq!(proof.result_row(n, hit, skipped - 1), None);
                }
                let originals = result.local.operands(result.start..n, None).unwrap();
                assert!(
                    result
                        .stores
                        .iter()
                        .all(|s| originals.contains_key(&s.owner)
                            && s.address.is_none_or(|a| originals.contains_key(&a)))
                );
                if let Some(i) = hit {
                    assert_eq!(originals[&step::ITEM], i);
                }
            }
        }
    }
    assert_eq!(seen.len(), 120);
}

#[test]
fn constructor_domain_rejects_a_partial_or_relabelled_plan_before_supplying_child_evidence() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let (_, plan) = replay(
        &unit,
        f.id,
        &definition(),
        &mut LogicBudget::default(),
        |_, _, _, _| Ok(()),
    )
    .unwrap();
    plan.check_child_partition();
}

#[test]
fn consumed_comparison_is_absent_at_both_endpoints_and_required_on_every_interior_route() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let (_, plan) = replay(
        &unit,
        f.id,
        &definition(),
        &mut LogicBudget::default(),
        |_, _, _, _| Ok(()),
    )
    .unwrap();
    plan.check_inactive_comparisons();
}

#[test]
fn frozen_routes_stop_at_the_first_defined_match_and_retain_the_body_budget() {
    let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", SOURCE));
    let unit = out.vir().unwrap().resolve().unwrap();
    let f = &unit.runtime().functions[1];
    let mut b = LogicBudget::default();
    let (descent, plan) = replay(&unit, f.id, &definition(), &mut b, |_, _, _, _| Ok(())).unwrap();
    let proof = plan.report(descent).unwrap();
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
            assert_eq!(actual.delivery.envelope(n), Some(hit));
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

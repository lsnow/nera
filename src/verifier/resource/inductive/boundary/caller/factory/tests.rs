use super::*;
mod relocate;
mod search;
use crate::verifier::summary::{Knowledge, ResourceName, SegmentExit};
use crate::{
    SourceFile, VirInstruction,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

fn program() -> crate::ValidatedVirUnit {
    let files = [
        (
            "stream",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/spec/cases/modules/intrusive/stream.nera"
            )),
        ),
        (
            "keep",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/spec/cases/modules/intrusive/keep.nera"
            )),
        ),
    ];
    modules(files, "keep")
}
fn double() -> crate::ValidatedVirUnit {
    modules(
        [
            (
                "double",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/double.nera"
                )),
            ),
            (
                "held",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/held.nera"
                )),
            ),
        ],
        "held",
    )
}
fn modules(files: [(&str, &str); 2], entry: &str) -> crate::ValidatedVirUnit {
    let db = SourceDatabase::new(
        files
            .into_iter()
            .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)))
            .collect(),
    )
    .unwrap();
    CompilerSession::modules(db, Default::default(), format!("{entry}::main"))
        .unwrap()
        .analyze(entry)
        .unwrap()
        .frontend()
        .vir()
        .unwrap()
        .clone()
}

#[test]
fn segment_factory_replays_the_real_substitution_and_checks_the_entire_frame_atomically() {
    let unit = program();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let entry = unit.as_unit().runtime.entry;
    let block = &resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == entry)
        .unwrap()
        .blocks[0];
    let (index, results) = block
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match &op.instruction {
            VirInstruction::Call { results, .. } => Some((i, results)),
            _ => None,
        })
        .nth(1)
        .unwrap();
    let cfg = report.functions()[&entry].cfg();
    let after = &cfg.blocks()[&block.id].instruction_states().unwrap()[index];
    let proof = report
        .functions()
        .values()
        .find_map(|v| v.summary().factory.as_ref())
        .unwrap();
    let holder = PredicateHolder(results[1].id.get());
    let selected = checked(after, holder, &mut LogicBudget::default()).unwrap();
    let Id::SummaryInstance { call_site, .. } = selected.head.allocation else {
        panic!()
    };
    let mapped = std::iter::once(selected.head.allocation)
        .chain(selected.attached_descendants())
        .map(|id| (id, after.allocation(id).unwrap().size_bytes()))
        .collect::<Vec<_>>();
    let before = selected.abi_view();
    let original = before.clone();
    let accepted = proof.import(&before, &mapped, results, call_site).unwrap();
    assert!(
        proof
            .import(&accepted, &mapped, results, call_site)
            .is_err()
    );
    let prepared = checked(&accepted, holder, &mut LogicBudget::default()).unwrap();
    assert_eq!(
        prepared.attached_descendants(),
        selected.attached_descendants()
    );
    let other = *before.predicates.inductive.keys().next().unwrap();
    let preserved = checked(&before, other, &mut LogicBudget::default()).unwrap();
    assert_eq!(
        accepted.predicates.inductive[&other],
        before.predicates.inductive[&other]
    );
    for id in &preserved.hidden {
        assert_eq!(
            accepted.predicates.sealed_inductive[id],
            before.predicates.sealed_inductive[id]
        );
    }
    for case in 0..10 {
        let Factory::Chain(mut damaged) = proof.clone() else {
            panic!()
        };
        let mut map = mapped.clone();
        let mut input = before.clone();
        match case {
            0 => map.swap(1, 2),
            1 => map[1] = map[2],
            2 => map[2].1 -= 1,
            3 => {
                damaged.records[2]
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = None
            }
            4 => damaged.records[1]
                .construction
                .step_mut()
                .unwrap()
                .permission
                .mark_consumed(),
            5 => {
                damaged.records[1]
                    .construction
                    .step_mut()
                    .unwrap()
                    .permission
                    .provenance = AbstractProvenance::Null
            }
            6 => {
                damaged.records.pop();
            }
            7 => {
                input
                    .predicates
                    .sealed_inductive
                    .get_mut(&preserved.hidden[0])
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = None
            }
            8 => {
                input
                    .predicates
                    .sealed_inductive
                    .get_mut(preserved.hidden.last().unwrap())
                    .unwrap()
                    .stale = true
            }
            _ => input.allocation_mut(map[2].0).unwrap().mark_dead(),
        }
        let snapshot = input.clone();
        assert!(
            damaged.import(&input, &map, results, call_site).is_err(),
            "{case}"
        );
        assert_eq!(input, snapshot);
    }
    assert_eq!(before, original);
}

#[test]
fn double_before_and_after_walk_keep_the_exact_hidden_spines_and_base() {
    let unit = double();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let entry = unit.as_unit().runtime.entry;
    let block = &resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == entry)
        .unwrap()
        .blocks[0];
    let (index, arguments, results) = block
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match &op.instruction {
            VirInstruction::Call {
                arguments, results, ..
            } => Some((i, arguments, results)),
            _ => None,
        })
        .nth(2)
        .unwrap();
    let states = report.functions()[&entry].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let (before, after) = (&states[index - 1], &states[index]);
    let holder = *before
        .predicates
        .inductive
        .iter()
        .find(|(_, r)| r.construction.step().unwrap().binding.unwrap().permission == arguments[1])
        .unwrap()
        .0;
    let other = *before
        .predicates
        .inductive
        .keys()
        .find(|h| **h != holder)
        .unwrap();
    let original = before.clone();
    let result = PredicateBinding {
        pointer: results[0].id,
        permission: results[1].id,
    };
    let prepare = || checked(before, holder, &mut LogicBudget::default()).unwrap();
    let frame = checked(before, other, &mut LogicBudget::default()).unwrap();
    let restored = prepare()
        .return_unchanged(result, &mut LogicBudget::default())
        .unwrap();
    for actual in [&restored, after] {
        assert_eq!(
            actual.predicates.sealed_inductive,
            before.predicates.sealed_inductive
        );
        assert_eq!(
            actual.predicates.inductive[&other],
            before.predicates.inductive[&other]
        );
        assert_eq!(
            actual.predicates.inductive[&holder].id,
            before.predicates.inductive[&holder].id
        );
        assert_eq!(
            actual.predicates.inductive[&holder]
                .construction
                .step()
                .unwrap()
                .binding,
            Some(result)
        );
    }
    for case in 0..7 {
        let mut call = prepare();
        let records = &mut call.caller.predicates.sealed_inductive;
        match case {
            0 => {
                call.hidden.pop();
            }
            1 => call.hidden[1] = frame.hidden[1],
            2 => {
                records
                    .get_mut(&frame.hidden[1])
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .attached_to = None
            }
            3 => records.get_mut(frame.hidden.last().unwrap()).unwrap().stale = true,
            4 => {
                records.get_mut(&call.hidden[0]).unwrap().arguments[2] =
                    records[&frame.hidden[0]].arguments[2].clone()
            }
            5 => {
                records
                    .get_mut(call.hidden.last().unwrap())
                    .unwrap()
                    .arguments[2] = records[frame.hidden.last().unwrap()].arguments[2].clone()
            }
            _ => call.head = frame.head.clone(),
        }
        assert!(
            call.return_unchanged(result, &mut LogicBudget::default())
                .is_err(),
            "{case}"
        );
        assert_eq!(*before, original);
    }
}

#[test]
fn double_all_backlinks_and_both_exit_worlds_are_mandatory() {
    use crate::verifier::summary::{LinkTarget, SummaryValue};
    let unit = double();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let find = |exit| {
        report
            .functions()
            .values()
            .map(|v| v.summary())
            .find(|s| s.segment_exit() == Some(exit))
            .unwrap()
    };
    let create = find(SegmentExit::Created);
    let walk = find(SegmentExit::Returned);
    let Factory::Chain(spine) = create.factory.as_ref().unwrap() else {
        panic!()
    };
    let (back, _) = spine.back_link().unwrap();
    for case in 0..10 {
        let mut bad = if case < 4 { create } else { walk }.clone();
        let Knowledge::Known(returns) = &mut bad.normal_returns else {
            panic!()
        };
        let mut worlds = returns.iter_mut().flat_map(|r| &mut r.worlds);
        let first = worlds.next().unwrap();
        if case < 4 {
            let index = case % 3;
            let link = first
                .links
                .iter_mut()
                .find(|l| l.source == ResourceName::Fresh(index) && l.range == back)
                .unwrap();
            if case == 3 {
                let duplicate = link.clone();
                first.links.push(duplicate);
            } else {
                link.target = LinkTarget::Base(ResourceName::Fresh(index));
            }
            assert!(!crate::verifier::summary::inductive::covers_factory(
                create.factory.as_ref().unwrap(),
                &first.links
            ));
        } else {
            let second = worlds.next().unwrap();
            match case {
                4 => second.resources[0].ownership = OwnershipState::Unowned,
                5 => second.return_evidence = first.return_evidence,
                6 => second.effects.may_read = Knowledge::Unknown,
                7 => second.effects.may_free = Knowledge::Unknown,
                8 => {
                    let SummaryValue::Permission(p) = &mut second.values[1].value else {
                        panic!()
                    };
                    p.availability = PermissionAvailability::Consumed;
                }
                _ => bad.inductive.as_mut().unwrap().returns[1]
                    .arguments
                    .swap(1, 2),
            }
        }
        assert_eq!(bad.segment_exit(), None, "{case}");
    }
}

#[test]
fn segment_exit_cannot_hide_a_bad_descendant_or_a_second_bad_return() {
    let unit = program();
    let resolved = unit.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let find = |exit| {
        report
            .functions()
            .values()
            .map(|f| f.summary())
            .find(|s| s.segment_exit() == Some(exit))
            .unwrap()
    };
    let factory = find(SegmentExit::Created);
    let drain = find(SegmentExit::Released);
    for case in 0..7 {
        let mut bad = if case < 4 { factory } else { drain }.clone();
        let Knowledge::Known(returns) = &mut bad.normal_returns else {
            panic!()
        };
        let mut worlds = returns.iter_mut().flat_map(|r| &mut r.worlds);
        let first = worlds.next().unwrap();
        match case {
            0 => first.resources[1].ownership = OwnershipState::Unowned,
            1 => first.links.retain(|l| l.source != ResourceName::Fresh(1)),
            2 => {
                let Knowledge::Known(writes) = &mut bad.effects.may_write else {
                    panic!()
                };
                writes.retain(|w| w.resource != ResourceName::Fresh(2));
            }
            3 => {
                first.resources.swap(1, 2);
            }
            4 => worlds.next().unwrap().resources[0].liveness = LivenessState::Live,
            5 => worlds.next().unwrap().effects.may_free = Knowledge::Unknown,
            _ => {
                let Knowledge::Known(frees) = &mut bad.effects.may_free else {
                    panic!()
                };
                frees.retain(|r| !matches!(r, ResourceName::InductiveChild { .. }));
            }
        }
        assert_eq!(bad.segment_exit(), None, "{case}");
    }
}

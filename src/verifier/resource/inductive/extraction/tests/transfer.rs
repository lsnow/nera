use super::*;
use crate::SpannedVirInstruction;
use crate::verifier::{
    contract::instantiate_contracts,
    summary::{
        self, CallSummaryOutcome, EffectJournal, SummaryBinding, SummaryRegistry,
        SummaryTransferContext,
    },
    transfer::{
        ContractTransferContext, LoanTransferContext, LoanTransferLimits,
        transfer_instruction_sequence_with_memory as execute,
        transfer_instruction_with_contracts_and_memory,
    },
};
mod segment_drain {
    include!("../../../../../../tests/support/segment_drain.rs");
}
mod fixtures {
    include!("../../../../../../tests/support/extraction_sealed.rs");
}
const REMOVED: PredicateHolder = PredicateHolder(200);
mod edges;
mod reinsert;

fn run(
    state: &ResourceState,
    code: &[SpannedVirInstruction],
    memory: &VirMemorySchema,
) -> ResourceState {
    let result = execute(state, code, memory).unwrap();
    assert!(
        result.all_obligations_proven(),
        "{:?}",
        result
            .obligations()
            .iter()
            .filter(|o| !o.is_proven())
            .collect::<Vec<_>>()
    );
    result.state().clone()
}

// Use the real CFG prefix, not a caller reconstructed from the expected answer.
fn input(
    unit: &ResolvedVirUnit<'_>,
) -> (
    ResourceState,
    VirLocation,
    PredicateHolder,
    crate::ProgramVerification,
) {
    let [main, _, destroy] = unit.runtime().functions else {
        panic!()
    };
    let block = &main.blocks[0];
    let call = block
        .instructions
        .iter()
        .position(|op| matches!(op.instruction, I::Call { .. }))
        .unwrap();
    let site = VirLocation::Instruction {
        function: main.id,
        block: block.id,
        ordinal: call as u64,
    };
    let report = crate::verify_program(unit, Default::default()).unwrap();
    // Capture the real prefix for both positive and deliberately broken bodies.
    assert!(report.functions()[&destroy.id].is_verified());
    assert!(report.trust_report().entries().is_empty());
    let cfg = report.functions()[&main.id].cfg();
    for o in cfg.obligations() {
        if matches!(o.location(),VirLocation::Instruction{block:b,ordinal,..} if b==block.id && ordinal<call as u64)
        {
            assert!(o.obligation().is_proven(), "{o:?}");
        }
    }
    let s = cfg.blocks()[&block.id].instruction_states().unwrap()[call - 1].clone();
    let holder = *s.predicates.inductive.keys().next().unwrap();
    (s, site, holder, report)
}

fn path(s: &ResourceState, root: PredicateHolder) -> Vec<&InductiveInstance> {
    let mut p = &s.predicates.inductive[&root];
    let mut chain = vec![p];
    while let Some(h) = p.construction.step() {
        p = &s.predicates.sealed_inductive[&h.tail];
        chain.push(p);
    }
    chain
}

// Independently of the production call, prove
// the actual suffix including ordinary reads, physical release, discharging
// its receipt, and the separate already-verified consuming package boundary.
fn cleanup(
    unit: &ResolvedVirUnit<'_>,
    report: &crate::ProgramVerification,
    t: &ExtractionTransfer,
) {
    let [main, _, destroy] = unit.runtime().functions else {
        panic!()
    };
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let VirLocation::Instruction { block, ordinal, .. } = t.sites.location else {
        panic!()
    };
    let b = main.blocks.iter().find(|b| b.id == block).unwrap();
    let memory = unit.runtime().memory;
    let mut rest = &b.instructions[ordinal as usize + 1..];
    let mut s = t.state.clone();
    if let Some(holder) = t.detached {
        let r = &t.state.predicates.inductive[&holder];
        let close = |s: &ResourceState| {
            transfer_step(
                s,
                memory,
                &r.definition,
                r.definition.module,
                &StepEffect::Finish {
                    holder,
                    instance: r.id,
                    opening: r.opening.as_ref().unwrap().id,
                    tail: TailDisposition::Finished,
                },
            )
        };
        let i = rest
            .iter()
            .position(|op| matches!(op.instruction, I::Free { .. }))
            .unwrap();
        s = run(&s, &rest[..i], memory);
        assert!(close(&s).is_err());
        s = run(&s, &rest[i..=i], memory);
        s = close(&s).unwrap();
        assert!(close(&s).is_err());
        rest = &rest[i + 1..];
    }
    let call = rest
        .iter()
        .position(|op| matches!(op.instruction, I::Call { .. }))
        .unwrap();
    s = run(&s, &rest[..call], memory);
    // Project the verified destroy body afresh and let the ordinary private
    // registry close it. Never inject a public summary or assume a scalar.
    let verified = &report.functions()[&destroy.id];
    let cfg = crate::CfgAnalysisConfig::default();
    let binding = SummaryBinding::new(SummaryBinding::unit(unit), destroy.id, cfg);
    let mut registry = SummaryRegistry::new(binding.clone());
    let mut candidate = summary::project(
        unit,
        destroy,
        verified.cfg(),
        verified.postconditions(),
        verified.proofs(),
        binding,
    )
    .unwrap();
    registry.close(&destroy.name, &mut candidate, verified.cfg());
    assert_eq!(&candidate, verified.summary());
    let contracts = instantiate_contracts(unit).unwrap();
    let journal = std::cell::RefCell::new(EffectJournal::default());
    let index = b.instructions.len() - rest.len() + call;
    let call_site = main
        .blocks
        .iter()
        .filter(|bb| bb.id < b.id)
        .map(|bb| bb.instructions.len())
        .sum::<usize>()
        + index;
    let applied = transfer_instruction_with_contracts_and_memory(
        &s,
        &rest[call],
        ContractTransferContext {
            contracts: &contracts,
            call_site: call_site as u64,
            load_module: None,
            summary: Some(SummaryTransferContext {
                site: None,
                case_ordinal: 0,
                registry: Some(&registry),
                journal: &journal,
                limit: cfg.max_relation_evidence,
                audit_limit: cfg.max_summary_evidence,
            }),
        },
        memory,
        cfg.relation_limits,
        LoanTransferContext {
            borrows: unit.runtime().borrows,
            function: main.id,
            limits: LoanTransferLimits {
                max_region_pairs: cfg.max_region_pairs_per_instruction,
                max_active_loans: cfg.max_active_loans_per_case,
                max_aliases_per_loan: cfg.max_aliases_per_loan,
                max_region_constraints: cfg.max_region_constraints_per_function,
                max_reborrow_depth: cfg.max_reborrow_depth,
            },
        },
    )
    .unwrap();
    assert!(
        applied.obligations().iter().all(|o| o.is_proven()),
        "{:?}",
        applied.obligations()
    );
    let journal = journal.into_inner();
    let [observed] = journal.calls.as_slice() else {
        panic!()
    };
    assert_eq!(observed.outcome, CallSummaryOutcome::Applied);
    assert_eq!(observed.symbol, destroy.name);
    let expected = s
        .predicates
        .inductive
        .values()
        .chain(s.predicates.sealed_inductive.values())
        .filter_map(|r| Some(r.construction.step()?.allocation))
        .collect::<BTreeSet<_>>();
    assert!(!observed.observation.worlds.is_empty());
    for world in &observed.observation.worlds {
        assert_eq!(world.resources.len(), expected.len());
        assert_eq!(
            world
                .resources
                .iter()
                .map(|r| r.allocation)
                .collect::<BTreeSet<_>>(),
            expected
        );
    }
    let [consumed] = applied.states.as_slice() else {
        panic!()
    };
    let exit = run(consumed, &rest[call + 1..], memory);
    assert_eq!(exit.predicate_instance_count(), 0);
    assert!(
        exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    let T::Return { values } = &b.terminator.terminator else {
        panic!()
    };
    assert_eq!(
        exit.value(values[0]),
        Some(&AbstractValue::U64(U64Interval::exact(
            if t.detached.is_some() { 42 } else { 0 }
        )))
    );
}

#[test]
fn extracted_package_is_rebuilt_only_on_a_hit_and_real_owner_crosses_the_discriminator() {
    for (src, n, hit) in [
        (fixtures::SOURCE.to_string(), 5, Some(2)),
        (fixtures::at(1, None), 1, None),
        (fixtures::at(2, Some(1)), 2, None),
        (fixtures::at(3, Some(1)), 3, Some(1)),
        (fixtures::at(6, Some(0)), 6, None),
        (fixtures::at(6, Some(1)), 6, Some(1)),
        (fixtures::at(6, Some(4)), 6, Some(4)),
        (fixtures::at(6, Some(5)), 6, None),
        (fixtures::at(6, None), 6, None),
        (fixtures::foreign(), 5, None),
    ] {
        let out = crate::analyze(&crate::SourceFile::from_text("extract.nera", src.as_str()));
        let unit = out
            .vir()
            .unwrap_or_else(|| panic!("{:?}", out.issues()))
            .resolve()
            .unwrap();
        let (s, site, root, report) = input(&unit);
        let frozen = s.clone();
        let before = path(&s, root);
        assert_eq!(before.len(), n + 1);
        let id = before[0].id;
        let transfer = |state: &ResourceState, b: &mut LogicBudget| {
            transfer_segment_extraction(state, &unit, site, root, id, REMOVED, b)
        };
        let mut budget = LogicBudget::default();
        let t = transfer(&s, &mut budget)
            .unwrap_or_else(|e| panic!("n={n} hit={hit:?}: {e:?} {}", budget.remaining()));
        // The production CFG cannot expose either ledger before the exact
        // discriminator and elimination. Then it must agree with the independent
        // low-level replay, and automatically retire the implicit receipt.
        let VirLocation::Instruction {
            function,
            block,
            ordinal,
        } = site
        else {
            panic!()
        };
        let cfg = report.functions()[&function].cfg();
        let pending = &cfg.blocks()[&block].instruction_states().unwrap()[ordinal as usize];
        assert_eq!(pending.pending_result(), Some(root));
        assert!(
            pending.predicates.inductive.is_empty()
                && pending.predicates.sealed_inductive.is_empty()
        );
        assert!(pending.join(&s).is_err());
        let VirLocation::Instruction { block, ordinal, .. } = t.sites.location else {
            panic!()
        };
        let body = unit.runtime().functions[0]
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap();
        let op = &body.instructions[ordinal as usize];
        let analysis = &cfg.blocks()[&block];
        let states = analysis.instruction_states().unwrap();
        let before_use = if ordinal == 0 {
            analysis.entry_state().unwrap()
        } else {
            &states[ordinal as usize - 1]
        };
        let unpacked = &states[ordinal as usize];
        assert_eq!(before_use.pending_result(), Some(root));
        assert!(before_use.unpack_result(site, &op.instruction).is_none());
        // The old elimination looked at the output id but not the exact
        // instruction. The continuation must reject even an equal-id forgery.
        let mut changed = op.instruction.clone();
        match &mut changed {
            I::PermissionMove { result, .. } | I::PermissionDetach { result, .. } => {
                result.ty = VirType::U64;
            }
            _ => panic!(),
        }
        assert!(
            before_use
                .unpack_result(t.sites.location, &changed)
                .is_none()
        );
        assert_eq!(
            before_use
                .unpack_result(t.sites.location, &op.instruction)
                .as_ref(),
            Some(unpacked)
        );
        assert!(
            unpacked
                .unpack_result(t.sites.location, &op.instruction)
                .is_none()
        );
        assert!(unpacked.pending_result().is_none());
        assert_eq!(
            unpacked.inductive_predicate_instance(root),
            t.state.inductive_predicate_instance(root)
        );
        assert_eq!(path(unpacked, root), path(&t.state, root));
        assert_eq!(unpacked.allocations(), t.state.allocations());
        if let Some(x) = t.sites.removed {
            let mut broken = before_use.clone();
            let Some(AbstractValue::Permission(p)) = broken.value_mut(x.permission) else {
                panic!()
            };
            p.mark_consumed();
            assert!(
                broken
                    .unpack_result(t.sites.location, &op.instruction)
                    .is_none()
            );
            let free=body.instructions.iter().position(|op|matches!(op.instruction,I::Free{permission,..} if permission==x.permission)).unwrap();
            assert!(
                states[free - 1]
                    .release_result(unit.runtime().memory, x.permission)
                    .unwrap()
                    .1
                    .is_err()
            );
            assert_eq!(states[free].predicate_instance_count(), 1);
            assert!(states[free].predicates.extraction.is_none());
        }
        let after = path(&t.state, root);
        assert_effects(&t.effects, 16, 8);
        assert_eq!(t.instance, after[0].id);
        assert_eq!(t.instance == id, hit.is_none());
        assert_eq!(t.detached, hit.map(|_| REMOVED));
        assert_eq!(after.len() + usize::from(hit.is_some()), before.len());
        for ((i, a), b) in before
            .iter()
            .enumerate()
            .filter(|(i, _)| Some(*i) != hit)
            .zip(&after)
        {
            assert_eq!(a.id == b.id, hit.is_none_or(|x| i > x + 1));
            if let Some(x) = hit
                && i <= x + 1
            {
                // The detached record and opening occupy consecutive stamps.
                assert_eq!(b.id.0, s.next_predicate_scope + i as u64 + u64::from(i > x));
            }
            let Some(old) = a.construction.step() else {
                assert_eq!(a, b);
                continue;
            };
            let new = b.construction.step().unwrap();
            assert_eq!(old.permission, new.permission);
            assert_eq!(old.allocation, new.allocation);
            assert_eq!(new.binding, (i == 0).then_some(t.sites.root));
            if hit.is_none_or(|x| i.abs_diff(x) > 1) {
                assert_eq!(
                    s.allocation(old.allocation),
                    t.state.allocation(new.allocation)
                );
            }
        }
        if let Some(x) = hit {
            let h = before[x].construction.step().unwrap();
            let receipt = &t.state.predicates.inductive[&REMOVED];
            assert_eq!(receipt.id.0, s.next_predicate_scope + x as u64);
            assert_eq!(receipt.opening.as_ref().unwrap().id.0, receipt.id.0 + 1);
            assert!(!before.iter().any(|r| r.id == receipt.id));
            assert_eq!(
                receipt.construction.step().unwrap().allocation,
                h.allocation
            );
            assert_eq!(
                t.state.value(t.sites.removed.unwrap().permission),
                Some(&AbstractValue::Permission(h.permission))
            );
            assert_eq!(
                t.state.value(t.sites.removed.unwrap().pointer),
                Some(&AbstractValue::Pointer(h.pointer))
            );
            assert!(!after.iter().any(|r| r.id == before[x].id));
            relink::check_detached_frame(&t.state, REMOVED, &mut Default::default()).unwrap();
        } else {
            assert_eq!(t.sites.removed, None);
            assert_eq!(
                t.state.predicates.sealed_inductive,
                s.predicates.sealed_inductive
            );
        }
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert_eq!(transfer(&s, &mut short).unwrap_err(), Error::Budget);
        assert!(transfer(&t.state, &mut Default::default()).is_err());
        assert_eq!(s, frozen);
        cleanup(&unit, &report, &t);
    }
}

#[test]
fn reserved_result_binds_withdrawal_to_one_new_pair_and_preserves_history() {
    for selected in [0, 1, 3] {
        let src = fixtures::at(5, Some(selected));
        let out = crate::analyze(&crate::SourceFile::from_text("pending.nera", &src));
        let unit = out.vir().unwrap().resolve().unwrap();
        let (s, site, root, report) = input(&unit);
        let VirLocation::Instruction { block, ordinal, .. } = site else {
            panic!()
        };
        let i = ordinal as usize;
        let I::Call { results, .. } =
            &unit.runtime().functions[0].blocks[0].instructions[i].instruction
        else {
            panic!()
        };
        let after = &report.functions()[&site.function()].cfg().blocks()[&block]
            .instruction_states()
            .unwrap()[i];
        let head = s.predicates.inductive[&root].construction.step().unwrap();
        let binding = head.binding.unwrap();
        let answer = PredicateBinding {
            pointer: results[0].id,
            permission: results[1].id,
        };
        let check = |pre: &ResourceState, post: &ResourceState, index| {
            pre.suspends_result(binding, post, answer, index)
        };
        assert_eq!(check(&s, after, selected), Some(root));
        for index in 0..6 {
            assert_eq!(check(&s, after, index).is_some(), index == selected);
        }
        let history = VirValueId::new(900);
        for fault in 0..8 {
            let mut pre = s.clone();
            let mut post = after.clone();
            let used = *s.value(binding.permission).unwrap();
            let live = AbstractValue::Permission(head.permission);
            match fault {
                0 => *post.value_mut(binding.permission).unwrap() = live,
                1 => *post.value_mut(answer.permission).unwrap() = used,
                2 => {
                    *post.value_mut(binding.pointer).unwrap() =
                        AbstractValue::Pointer(AbstractPointer::null())
                }
                3 => post.next_predicate_scope += 1,
                4 => {
                    post.predicates
                        .inductive
                        .insert(root, s.predicates.inductive[&root].clone());
                }
                5 => {
                    post.predicates.sealed_inductive = s.predicates.sealed_inductive.clone();
                }
                n => {
                    let value = if n == 6 { live } else { used };
                    pre.define_value(history, value).unwrap();
                    post.define_value(history, value).unwrap();
                }
            }
            assert_eq!(
                check(&pre, &post, selected).is_some(),
                fault == 7,
                "fault {fault}"
            );
        }
    }
}

#[test]
fn reserved_result_never_installs_a_predicted_ledger_scope_or_extra_owner() {
    for target in [None, Some(1), Some(3)] {
        let src = fixtures::at(5, target);
        let out = crate::analyze(&crate::SourceFile::from_text("pending.nera", &src));
        let unit = out.vir().unwrap().resolve().unwrap();
        let (s, site, root, report) = input(&unit);
        let t = transfer_segment_extraction(
            &s,
            &unit,
            site,
            root,
            path(&s, root)[0].id,
            REMOVED,
            &mut Default::default(),
        )
        .unwrap();
        let VirLocation::Instruction { block, ordinal, .. } = t.sites.location else {
            panic!()
        };
        let cfg = &report.functions()[&site.function()].cfg().blocks()[&block];
        let b = unit.runtime().functions[0]
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap();
        let i = ordinal as usize;
        let op = &b.instructions[i].instruction;
        let states = cfg.instruction_states().unwrap();
        let before = if i == 0 {
            cfg.entry_state().unwrap()
        } else {
            &states[i - 1]
        };
        assert_eq!(
            before.unpack_result(t.sites.location, op).as_ref(),
            Some(&states[i])
        );
        for fault in 0..6 {
            let mut bad = before.clone();
            let Some(Obligation::Pending(p, _)) = &mut bad.predicates.extraction else {
                panic!()
            };
            let predicted = std::sync::Arc::make_mut(p).prediction_mut();
            match fault {
                0 => predicted.next_predicate_scope += 1,
                1 => {
                    predicted.predicates.inductive.remove(&root);
                }
                2 => {
                    predicted.predicates.sealed_inductive.clear();
                }
                3 => {
                    let mut extra = (*path(&s, root).last().unwrap()).clone();
                    extra.id = InductiveInstanceId(predicted.next_predicate_scope);
                    predicted.next_predicate_scope += 1;
                    predicted
                        .predicates
                        .sealed_inductive
                        .insert(extra.id, extra);
                }
                4 => {
                    let ssa = VirValueId::new(900);
                    let token = AbstractValue::Permission(
                        s.predicates.inductive[&root]
                            .construction
                            .step()
                            .unwrap()
                            .permission,
                    );
                    predicted.define_value(ssa, token).unwrap();
                    bad.define_value(ssa, token).unwrap();
                }
                _ => {
                    if let Some(Obligation::Detached(_, id)) = &mut predicted.predicates.extraction
                    {
                        id.0 += 1;
                    } else {
                        predicted.predicates.extraction =
                            Some(Obligation::Detached(root, t.instance));
                    }
                }
            }
            let snapshot = bad.clone();
            assert!(
                bad.unpack_result(t.sites.location, op).is_none(),
                "fault {fault}"
            );
            assert_eq!(bad, snapshot);
        }
    }
}

#[test]
fn forwarded_result_replays_the_exact_suspended_prefix_before_first_use() {
    forwarded_prefix(false);
}

#[test]
fn reserved_result_checks_the_live_carrier_and_address_before_advancing() {
    forwarded_prefix(true);
}

fn forwarded_prefix(damage: bool) {
    for hit in [false, true] {
        let (setup, rest) = fixtures::SOURCE
            .split_once("let answer=take(head,x);")
            .unwrap();
        let (miss, rest) = rest.split_once("let list=detach_owner(answer,h);").unwrap();
        let (user, bodies) = rest.split_once("fn take(").unwrap();
        let selector = if hit { "x" } else { "end" };
        let src = format!(
            "{setup}let envelope=take(head,{selector}); let mid=envelope; let answer=mid;
            {miss}let carried=answer; let selected=carried; let list=detach_owner(selected,h);
            {}fn take({bodies}",
            user.replace("answer", "selected")
        );
        let src = if damage {
            src.replace("addr==h", "h==addr")
        } else {
            src
        };
        let output = crate::analyze(&crate::SourceFile::from_text("forward.nera", &src));
        let unit = output.vir().unwrap().resolve().unwrap();
        let (s, site, root, report) = input(&unit);
        assert!(report.is_memory_checked_core0());
        let cfg = report.functions()[&site.function()].cfg();
        let transfer = |budget: &mut LogicBudget| {
            transfer_segment_extraction(
                &s,
                &unit,
                site,
                root,
                path(&s, root)[0].id,
                REMOVED,
                budget,
            )
        };
        let mut budget = LogicBudget::default();
        let t = transfer(&mut budget).unwrap();
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert_eq!(transfer(&mut short).unwrap_err(), Error::Budget);
        let mut moves = 0;
        let prefix = t.elimination.prefix();
        for (pos, (at, op)) in prefix.iter().enumerate() {
            let VirLocation::Instruction { block, ordinal, .. } = *at else {
                panic!()
            };
            let b = cfg.block(block).unwrap();
            let states = b.instruction_states().unwrap();
            let i = ordinal as usize;
            let before = if i == 0 {
                b.entry_state().unwrap()
            } else {
                &states[i - 1]
            };
            let after = &states[i];
            assert_eq!(before.pending_result(), Some(root));
            assert_eq!(after.pending_result(), Some(root));
            assert!(
                before.predicates.inductive.is_empty() && after.predicates.inductive.is_empty()
            );
            assert_eq!(before.delivery_continuation(root).is_some(), pos == 0);
            assert!(after.delivery_continuation(root).is_none());
            if damage {
                let mut bad = before.clone();
                let extra = VirValueId::new(900);
                let token = s.predicates.inductive[&root]
                    .construction
                    .step()
                    .unwrap()
                    .permission;
                bad.define_value(extra, AbstractValue::Permission(token))
                    .unwrap();
                let snapshot = bad.clone();
                assert!(!bad.advance_result(*at, op));
                assert_eq!(bad, snapshot);
                let mut bad = before.clone();
                let id = match op {
                    I::PermissionMove { source, .. } => *source,
                    I::RawAddress {
                        source_permission, ..
                    } => *source_permission,
                    I::PointerCompare { left, .. } => *left,
                    _ => continue,
                };
                match bad.value_mut(id).unwrap() {
                    AbstractValue::Permission(p) => p.mark_consumed(),
                    AbstractValue::Pointer(ptr) => *ptr = AbstractPointer::null(),
                    _ => panic!(),
                }
                let snapshot = bad.clone();
                assert!(!bad.advance_result(*at, op));
                assert_eq!(bad, snapshot);
            }
            let mut trial = before.clone();
            assert!(!trial.advance_result(site, op));
            assert!(!trial.advance_result(*at, &prefix[(pos + 1) % prefix.len()].1));
            assert_eq!(&trial, before);
            assert!(trial.advance_result(*at, op));
            assert!(!trial.advance_result(*at, op));
            if let I::PermissionMove { source, result } = op {
                moves += 1;
                let Some(AbstractValue::Permission(original)) = before.value(*source) else {
                    panic!()
                };
                assert_eq!(original.availability(), PermissionAvailability::Available);
                assert_eq!(after.value(result.id), before.value(*source));
                assert_eq!(
                    after.value(*source),
                    Some(&AbstractValue::Permission(
                        original.with_availability(PermissionAvailability::Consumed)
                    ))
                );
                assert_eq!(after.allocations(), before.allocations());
            }
        }
        assert_eq!(moves, if hit { 4 } else { 2 });
        let VirLocation::Instruction { block, ordinal, .. } = t.sites.location else {
            panic!()
        };
        let b = cfg.block(block).unwrap();
        let states = b.instruction_states().unwrap();
        let i = ordinal as usize;
        let before = if i == 0 {
            b.entry_state().unwrap()
        } else {
            &states[i - 1]
        };
        let op = &unit.runtime().functions[0]
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap()
            .instructions[i]
            .instruction;
        assert_eq!(
            before.unpack_result(t.sites.location, op).as_ref(),
            Some(&states[i])
        );
        let mut missing = before.clone();
        let Some(Obligation::Pending(_, next)) = &mut missing.predicates.extraction else {
            panic!()
        };
        *next -= 1;
        assert!(missing.unpack_result(t.sites.location, op).is_none());
        cleanup(&unit, &report, &t);
    }
}

fn assert_effects(effects: &SummaryEffects, forward: u64, back: u64) {
    let range = |root: bool, start| SummaryFootprint {
        resource: if root {
            ResourceName::Input {
                parameter: 0,
                payload_offsets: vec![],
            }
        } else {
            ResourceName::InductiveChild { parameter: 0 }
        },
        range: SummaryRange::Exact(ByteRange::new(start, start + 8).unwrap()),
    };
    let Knowledge::Known(reads) = &effects.may_read else {
        panic!()
    };
    let Knowledge::Known(writes) = &effects.may_write else {
        panic!()
    };
    assert_eq!(reads.len(), 2);
    assert_eq!(writes.len(), 3);
    for root in [true, false] {
        assert!(reads.contains(&range(root, forward)));
        assert!(writes.contains(&range(root, forward)));
    }
    assert!(writes.contains(&range(false, back)));
    assert_eq!(effects.may_free, Knowledge::Known(vec![]));
}

#[test]
fn actual_layout_and_reverse_comparison_survive_the_result_cut() {
    let src = fixtures::SOURCE
        .replace(
            "value:u64, prev:ptr<Node>, next:ptr<Node>,",
            "next:ptr<Node>, value:u64, prev:ptr<Node>,",
        )
        .replace("addr==h", "h==addr")
        .replace("middle==target", "target==middle")
        .replace("Node", "Cell")
        .replace("next", "outgoing")
        .replace("prev", "incoming");
    let out = crate::analyze(&crate::SourceFile::from_text("cell.nera", src.as_str()));
    let unit = out.vir().unwrap().resolve().unwrap();
    let (s, site, root, report) = input(&unit);
    let t = transfer_segment_extraction(
        &s,
        &unit,
        site,
        root,
        path(&s, root)[0].id,
        REMOVED,
        &mut Default::default(),
    )
    .unwrap();
    assert_effects(&t.effects, 0, 16);
    cleanup(&unit, &report, &t);
}

#[test]
fn no_result_from_an_unknown_target_spent_token_stale_chain_or_incomplete_edge() {
    let out = crate::analyze(&crate::SourceFile::from_text(
        "sealed.nera",
        fixtures::SOURCE,
    ));
    let unit = out.vir().unwrap().resolve().unwrap();
    let (s, site, root, _) = input(&unit);
    let old = path(&s, root);
    let x = old[2].id;
    let h = old[2].construction.step().unwrap();
    let owner = old[0].construction.step().unwrap();
    let VirLocation::Instruction { ordinal, .. } = site else {
        panic!()
    };
    let I::Call { arguments, .. } =
        &unit.runtime().functions[0].blocks[0].instructions[ordinal as usize].instruction
    else {
        panic!()
    };
    let try_cut = |state: &ResourceState, id, dest| {
        transfer_segment_extraction(state, &unit, site, root, id, dest, &mut Default::default())
    };
    assert!(try_cut(&s, x, REMOVED).is_err());
    assert!(try_cut(&s, old[0].id, root).is_err());
    let valid = try_cut(&s, old[0].id, REMOVED).unwrap();
    for instance in [valid.instance, old[0].id] {
        let stale = decomposition::DecompositionRequest {
            instance,
            holder: root,
            cut: x,
            module: old[0].definition.module,
        };
        assert!(
            decomposition::check_decomposition(&valid.state, stale, &mut Default::default())
                .is_err()
        );
    }
    for i in 0..12 {
        let mut changed = s.clone();
        let entry = changed.predicates.sealed_inductive.get_mut(&x).unwrap();
        match i {
            0 => entry.stale = true,
            1 => entry.construction.step_mut().unwrap().attached_to = None,
            2 => entry.construction.step_mut().unwrap().attached_to = Some(old[0].id),
            3 => entry.arguments.swap(0, 1),
            4 => entry.witnesses.clear(),
            5 => changed
                .define_value(
                    VirValueId::new(999),
                    AbstractValue::Permission(h.permission),
                )
                .unwrap(),
            6 => {
                *changed.value_mut(arguments[1]).unwrap() =
                    AbstractValue::Permission(owner.permission)
            }
            7 => changed
                .allocation_mut(h.allocation)
                .unwrap()
                .clear_address_contents(),
            8 => changed.next_predicate_scope = old[0].id.0,
            9 => {
                *changed.value_mut(arguments[2]).unwrap() =
                    AbstractValue::Pointer(AbstractPointer::new(
                        AbstractProvenance::Unknown,
                        U64Interval::exact(0),
                        owner.pointer.alignment(),
                    ))
            }
            _ => {
                // Replace the pointer domain in A.next, then also in the
                // suspended carrier. Matching two unknown domains does not
                // prove a whole-object access, even on a no-write path.
                if i == 11 {
                    entry.construction.step_mut().unwrap().pointer =
                        h.pointer.with_domain(crate::VirPointerDomain::Unknown);
                    *changed.value_mut(arguments[2]).unwrap() =
                        AbstractValue::Pointer(AbstractPointer::null());
                }
                let a = old[1].construction.step().unwrap();
                let parent = changed.allocation_mut(a.allocation).unwrap();
                let (range, access, p) = parent
                    .raw_observations(unit.runtime().memory)
                    .find(|(_, _, p)| *p == h.pointer)
                    .unwrap();
                parent.record_address_content(
                    range,
                    access,
                    p.with_domain(crate::VirPointerDomain::Unknown),
                );
                let cut = decomposition::DecompositionRequest {
                    holder: root,
                    instance: old[0].id,
                    cut: x,
                    module: old[0].definition.module,
                };
                decomposition::check_decomposition(&changed, cut, &mut Default::default()).unwrap();
            }
        }
        let frozen = changed.clone();
        let err = try_cut(&changed, old[0].id, REMOVED).unwrap_err();
        assert_eq!(
            err,
            if i == 9 {
                Error::Instruction(site)
            } else {
                Error::Profile
            },
            "{i}"
        );
        assert_eq!(changed, frozen);
    }
}

#[test]
fn even_a_miss_rechecks_the_hit_body_and_both_abi_arms() {
    for (old, new, site) in [
        ("next.prev=a;", "next.prev=middle;", "next.prev=middle;"),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,x)",
            "let list=detach_owner",
        ),
        (
            "take(item,target)",
            "take(item,middle)",
            "take(item,middle)",
        ),
        (
            "detach_owner(answer,middle)",
            "detach_owner(answer,target)",
            "let rest=detach_owner",
        ),
    ] {
        let src = fixtures::SOURCE
            .replace("take(head,x)", "take(head,end)")
            .replace(old, new);
        let out = crate::analyze(&crate::SourceFile::from_text("invalid.nera", src.as_str()));
        let unit = out.vir().unwrap().resolve().unwrap();
        let (s, call, root, report) = input(&unit);
        assert!(!report.is_memory_checked_core0());
        let frozen = s.clone();
        let error = transfer_segment_extraction(
            &s,
            &unit,
            call,
            root,
            path(&s, root)[0].id,
            REMOVED,
            &mut Default::default(),
        )
        .unwrap_err();
        let Error::Instruction(loc) = error else {
            panic!("{error:?}")
        };
        assert_eq!(
            unit.as_unit()
                .source_map
                .source_span(loc)
                .unwrap()
                .span
                .start(),
            src.find(site).unwrap()
        );
        assert_eq!(s, frozen);
    }
}

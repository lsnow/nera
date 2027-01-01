use super::*;
use crate::{SourceFile, analyze};

const RELEASE: &str = "fn main()->u64 {
    let memory=alloc<u64>(1); let mut i=0;
    while i<2 {if i==0 {free(memory);} i=i+1;} return i;
}";

fn recheck(
    source: &str,
    mutate: impl FnOnce(&mut FunctionCfgAnalysis),
) -> Result<(), CfgAnalysisError> {
    let output = analyze(&SourceFile::from_text("closure.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let function = &program.runtime().functions[0];
    // Disable candidate selection to test the actual partition fixpoint. Explicit
    // invariants are still active and receive a fresh frame in the replay.
    let config = CfgAnalysisConfig {
        max_loop_candidates: 0,
        max_loop_partition_cuts: 0,
        ..Default::default()
    };
    let mut result = analyze_function_cfg_with_config(&program, function.id, config).unwrap();
    assert!(result.all_obligations_proven());
    assert!(result.closure_audited());
    mutate(&mut result);
    replay(&program, function, config, &result, None)
}

fn replay(
    program: &ResolvedVirUnit<'_>,
    function: &VirFunction,
    config: CfgAnalysisConfig,
    result: &FunctionCfgAnalysis,
    registry: Option<&crate::verifier::summary::SummaryRegistry>,
) -> Result<(), CfgAnalysisError> {
    let contracts = registry.map(|_| instantiate_contracts(program).unwrap());
    let blocks = function.blocks.iter().map(|b| (b.id, b)).collect();
    let sites = assign_instruction_sites(&blocks)?;
    let sources = super::super::super::relation::audit::SourceIndex::new(program, function);
    let journal = std::cell::RefCell::new(result.summary_events.clone());
    let anchors =
        loops::Induction::new(program, function, config, &BTreeSet::new(), registry)?.anchors();
    let context = BlockEvaluationContext {
        function_entry: &result.function_entry_state,
        loop_blocks: &result.loop_blocks,
        scalar_anchors: &anchors,
        summary_context: super::super::super::summary::SummaryTransferContext {
            site: None,
            case_ordinal: 0,
            audit_limit: config.max_summary_evidence,
            registry,
            journal: &journal,
            limit: config.max_relation_evidence,
        },
        program,
        function,
        blocks: &blocks,
        contracts: contracts.as_ref(),
        relation_sources: &sources,
        instruction_sites: &sites,
        loan_limits: config.loan_limits(),
        config,
    };
    let mut obligations = BTreeMap::<_, Vec<_>>::new();
    for o in &result.obligations {
        obligations.entry(o.block()).or_default().push(*o);
    }
    let mut returns = BTreeMap::<_, Vec<_>>::new();
    for r in &result.returns {
        returns.entry(r.block()).or_default().push(r.clone());
    }
    audit(
        context,
        &BTreeSet::new(),
        &ConditionalResourceState::singleton(result.function_entry_state.clone()),
        &result.blocks,
        &result.refined_blocks,
        &obligations,
        &returns,
    )
}

#[test]
fn joined_products_replay_raw_boundaries_even_when_the_normalized_view_is_unchanged() {
    use crate::verifier::summary::{SummaryRegistry, SummaryState, transition::branched};
    use crate::{
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let lib = branched::provider(14);
    let files = [("binder", lib.as_str()), ("reader", branched::READER)]
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "reader::main",
    )
    .unwrap()
    .verify("reader")
    .unwrap();
    assert!(v.is_checked());
    let program = v.validated_unit().unwrap().resolve().unwrap();
    let rt = program.runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.name == "reader::main")
        .unwrap();
    let report = v.verification().unwrap().functions();
    let caller = &report[&f.id];
    let cfg = caller.cfg();
    assert!(cfg.loop_blocks().is_empty() && cfg.closure_audited());
    let mut registry = SummaryRegistry::new(caller.summary().binding.clone());
    for dep in rt.functions.iter().filter(|dep| dep.id != f.id) {
        let mut s = report[&dep.id].summary().clone();
        s.state = SummaryState::Candidate;
        registry.close(&dep.name, &mut s, report[&dep.id].cfg());
        assert_eq!(&s, report[&dep.id].summary());
    }
    let run = |candidate: &FunctionCfgAnalysis| {
        replay(&program, f, v.config(), candidate, Some(&registry))
    };
    run(cfg).unwrap();
    let index=f.blocks[0].instructions.iter().position(|op|matches!(&op.instruction,VirInstruction::Call{target,..} if target.symbol=="binder::flip")).unwrap();
    let original = &cfg.blocks[&f.entry];
    let first = original.indirect_transfer(index, 0).unwrap();
    assert_eq!(first.exits, [0, 1]);
    assert_eq!(first.outcomes[0], first.outcomes[1]);
    assert_ne!(
        first.outcomes,
        original.indirect_transfer(index, 1).unwrap().outcomes
    );
    for fault in 0..9 {
        let mut bad = cfg.clone();
        let block = bad.blocks.get_mut(&f.entry).unwrap();
        let table = &mut block.split_calls;
        let Some(CallReturns::Split(rows)) = table.get_mut(&index) else {
            panic!()
        };
        match fault {
            0 => rows[0].0.reverse(),
            1 => rows[1].0[1] = 0,
            2 => rows.swap(0, 1),
            3 => {
                rows.pop();
            }
            4 => {
                rows[0].1.pop();
            }
            5 => {
                table.remove(&index);
            }
            6 => {
                table.insert(index, CallReturns::Single(vec![1]));
            }
            7 => {
                table.insert(
                    index,
                    CallReturns::OverLimit {
                        direct: false,
                        inputs: 2,
                        outcomes: 4,
                        limit: 3,
                    },
                );
            }
            _ => {
                table.insert(usize::MAX, CallReturns::Single(vec![0]));
            }
        }
        assert_eq!(
            block.instruction_conditional_states(),
            original.instruction_conditional_states()
        );
        assert_eq!(
            run(&bad),
            Err(failure(f.entry, "raw call returns disagree with replay")),
            "{fault}"
        );
    }
}

use crate::verifier::summary::transition::segment_choices as choices;

#[test]
fn retirement_returns_require_the_frozen_block_case_and_actual_word() {
    use crate::verifier::summary::retirement_returns;
    let source = include_str!("../../../../spec/cases/verify/intrusive-destroy.nera");
    let output = crate::analyze(&SourceFile::from_text("cut.nera", source));
    let unit = output.vir().unwrap();
    let report = crate::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    let id = unit.runtime().functions[1].id;
    let f = &report.functions()[&id];
    let check = |cfg: &FunctionCfgAnalysis| retirement_returns(f.summary(), unit, id, cfg);
    assert!(check(f.cfg()).is_some());
    for fault in 0..7 {
        let mut cfg = f.cfg().clone();
        let [first, second] = cfg.returns.as_mut_slice() else {
            panic!()
        };
        match fault {
            0 => cfg.closure_audited = false,
            1 => second.case_ordinal += 1,
            2 => second.block = first.block,
            3 => cfg.returns.swap(0, 1),
            4 => second.values.clear(),
            5 => {
                cfg.blocks.remove(&first.block);
            }
            _ => {
                cfg.returns.pop();
            }
        }
        assert!(check(&cfg).is_none(), "{fault}");
    }
}

fn choice_preview() -> crate::verification::VerificationPreview {
    use crate::{
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let (lib, app) = choices::pair(11, 42);
    let files = [("relocate", lib), ("rehome", app)]
        .map(|(name, s)| SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), &s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
    .verify("rehome")
    .unwrap();
    assert!(v.is_checked());
    v
}

#[test]
fn strict_frame_requires_both_complete_frozen_routes_not_just_the_call_journal() {
    use crate::predicate_logic::LogicBudget;
    let v = choice_preview();
    let program = v.validated_unit().unwrap().resolve().unwrap();
    let runtime = program.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let proof = &v.verification().unwrap().functions()[&f.id];
    let cfg = proof.cfg();
    let check = |c: &FunctionCfgAnalysis| {
        crate::verifier::summary::transition::direct_abi(
            proof.summary(),
            &runtime.abis.function(f.id).unwrap().signature,
            c,
            &mut LogicBudget::default(),
        )
    };
    assert!(check(cfg).is_some());
    let audit = |b: &mut LogicBudget| {
        crate::verifier::resource_steps::audit_segment(
            &program,
            f,
            proof.summary(),
            cfg,
            v.config(),
            b,
        )
    };
    let mut budget = LogicBudget::default();
    audit(&mut budget).unwrap();
    for extra in [0, 1] {
        let mut cap = LogicBudget::default();
        cap.charge(budget.remaining() + extra).unwrap();
        assert_eq!(audit(&mut cap).is_some(), extra == 0);
    }
    // Leave the return states, journal, traces and summary copies intact.
    let VirLocation::Instruction { block, ordinal, .. } = cfg.extraction.as_ref().unwrap().descent
    else {
        panic!()
    };
    let i = ordinal as usize;
    let pre = &cfg.blocks[&block].instruction_conditional_states[i - 1];
    let post = &cfg.blocks[&block].instruction_conditional_states[i];
    assert_eq!(pre.cases().len(), 2);
    assert_eq!(pre.cases()[0], pre.cases()[1]);
    assert_ne!(post.cases()[0], post.cases()[1]);
    for row in 0..2 {
        for fault in 0..8 {
            let mut bad = cfg.clone();
            let b = bad.blocks.get_mut(&block).unwrap();
            let observed = match fault {
                0 => &mut b.entry_conditional_state,
                1 | 2 => &mut b.instruction_conditional_states[i - 1],
                3..=6 => &mut b.instruction_conditional_states[i],
                _ => &mut b.exit_conditional_state,
            };
            let mut cases = observed.cases().to_vec();
            match fault {
                1 | 3 => {
                    let root = *cfg
                        .function_entry_state()
                        .allocations()
                        .keys()
                        .next()
                        .unwrap();
                    cases[row].allocation_mut(root).unwrap().mark_dead();
                }
                4 => cases[row] = post.cases()[1 - row].clone(),
                5 => cases[row] = pre.cases()[row].clone(),
                6 => cases.push(cases[row].clone()),
                _ => {
                    cases.remove(row);
                }
            }
            *observed =
                ConditionalResourceState::routes(cases, v.config().guarded_limits()).unwrap();
            assert!(check(&bad).is_none(), "row {row} fault {fault}");
        }
    }
}

#[test]
fn frozen_join_checks_every_permission_use_even_when_the_collapsed_view_agrees() {
    let v = choice_preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.name == "relocate::insert")
        .unwrap();
    let proof = &v.verification().unwrap().functions()[&f.id];
    let cfg = proof.cfg();
    let check = |analysis: &FunctionCfgAnalysis| {
        crate::verifier::summary::transition::direct_abi(
            proof.summary(),
            &runtime.abis.function(f.id).unwrap().signature,
            analysis,
            &mut Default::default(),
        )
    };
    check(cfg).unwrap();
    assert_eq!(damage_transport(&v, f, cfg, check), [2, 6, 1, 3]);
}

#[test]
fn frozen_positions_replay_every_transfer_and_share_one_audit_budget() {
    use crate::{
        predicate_logic::LogicBudget,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let files = [
        (
            "nursery",
            include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        (
            "garden",
            include_str!("../../../../spec/cases/modules/intrusive/garden.nera"),
        ),
    ]
    .map(|(name, s)| SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "garden::main",
    )
    .unwrap()
    .verify("garden")
    .unwrap();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap();
    let proof = &v.verification().unwrap().functions()[&f.id];
    let cfg = proof.cfg();
    let audit = |c: &FunctionCfgAnalysis, b: &mut LogicBudget| {
        crate::verifier::resource_steps::audit_positions(
            &unit,
            f,
            proof.summary(),
            c,
            v.config(),
            b,
        )
    };
    let mut measured = LogicBudget::default();
    audit(cfg, &mut measured).unwrap();
    for short in [0, 1] {
        let mut b = LogicBudget::default();
        b.charge(measured.remaining() + short).unwrap();
        assert_eq!(audit(cfg, &mut b).is_some(), short == 0);
    }
    assert_eq!(
        damage_transport(&v, f, cfg, |c| audit(c, &mut Default::default())),
        [8, 4, 1, 1]
    );
}

fn damage_transport(
    v: &crate::verification::VerificationPreview,
    f: &crate::VirFunction,
    cfg: &FunctionCfgAnalysis,
    check: impl Fn(&FunctionCfgAnalysis) -> Option<()>,
) -> [usize; 4] {
    use crate::VirInstruction as I;
    let mut counts = [0; 4];
    for b in &f.blocks {
        for (index, op) in b.instructions.iter().enumerate() {
            let (kind, key) = match op.instruction {
                I::Load { permission, .. } => (0, permission),
                I::Write { permission, .. } => (1, permission),
                I::PermissionDetach { result, .. } | I::PermissionDetachAt { result, .. } => {
                    (2, result.id)
                }
                I::PermissionAttach { child, .. } | I::PermissionAttachAt { child, .. } => {
                    (3, child)
                }
                _ => continue,
            };
            let states = &cfg.blocks[&b.id].instruction_conditional_states[index];
            for row in 0..states.cases().len() {
                let mut damaged = cfg.clone();
                let block = damaged.blocks.get_mut(&b.id).unwrap();
                let mut cases = states.cases().to_vec();
                let AbstractValue::Permission(p) = *cases[row].value(key).unwrap() else {
                    panic!()
                };
                let availability = if kind == 3 {
                    PermissionAvailability::Available
                } else {
                    PermissionAvailability::Consumed
                };
                assert_ne!(p.availability(), availability);
                *cases[row].value_mut(key).unwrap() =
                    AbstractValue::Permission(p.with_availability(availability));
                block.instruction_conditional_states[index] =
                    ConditionalResourceState::routes(cases, v.config().guarded_limits()).unwrap();
                // Synchronize the redundant projection and any trailing exit.
                // Only actual re-execution can establish this transfer.
                block.instruction_states = block
                    .instruction_conditional_states
                    .iter()
                    .map(ConditionalResourceState::collapsed)
                    .collect();
                if index + 1 == b.instructions.len() {
                    block.exit_conditional_state =
                        block.instruction_conditional_states[index].clone();
                    block.exit_state = block.exit_conditional_state.collapsed();
                }
                assert!(check(&damaged).is_none(), "{:?} {index} {row}", b.id);
                counts[kind] += 1;
            }
        }
    }
    counts
}

#[test]
fn frozen_join_replays_both_rows_in_one_budget_and_rejects_spurious_state() {
    use crate::predicate_logic::LogicBudget;
    let v = choice_preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::insert")
        .unwrap();
    let proof = &v.verification().unwrap().functions()[&f.id];
    let cfg = proof.cfg();
    let check = |c: &FunctionCfgAnalysis, b: &mut LogicBudget| {
        crate::verifier::resource_steps::audit_segment(&unit, f, proof.summary(), c, v.config(), b)
    };
    let mut b = LogicBudget::default();
    check(cfg, &mut b).unwrap();
    for short in [0, 1] {
        let mut exact = LogicBudget::default();
        exact.charge(b.remaining() + short).unwrap();
        assert_eq!(check(cfg, &mut exact).is_some(), short == 0);
        assert_eq!(exact.remaining(), 0);
    }
    for fault in 0..9 {
        let mut damaged = cfg.clone();
        let block = damaged.blocks.get_mut(&f.entry).unwrap();
        match fault {
            0 => block.loop_block = true,
            1 => {
                block.split_calls.insert(0, CallReturns::Single(vec![0]));
            }
            2 => block.instruction_states = Ok(vec![]),
            3 => block.entry_state = Ok(cfg.function_entry_state().clone()),
            4 => block.exit_state = Ok(cfg.function_entry_state().clone()),
            5 => {
                block.instruction_conditional_states.pop();
            }
            6 => damaged.summary_events.incomplete = true,
            7 => {
                damaged.loop_blocks.insert(f.entry);
            }
            _ => {
                damaged.widened_blocks.insert(f.entry);
            }
        }
        assert!(
            check(&damaged, &mut LogicBudget::default()).is_none(),
            "{fault}"
        );
    }
}

#[test]
fn local_binders_reject_swapped_or_missing_opened_suffixes_at_publication() {
    let v = choice_preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.name == "relocate::insert")
        .unwrap();
    let verified = &v.verification().unwrap().functions()[&f.id];
    let check = |cfg: &FunctionCfgAnalysis| {
        crate::verifier::summary::transition::direct_abi(
            verified.summary(),
            &runtime.abis.function(f.id).unwrap().signature,
            cfg,
            &mut Default::default(),
        )
    };
    assert!(check(verified.cfg()).is_some());
    // Keep the actual ABI inputs, result, all trace copies and all public
    // effects. Only the physical opening at the first block is corrupted.
    for fault in 0..6 {
        let mut cfg = verified.cfg().clone();
        let opened = &mut cfg
            .blocks
            .get_mut(&f.entry)
            .unwrap()
            .entry_conditional_state;
        let mut rows = opened.cases().to_vec();
        assert_eq!(rows.len(), 2);
        match fault {
            0 | 1 => {
                rows.remove(fault);
            }
            2 | 3 => rows[fault - 2] = rows[3 - fault].clone(),
            4 => rows.swap(0, 1),
            _ => rows.push(rows[0].clone()),
        }
        *opened = ConditionalResourceState::routes(rows, v.config().guarded_limits()).unwrap();
        assert!(check(&cfg).is_none(), "fault {fault}");
    }
}

#[test]
fn recovered_envelopes_require_the_actual_final_cfg_and_every_exported_pair() {
    let v = choice_preview();
    let runtime = v.validated_unit().unwrap().runtime();
    for name in ["relocate::take", "relocate::insert"] {
        let id = runtime
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id;
        let f = &v.verification().unwrap().functions()[&id];
        let check = |cfg: &FunctionCfgAnalysis| {
            crate::verifier::summary::transition::direct_abi(
                f.summary(),
                &runtime.abis.function(id).unwrap().signature,
                cfg,
                &mut Default::default(),
            )
        };
        assert!(check(f.cfg()).is_some());
        for index in 0..f.cfg().returns.len() {
            for fault in 0..7 {
                let mut bad = f.cfg().clone();
                let exit = &mut bad.returns[index];
                match fault {
                    0 => exit.case_ordinal += 1,
                    1 => exit.values.clear(),
                    2 => exit.values.swap(0, 1),
                    3 => bad.segment_traces[index].visits.clear(),
                    4 => {
                        bad.blocks.remove(&exit.block);
                    }
                    5 => {
                        bad.returns.remove(index);
                    }
                    _ => {
                        bad.extraction = None;
                        bad.insertion = None;
                    }
                }
                assert!(check(&bad).is_none(), "{name} {index} {fault}");
            }
        }
    }
}

#[test]
fn segment_choices_replay_the_suspended_cut_and_the_actual_reinsertion_per_case() {
    let v = choice_preview();
    let program = v.validated_unit().unwrap().resolve().unwrap();
    let rt = program.runtime();
    let f = rt.functions.iter().find(|f| f.id == rt.entry).unwrap();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let pending = crate::verifier::verify::analyze(&program, v.config()).unwrap();
    let run = |candidate: &FunctionCfgAnalysis| {
        replay(&program, f, v.config(), candidate, Some(&pending.summaries))
    };
    run(cfg).unwrap();
    for (symbol, ids) in [("relocate::take", [4, 2]), ("relocate::insert", [1, 1])] {
        let (block,index)=f.blocks.iter().find_map(|b| b.instructions.iter().position(|i|matches!(&i.instruction,VirInstruction::Call{target,..} if target.symbol==symbol)).map(|i|(b.id,i))).unwrap();
        let original = &cfg.blocks[&block];
        let CallReturns::Direct(rows) = &original.split_calls[&index] else {
            panic!()
        };
        assert!(rows.iter().all(|r| r.len() == 1));
        assert_eq!(rows.iter().map(|r| r[0].0).collect::<Vec<_>>(), ids);
        assert_ne!(rows[0][0].1, rows[1][0].1);
        for fault in 0..7 {
            let mut bad = cfg.clone();
            let b = bad.blocks.get_mut(&block).unwrap();
            let table = &mut b.split_calls;
            let Some(CallReturns::Direct(rows)) = table.get_mut(&index) else {
                panic!()
            };
            match fault {
                0 => rows.swap(0, 1),
                1 => rows[1][0].0 ^= 1,
                2 => rows[1][0].1 = rows[0][0].1.clone(),
                3 => {
                    rows.pop();
                }
                4 => rows.push(rows[0].clone()),
                5 => {
                    table.remove(&index);
                }
                _ => {
                    table.insert(index, CallReturns::Single(vec![ids[0]]));
                }
            }
            assert_eq!(
                b.instruction_conditional_states(),
                original.instruction_conditional_states()
            );
            assert_eq!(
                run(&bad),
                Err(failure(block, "raw call returns disagree with replay")),
                "{symbol} {fault}"
            );
        }
    }
}

#[test]
fn selector_cells_require_an_ordered_exhaustive_cover_before_and_after_replay() {
    use crate::verifier::summary::transition::covered_inputs;
    use crate::{
        AbstractValue, U64Interval,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let (lib, app) = choices::interval(11);
    let files = [("relocate", lib), ("rehome", app)]
        .map(|(name, s)| SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), &s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
    .verify("rehome")
    .unwrap();
    assert!(v.is_checked());
    let program = v.validated_unit().unwrap().resolve().unwrap();
    let rt = program.runtime();
    let f = rt.functions.iter().find(|f| f.id == rt.entry).unwrap();
    let b = f.blocks.iter().find(|b| b.id == f.entry).unwrap();
    let (index, target, args) = b
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| match &op.instruction {
            VirInstruction::Call {
                target, arguments, ..
            } if target.symbol == "relocate::take" => Some((i, target, arguments)),
            _ => None,
        })
        .unwrap();
    let functions = v.verification().unwrap().functions();
    let cfg = functions[&f.id].cfg();
    let body = functions[&rt.call_target_id(target).unwrap()].summary();
    let block = &cfg.blocks[&b.id];
    let input = &block.instruction_conditional_states()[index - 1].cases()[1];
    let row = block.direct_transfer(index, 1, input).unwrap();
    let key = args[2];
    let check = |rows: &[(usize, ResourceState)]| {
        covered_inputs(body, input, args, rows.iter().map(|(_, s)| s)).is_some()
    };
    assert!(check(row));
    let word = |lo, hi| AbstractValue::U64(U64Interval::new(lo, hi).unwrap());
    assert_eq!(
        row.iter()
            .map(|(_, s)| *s.value(key).unwrap())
            .collect::<Vec<_>>(),
        [
            word(0, 10),
            word(11, 11),
            word(12, 41),
            word(42, 42),
            word(43, u64::MAX)
        ]
    );
    let pending = crate::verifier::verify::analyze(&program, v.config()).unwrap();
    for fault in 0..10 {
        let mut bad = cfg.clone();
        let block = bad.blocks.get_mut(&b.id).unwrap();
        let Some(CallReturns::Direct(rows)) = block.split_calls.get_mut(&index) else {
            panic!()
        };
        let r = &mut rows[1];
        match fault {
            0..=4 => {
                r.remove(fault);
            }
            5 => r.swap(0, 2),
            6 => r[2] = r[0].clone(),
            7 => *r[0].1.value_mut(key).unwrap() = word(0, 11),
            8 => *r[4].1.value_mut(key).unwrap() = word(43, u64::MAX - 1),
            _ => *r[2].1.value_mut(key).unwrap() = word(13, 41),
        }
        assert!(!check(r), "{fault}");
        assert_eq!(
            replay(&program, f, v.config(), &bad, Some(&pending.summaries)),
            Err(failure(b.id, "raw call returns disagree with replay"))
        );
    }
}

#[test]
fn frozen_replay_rejects_missing_phase_exit_return_and_obligations() {
    recheck(RELEASE, |_| {}).unwrap();
    for mutation in 0..5 {
        let result = recheck(RELEASE, |cfg| match mutation {
            0 => {
                let block = cfg
                    .blocks
                    .values_mut()
                    .find(|b| b.loop_block && b.entry_conditional_state.cases().len() > 1)
                    .unwrap();
                block.entry_conditional_state = ConditionalResourceState::singleton(
                    block.entry_conditional_state.cases()[0].clone(),
                );
            }
            1 => {
                let id = cfg.returns[0].block;
                cfg.blocks.get_mut(&id).unwrap().entry_conditional_state =
                    ConditionalResourceState::unreachable();
            }
            2 => cfg.returns.clear(),
            3 => cfg.obligations.clear(),
            4 => {
                cfg.blocks.pop_last();
            }
            _ => unreachable!(),
        });
        assert!(
            matches!(result, Err(CfgAnalysisError::ClosureAuditFailed { .. })),
            "{mutation}: {result:?}"
        );
    }
}

#[test]
fn explicit_cut_obligations_are_regenerated_not_trusted() {
    let source = "fn main()->u64 {let mut i=0; while i<3 {invariant i<=3; i=i+1;} return i;}";
    recheck(source, |_| {}).unwrap();
    assert!(
        recheck(source, |cfg| {
            cfg.obligations.retain(|o| {
                !matches!(
                    o.obligation().kind(),
                    ResourceObligationKind::LoopInvariantEstablished {
                        back_edge: true,
                        ..
                    }
                )
            });
        })
        .is_err()
    );
}

#[test]
fn conditional_observations_remain_subject_to_backedge_replay() {
    let source = "fn main()->u64 {let p=alloc<u64>(1); let mut i=0; while i<3 {
        invariant i!=0 || alive(p.region); if i==0 {free(p);} i=i+1;} return i;}";
    recheck(source, |_| {}).unwrap();
    assert!(
        recheck(source, |cfg| cfg.obligations.retain(|o| !matches!(
            o.obligation().kind(),
            ResourceObligationKind::LoopInvariantEstablished {
                back_edge: true,
                ..
            }
        )))
        .is_err()
    );
}

#[test]
fn all_proven_obligations_without_closure_are_not_success() {
    recheck(RELEASE, |cfg| {
        cfg.closure_audited = false;
        assert!(!cfg.all_obligations_proven());
    })
    .unwrap();
}

#[test]
fn coverage_cannot_revive_permission_or_reuse_old_scalar_and_drop_flag() {
    use crate::verifier::resource::*;
    let id = VirValueId::new;
    let mut live = ResourceState::new();
    let allocation = AbstractAllocationId::new(0);
    live.define_allocation(
        allocation,
        AbstractAllocation::new(crate::VirRegionId::new(0), 8, 8).unwrap(),
    )
    .unwrap();
    let mut permission = AbstractPermission::new(
        AbstractProvenance::Known(allocation),
        AbstractByteRange::Exact(ByteRange::new(0, 8).unwrap()),
        AccessPermission::Write,
        FreeCapability::Yes,
    );
    live.define_value(id(0), AbstractValue::Permission(permission))
        .unwrap();
    live.define_value(id(1), AbstractValue::U64(U64Interval::exact(0)))
        .unwrap();
    live.define_value(id(2), AbstractValue::Bool(AbstractBool::True))
        .unwrap();
    let mut dead = live.clone();
    dead.allocation_mut(allocation).unwrap().mark_dead();
    permission.mark_consumed();
    *dead.value_mut(id(0)).unwrap() = AbstractValue::Permission(permission);
    *dead.value_mut(id(1)).unwrap() = AbstractValue::U64(U64Interval::exact(1));
    *dead.value_mut(id(2)).unwrap() = AbstractValue::Bool(AbstractBool::False);
    assert!(live.covers_cfg_case(&live));
    assert!(dead.covers_cfg_case(&dead));
    assert!(!live.covers_cfg_case(&dead));
    assert!(!dead.covers_cfg_case(&live));
    for field in [1, 2] {
        let mut stale = dead.clone();
        *stale.value_mut(id(field)).unwrap() = *live.value(id(field)).unwrap();
        assert!(!stale.covers_cfg_case(&dead));
    }
    let mut stale = dead.clone();
    *stale.value_mut(id(0)).unwrap() = *live.value(id(0)).unwrap();
    assert!(!stale.covers_cfg_case(&dead));
}

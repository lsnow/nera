//! Private constructor routes. Delivery cases retain their original order
//! within each block. Reconstruct the local ordinal from actual predecessor
//! visits; the world index is not the block-local index.
use super::super::extraction::Route;
use super::*;
use crate::verifier::{
    inductive::{
        composition::{drain, graft},
        extraction,
    },
    transfer,
};
mod descent;

fn routes(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
) -> Option<(VirPredicateId, Vec<Route>)> {
    let cfg = proof.cfg();
    let entry = cfg.function_entry_state();
    let body = proof.summary();
    body.validate_structure(program, f.id, config).ok()?;
    if cfg.graft.is_some() {
        return position_routes(
            program,
            f,
            &Frozen { body, cfg, config },
            &mut Default::default(),
        );
    }
    if let Some(expected) = &cfg.drain {
        if !summary::drain::authorized(body) {
            return None;
        }
        let (actual, paths) = drain::paths(program, f, entry, config.max_guarded_cases_per_block)?;
        if &actual != expected || body.drain.as_ref() != Some(expected) {
            return None;
        }
        return Some((
            actual.predicate,
            paths
                .into_iter()
                .map(Box::new)
                .map(Route::Positions)
                .collect(),
        ));
    }
    let (predicate, paths) = if let Some(expected) = &cfg.extraction {
        if !summary::authorized_extraction(body) {
            return None;
        }
        let (actual, paths) = extraction::paths(program, f, entry)?;
        if &actual != expected || body.extraction.as_ref() != Some(expected) {
            return None;
        }
        (actual.predicate, paths)
    } else {
        let expected = cfg.insertion.as_ref()?;
        let (actual, paths) = extraction::insertion_paths(program, f, entry)?;
        if &actual != expected || body.insertion.as_ref() != Some(expected) {
            return None;
        }
        (actual.predicate, paths)
    };
    Some((
        predicate,
        paths
            .into_iter()
            .map(Box::new)
            .map(Route::Segment)
            .collect(),
    ))
}

struct Frozen<'a> {
    cfg: &'a FunctionCfgAnalysis,
    body: &'a summary::FunctionSummary,
    config: CfgAnalysisConfig,
}

fn position_routes(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &Frozen<'_>,
    budget: &mut LogicBudget,
) -> Option<(VirPredicateId, Vec<Route>)> {
    let Frozen { cfg, body, config } = *proof;
    let expected = cfg.graft.as_ref()?;
    if cfg.function() != f.id
        || body.graft.as_ref() != Some(expected)
        || cfg.drain.is_some()
        || cfg.pool.is_some()
        || cfg.extraction.is_some()
        || cfg.insertion.is_some()
        || !cfg.segment_traces.is_empty()
        || cfg.position_traces.len() != expected.exits.len()
        || cfg.summary_events.incomplete
        || !cfg.summary_events.calls.is_empty()
        || !cfg.summary_pending.is_empty()
        || !cfg.guarded_precision_losses.is_empty()
        || !cfg.loop_blocks.is_empty()
        || !cfg.widened_blocks.is_empty()
    {
        return None;
    }
    let cases = expected.exits.iter().map(|e| e.0).collect::<Vec<_>>();
    let (actual, paths) = graft::reopen(
        program,
        f,
        cfg.function_entry_state(),
        config.max_guarded_cases_per_block,
        &cases,
        budget,
    )?;
    (&actual == expected).then(|| {
        (
            actual.predicate,
            paths.into_iter().map(Box::new).map(Route::Graft).collect(),
        )
    })
}

pub(in crate::verifier) fn audit_positions(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    body: &summary::FunctionSummary,
    cfg: &FunctionCfgAnalysis,
    config: CfgAnalysisConfig,
    budget: &mut LogicBudget,
) -> Option<()> {
    let proof = Frozen { body, cfg, config };
    let (predicate, paths) = position_routes(program, f, &proof, budget)?;
    audit(program, f, &proof, predicate, paths, budget)
}

/// Mandatory before publication and at the module boundary for either
/// direction. Re-open only the submitted constructor premises. The folded
/// result, including its exact originals, cannot certify the intervening moves.
pub(in crate::verifier) fn audit_segment(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    body: &summary::FunctionSummary,
    cfg: &FunctionCfgAnalysis,
    config: CfgAnalysisConfig,
    budget: &mut LogicBudget,
) -> Option<()> {
    let [decl] = program.as_unit().specs.predicates() else {
        return None;
    };
    if cfg.function() != f.id
        || cfg.drain.is_some()
        || cfg.graft.is_some()
        || cfg.pool.is_some()
        || cfg.extraction != body.extraction
        || cfg.insertion != body.insertion
        || cfg.summary_events.incomplete
        || !cfg.summary_pending.is_empty()
        || !cfg.guarded_precision_losses.is_empty()
        || !cfg.loop_blocks.is_empty()
        || !cfg.widened_blocks.is_empty()
    {
        return None;
    }
    let entry = cfg.function_entry_state();
    let paths = match (&cfg.extraction, &cfg.insertion) {
        (Some(p), None)
            if p.predicate == decl.id
                && p.plan.covers_cases(&p.exits)
                && p.plan.matches(f, &p.exits, &p.effects)
                && p.plan.observed_selection(
                    &cfg.segment_traces,
                    &program.runtime().abis.function(f.id)?.signature,
                    program.runtime().memory,
                ) =>
        {
            extraction::open_paths(program, f, entry, &p.plan, budget)?
        }
        (None, Some(p))
            if p.predicate == decl.id
                && cfg.summary_events.calls.is_empty()
                && p.covers_suffix()
                && p.plan.matches(f, &p.exits, &p.effects)
                && p.plan.observed_suffix(&cfg.segment_traces) =>
        {
            p.reopen(program, f, entry, budget)?
        }
        _ => return None,
    };
    let paths = paths
        .into_iter()
        .map(Box::new)
        .map(Route::Segment)
        .collect();
    audit(
        program,
        f,
        &Frozen { body, cfg, config },
        decl.id,
        paths,
        budget,
    )
}

fn audit(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &Frozen<'_>,
    predicate: VirPredicateId,
    paths: Vec<Route>,
    budget: &mut LogicBudget,
) -> Option<()> {
    let mut cursor = Cursor {
        tape: Tape::Audit,
        budget,
        report: ReplayReport::default(),
    };
    check_routes(program, f, proof, predicate, paths, &mut cursor).ok()?;
    (cursor.report.worlds == proof.cfg.returns().len()).then_some(())
}

pub(super) fn walk(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
    cursor: &mut Cursor<'_>,
) -> Result<(), E> {
    let (predicate, paths) = routes(program, f, proof, config).ok_or(E::Unsupported)?;
    check_routes(
        program,
        f,
        &Frozen {
            body: proof.summary(),
            cfg: proof.cfg(),
            config,
        },
        predicate,
        paths,
        cursor,
    )
}

fn check_routes(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &Frozen<'_>,
    predicate: VirPredicateId,
    paths: Vec<Route>,
    cursor: &mut Cursor<'_>,
) -> Result<(), E> {
    let Frozen { cfg, config, .. } = *proof;
    if program
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .any(|a| a.location.function() == f.id)
    {
        return Err(E::Unsupported);
    }
    if paths.len() != cfg.returns().len()
        || paths.len() > config.max_guarded_cases_per_block
        || cfg.blocks().len() != f.blocks.len()
    {
        return Err(E::Unsupported);
    }
    let runtime = program.runtime();
    let abi = &runtime.abis.function(f.id).ok_or(E::Unsupported)?.signature;
    let contracts = instantiate_contracts(program).map_err(|_| E::Unsupported)?;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    let mut visits = BTreeMap::<VirBlockId, usize>::new();
    let mut call_entry = None;
    for (world, mut path) in paths.into_iter().enumerate() {
        let mut trace = match &path {
            Route::Segment(p) => Some(p.trace(abi).ok_or(E::Unsupported)?),
            _ => None,
        };
        let mut positions = match &path {
            Route::Graft(p) => Some(p.trace(runtime.memory).ok_or(E::Unsupported)?),
            _ => None,
        };
        let route = path.blocks();
        if route.first() != Some(&f.entry) {
            return Err(E::Unsupported);
        }
        for (at, id) in route.iter().copied().enumerate() {
            let b = *blocks.get(&id).ok_or(E::Unsupported)?;
            // Destruction still uses normalized guards. Its collapsed views
            // cannot serve as evidence for a delivery route.
            let ordinal = *visits.entry(id).and_modify(|n| *n += 1).or_default();
            if let Some(t) = &mut trace {
                t.visits.push((id, ordinal));
            }
            if let Some(t) = &mut positions {
                t.visits.push((id, ordinal));
            }
            let frozen = if cfg.drain.is_none() {
                let block = cfg.block(id).ok_or(E::Unsupported)?;
                if block.entry_conditional_state().cases().get(ordinal) != Some(path.state())
                    || block.instruction_conditional_states().len() != b.instructions.len()
                {
                    return Err(E::Unsupported);
                }
                Some(block)
            } else {
                None
            };
            for (i, op) in b.instructions.iter().enumerate() {
                cursor.charge()?;
                let site = Site {
                    world,
                    location: VirLocation::Instruction {
                        function: f.id,
                        block: id,
                        ordinal: i as u64,
                    },
                };
                if let (Route::Segment(p), Some(t)) = (&path, &mut trace) {
                    p.observe_access(t, abi, runtime.memory, id, i, &op.instruction)
                        .ok_or(E::State(site))?;
                }
                if let (Route::Graft(p), Some(t)) = (&path, &mut positions) {
                    p.observe(f, id, i, &op.instruction, runtime.memory, t)
                        .ok_or(E::State(site))?;
                }
                let before = path.state().clone();
                let check = |state: &ResourceState| {
                    if frozen.is_some_and(|block| {
                        block.instruction_conditional_states()[i]
                            .cases()
                            .get(ordinal)
                            != Some(state)
                    }) {
                        return Err(E::State(site));
                    }
                    Ok(())
                };
                match &op.instruction {
                    I::PermissionAttach { .. }
                    | I::PermissionDetach { .. }
                    | I::PermissionAttachAt { .. }
                    | I::PermissionDetachAt { .. } => {
                        path.transport(&op.instruction).ok_or(E::Transfer(site))?;
                    }
                    I::Call {
                        target,
                        arguments,
                        results,
                    } => {
                        if runtime.call_target_id(target) != Some(f.id) {
                            return Err(E::Transfer(site));
                        }
                        let contract = contracts.get(target.contract).ok_or(E::Transfer(site))?;
                        let rule =
                            descent::check(proof, abi, contract, site, &op.instruction, &mut path)?;
                        if let (Route::Segment(p), Some(t)) = (&path, &mut trace) {
                            // Both continuations instantiate one call. Equal
                            // argument DTOs alone do not establish the frame.
                            if call_entry.get_or_insert_with(|| before.clone()) != &before {
                                return Err(E::State(site));
                            }
                            p.observe_cut(t, site.location, abi, &before, arguments, results)
                                .ok_or(E::State(site))?;
                        }
                        check(path.state())?;
                        cursor.report.instructions += 1;
                        cursor.emit(site, rule)?;
                        continue;
                    }
                    _ => {
                        let t = transfer::transfer_instruction_with_loans_and_memory(
                            &before,
                            op,
                            runtime.memory,
                            config.relation_limits,
                            LoanTransferContext {
                                borrows: runtime.borrows,
                                function: f.id,
                                limits: config.loan_limits(),
                            },
                        )
                        .map_err(|_| E::Transfer(site))?;
                        if t.states.len() != 1
                            || !t.obligations().iter().all(ResourceObligation::is_proven)
                        {
                            return Err(E::Transfer(site));
                        }
                        *path.state_mut() = t.states.into_iter().next().ok_or(E::Transfer(site))?;
                    }
                }
                check(path.state())?;
                cursor.instruction(
                    site,
                    &op.instruction,
                    &before,
                    path.state(),
                    Some(predicate),
                )?;
            }
            cursor.charge()?;
            let site = Site {
                world,
                location: VirLocation::Terminator {
                    function: f.id,
                    block: id,
                },
            };
            if frozen.is_some_and(|block| {
                block.exit_conditional_state().cases().get(ordinal) != Some(path.state())
            }) {
                return Err(E::State(site));
            }
            let next = route.get(at + 1).copied();
            let target = match &b.terminator.terminator {
                VirTerminator::Jump { target } => target,
                VirTerminator::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    let yes = Some(then_target.block) == next;
                    if positions.is_some() {
                        use crate::verifier::AbstractBool::{False, True};
                        if path.state().value(*condition)
                            != Some(&AbstractValue::Bool(if yes { True } else { False }))
                        {
                            return Err(E::Transfer(site));
                        }
                    }
                    if then_target.block == else_target.block
                        || !path.state_mut().narrow_bool_value(*condition, yes)
                    {
                        return Err(E::Transfer(site));
                    }
                    if yes { then_target } else { else_target }
                }
                VirTerminator::Return { values } if next.is_none() => {
                    if let (Route::Segment(p), Some(t)) = (&path, &mut trace) {
                        p.observe_return(t, values).ok_or(E::State(site))?;
                        if cfg.segment_traces.get(world) != Some(t) {
                            return Err(E::State(site));
                        }
                    }
                    let exit = &cfg.returns()[world];
                    if exit.block() != id
                        || exit.observation_state() != path.state()
                        || (frozen.is_some() && exit.case_ordinal() != ordinal)
                    {
                        return Err(E::State(site));
                    }
                    let exports = ReturnPredicateExports {
                        attached: path
                            .export(values, positions.as_mut())
                            .ok_or(E::Transfer(site))?,
                        ..Default::default()
                    };
                    if positions.as_ref() != cfg.position_traces.get(world) {
                        return Err(E::State(site));
                    }
                    let t = transfer_return(
                        id,
                        path.state(),
                        values,
                        &exports,
                        &BTreeMap::new(),
                        abi,
                        runtime.memory,
                        b.terminator.source_span,
                    )
                    .map_err(|_| E::Transfer(site))?;
                    if !t.successful
                        || !t.obligations.iter().all(ResourceObligation::is_proven)
                        || t.values != exit.values()
                        || &t.state != exit.state()
                    {
                        return Err(E::State(site));
                    }
                    cursor.emit(site, Rule::exported(values, &exports))?;
                    cursor.report.worlds += 1;
                    continue;
                }
                _ => return Err(E::Transfer(site)),
            };
            if next != Some(target.block) {
                return Err(E::Transfer(site));
            }
            path.edge(target, blocks.get(&target.block).ok_or(E::Transfer(site))?)
                .ok_or(E::Transfer(site))?;
            cursor.emit(
                site,
                Rule::Edge {
                    target: target.block,
                },
            )?;
        }
    }
    if cfg.drain.is_none() {
        for id in blocks.keys() {
            let block = cfg.block(*id).ok_or(E::Unsupported)?;
            let count = visits.get(id).ok_or(E::Unsupported)? + 1;
            // These routes never install raw call alternatives or perform
            // loop joins. A collapsed view may be an error, but it must be
            // the projection of precisely the rows we just replayed.
            if block.loop_block
                || !block.split_calls.is_empty()
                || block.entry_state != block.entry_conditional_state().collapsed()
                || block.exit_state != block.exit_conditional_state().collapsed()
                || block.instruction_states
                    != block
                        .instruction_conditional_states()
                        .iter()
                        .map(ConditionalResourceState::collapsed)
                        .collect()
                || !block.entry_conditional_state().is_precise()
                || !block.exit_conditional_state().is_precise()
                || block.entry_conditional_state().cases().len() != count
                || block.exit_conditional_state().cases().len() != count
                || block
                    .instruction_conditional_states()
                    .iter()
                    .any(|s| !s.is_precise() || s.cases().len() != count)
            {
                return Err(E::Unsupported);
            }
        }
    }
    Ok(())
}

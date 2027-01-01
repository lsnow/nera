//! Rebuild result coordinates from the implementation, not the summary's
//! numbering. Scalar answers can determine a later physical transfer too.
use super::*;

pub(in crate::verifier::summary) fn frozen_returns<'a>(
    function: &VirFunction,
    cfg: &'a FunctionCfgAnalysis,
) -> Option<BTreeMap<(crate::VirBlockId, usize), &'a ResourceState>> {
    if cfg.function() != function.id || !cfg.closure_audited() {
        return None;
    }
    let mut cases = BTreeMap::new();
    for block in &function.blocks {
        if matches!(block.terminator.terminator, VirTerminator::Return { .. }) {
            for (ordinal, case) in cfg
                .block(block.id)?
                .exit_conditional_state()
                .cases()
                .iter()
                .enumerate()
            {
                cases.insert((block.id, ordinal), case);
            }
        }
    }
    cases
        .keys()
        .copied()
        .eq(cfg.returns().iter().map(|r| (r.block(), r.case_ordinal())))
        .then_some(cases)
}

/// Structural paths have their own induction audit, not ordinary CFG
/// closure. Their order is the checked proof order, not sorted block ids.
/// Bind the plan and observations to the *final* analysis, then project the
/// actual SSA at every return, including converging block cases.
pub(in crate::verifier::summary) fn segment_returns(
    body: &FunctionSummary,
    cfg: &FunctionCfgAnalysis,
) -> Option<()> {
    let id = body.binding.function;
    let runtime = body.binding.unit.implementation.runtime();
    let function = runtime.functions.iter().find(|f| f.id == id)?;
    let abi = &runtime.abis.function(id)?.signature;
    let entry = function.blocks.iter().find(|b| b.id == function.entry)?;
    let traces = &cfg.segment_traces;
    let (observed, exits) = match (&body.extraction_shape, &body.insertion_shape) {
        (Some(s), None) => (&s.segment_traces, &s.exits),
        (None, Some(s)) => (&s.segment_traces, &s.exits),
        _ => return None,
    };
    if cfg.function() != id
        || cfg.extraction != body.extraction
        || cfg.insertion != body.insertion
        || cfg.summary_events.calls != body.call_uses
        || observed != traces
        || traces.is_empty()
        || traces.len() != cfg.returns().len()
        || traces.len() != body.world_shapes.len()
        || exits.len() != traces.len()
    {
        return None;
    }
    let program = body.binding.unit.implementation.resolve().ok()?;
    crate::verifier::resource_steps::audit_segment(
        &program,
        function,
        body,
        cfg,
        body.binding.config,
        &mut Default::default(),
    )?;
    let opened = cfg.block(function.entry)?.entry_conditional_state().cases();
    if opened.len() != traces.len() {
        return None;
    }
    let mut projector = Projector::new(function, abi);
    let initial = cfg.function_entry_state();
    for (parameter, p) in entry.parameters.iter().enumerate() {
        projector.discover(
            initial,
            provenance(*initial.value(p.id)?),
            ResourceName::Input {
                parameter,
                payload_offsets: vec![],
            },
        );
    }
    let inputs = projector.names.clone();
    if projector.parameters(&entry.parameters, initial, ValueEpoch::Pre)? != body.inputs
        || projector.resources(initial, None) != body.input_resources
    {
        return None;
    }
    for (i, exit) in cfg.returns().iter().enumerate() {
        let at = (exit.block(), exit.case_ordinal());
        let before = cfg
            .block(at.0)?
            .exit_conditional_state()
            .cases()
            .get(at.1)?;
        let world = &body.world_shapes[i];
        if exits[i] != at
            || traces[i].visits.first() != Some(&(function.entry, i))
            || traces[i].visits.last() != Some(&at)
            || world.return_evidence != i
            || exit.observation_state() != before
        {
            return None;
        }
        let AbstractProvenance::Known(original) = provenance(*exit.values().first()?) else {
            return None;
        };
        traces[i].frozen_originals(&opened[i], before)?;
        projector.names.clone_from(&inputs);
        traces[i].bind_return(abi, &mut projector.names, original)?;
        projector.returned_values(before, exit, world)?;
    }
    Some(())
}

/// Bind every stored product to its final CFG, even when several paths
/// have identical physical return values and converge on the same block.
pub(in crate::verifier::summary) fn position_returns(
    body: &FunctionSummary,
    cfg: &FunctionCfgAnalysis,
) -> Option<()> {
    let unit = &body.binding.unit.implementation;
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == body.binding.function)?;
    let shape = body.graft_shape.as_ref()?;
    if shape.position_traces != cfg.position_traces
        || shape
            .exits
            .iter()
            .copied()
            .ne(cfg.returns().iter().map(|r| (r.block(), r.case_ordinal())))
    {
        return None;
    }
    crate::verifier::resource_steps::audit_positions(
        &unit.resolve().ok()?,
        f,
        body,
        cfg,
        body.binding.config,
        &mut Default::default(),
    )
}

/// Consumption has its own proof (including the recursive cut). Independently
/// bind *every* answer to the return SSA, even when the caller only uses a hull.
pub(crate) fn retirement_returns(
    body: &FunctionSummary,
    unit: &crate::ValidatedVirUnit,
    id: VirFunctionId,
    cfg: &FunctionCfgAnalysis,
) -> Option<()> {
    let runtime = unit.runtime();
    let function = runtime.functions.iter().find(|f| f.id == id)?;
    let abi = &runtime.abis.function(id)?.signature;
    let Knowledge::Known(alts) = &body.normal_returns else {
        return None;
    };
    let count = cfg.returns().len();
    if body.binding.function != id
        || &body.binding.unit.implementation != unit
        || body.results != [VirType::U64]
        || body.results != function.signature.results
        || count == 0
        || count != body.return_count
        || count != body.return_guards.len()
        || !body.inductive.as_ref()?.consumes_segment
        || !body
            .world_shapes
            .iter()
            .eq(alts.iter().flat_map(|a| &a.worlds))
    {
        return None;
    }
    let cases = frozen_returns(function, cfg)?;
    let mut projector = Projector::new(function, abi);
    let entry = function.blocks.iter().find(|b| b.id == function.entry)?;
    for (parameter, p) in entry.parameters.iter().enumerate() {
        if let Some(value) = cfg.function_entry_state().value(p.id) {
            projector.discover(
                cfg.function_entry_state(),
                provenance(*value),
                ResourceName::Input {
                    parameter,
                    payload_offsets: Vec::new(),
                },
            );
        }
    }
    // Projection groups equal guards in first-occurrence order, retaining
    // canonical evidence order within each group. Never sort by the answer.
    let mut used = vec![0; alts.len()];
    let mut groups = 0;
    for (i, (before, exit)) in cases.values().zip(cfg.returns()).enumerate() {
        let guard = projector.guard(exit.state());
        let group = alts.iter().position(|a| a.guard == guard)?;
        if group > groups || body.return_guards[i] != guard {
            return None;
        }
        if group == groups {
            groups += 1;
        }
        let world = alts[group].worlds.get(used[group])?;
        if world.return_evidence != i || world.values.len() != 1 {
            return None;
        }
        projector.returned_values(before, exit, world)?;
        used[group] += 1;
    }
    projector.losses.remove(&SummaryLoss::GuardProjection);
    (groups == alts.len()
        && used.into_iter().eq(alts.iter().map(|a| a.worlds.len()))
        && projector.losses.is_empty())
    .then_some(())
}

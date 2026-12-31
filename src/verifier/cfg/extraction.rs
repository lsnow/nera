//! Constructor-partitioned CFG analysis. No backedge join: an actual Call
//! transfers the direct subpackage, and both IH outcomes must reclose. Only
//! the private SCC trial and its final recheck can enter the recursive case.
//! A nonrecursive inverse step shares the same CFG/SSA and exit checks.
use super::*;
use crate::VirInstruction as I;
use crate::verifier::{
    contract,
    inductive::extraction,
    summary::{
        self, CallSummaryOutcome, SummaryRegistry, SummaryTransferContext, audit::CallObservation,
    },
    transfer,
};
use std::cell::RefCell;
mod caller;
use crate::verifier::inductive::composition::{drain, graft};
pub(super) use caller::call;

// Both structural protocols use the same production instruction transfer,
// SSA projections, evidence limits and return checks. No list-specific
// disposition is available on a branching path.
pub(super) enum Route {
    Segment(Box<extraction::Path>),
    Positions(Box<drain::Path>),
    Graft(Box<graft::Path>),
}
impl Route {
    pub(super) fn state(&self) -> &ResourceState {
        match self {
            Self::Segment(p) => &p.state,
            Self::Positions(p) => &p.state,
            Self::Graft(p) => &p.state,
        }
    }
    pub(super) fn state_mut(&mut self) -> &mut ResourceState {
        match self {
            Self::Segment(p) => &mut p.state,
            Self::Positions(p) => &mut p.state,
            Self::Graft(p) => &mut p.state,
        }
    }
    pub(super) fn blocks(&mut self) -> Vec<VirBlockId> {
        std::mem::take(match self {
            Self::Segment(p) => &mut p.blocks,
            Self::Positions(p) => &mut p.blocks,
            Self::Graft(p) => &mut p.blocks,
        })
    }
    pub(super) fn transport(&mut self, i: &I) -> Option<()> {
        match self {
            Self::Segment(p) => p.transport(i),
            Self::Positions(p) => p.transport(i),
            Self::Graft(p) => p.transport(i),
        }
    }
    pub(super) fn edge(&mut self, target: &crate::VirBlockTarget, b: &VirBasicBlock) -> Option<()> {
        let renames = target
            .arguments
            .iter()
            .zip(&b.parameters)
            .map(|(a, v)| (*a, v.id))
            .collect::<Vec<_>>();
        *self.state_mut() = self.state().project_cfg_case(&renames).ok()?;
        Some(())
    }
    pub(super) fn export(&self, values: &[VirValueId]) -> Option<BTreeSet<AbstractAllocationId>> {
        match self {
            Self::Segment(p) => p.export(values),
            Self::Positions(p) => p.export(),
            Self::Graft(p) => p.export(values),
        }
    }
}

pub(super) fn analyze(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    contracts: &InstantiatedContracts,
    config: CfgAnalysisConfig,
    registry: &SummaryRegistry,
    entry: &ResourceState,
) -> Option<FunctionCfgAnalysis> {
    crate::verifier::work::count(|w| w.cfg_attempts = w.cfg_attempts.saturating_add(1));
    use summary::structural::{CONSUMER, PAIR, PRODUCT, STEP};
    let goal = registry.structural_goal(f.id)?;
    let predicate = goal.predicate?;
    let mut graft = None;
    let (removal, insertion, drain, paths) = match goal.interface {
        PRODUCT => {
            let (proof, paths) =
                graft::paths(program, f, entry, config.max_guarded_cases_per_block)?;
            graft = Some(proof);
            (
                None,
                None,
                None,
                paths.into_iter().map(Box::new).map(Route::Graft).collect(),
            )
        }
        CONSUMER => {
            let (proof, paths) =
                drain::paths(program, f, entry, config.max_guarded_cases_per_block)?;
            (
                None,
                None,
                Some(proof),
                paths
                    .into_iter()
                    .map(Box::new)
                    .map(Route::Positions)
                    .collect::<Vec<_>>(),
            )
        }
        PAIR => {
            let (proof, paths) = extraction::insertion_paths(program, f, entry)?;
            (
                None,
                Some(proof),
                None,
                paths
                    .into_iter()
                    .map(Box::new)
                    .map(Route::Segment)
                    .collect(),
            )
        }
        STEP => {
            let (proof, paths) = extraction::paths(program, f, entry)?;
            (
                Some(proof),
                None,
                None,
                paths
                    .into_iter()
                    .map(Box::new)
                    .map(Route::Segment)
                    .collect(),
            )
        }
        _ => return None,
    };
    // Completeness is proved over the enabled guard coordinates, not by
    // the number of paths. Now require one physical replay per witness.
    let count = match (&graft, &drain, &removal, &insertion) {
        (Some(p), None, None, None) if p.covers_positions() => p.exits.len(),
        (None, Some(p), None, None) => p.exits.len(),
        (None, None, Some(p), None) if p.plan.covers_cases(&p.exits) => p.exits.len(),
        (None, None, None, Some(p)) if p.covers_suffix() => p.exits.len(),
        _ => return None,
    };
    if paths.len() != count || config.max_guarded_cases_per_block < paths.len() {
        return None;
    }
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let sites = assign_instruction_sites(&blocks).ok()?;
    let abi = &program.runtime().abis.function(f.id)?.signature;
    let memory = program.runtime().memory;
    let mut visits = 0u64;
    let mut states = BTreeMap::<_, Vec<Vec<ResourceState>>>::new();
    let mut obligations = Vec::new();
    let sources = crate::verifier::relation::audit::SourceIndex::new(program, f);
    let mut queries = Vec::new();
    let mut relations = Vec::new();
    let mut provenance = Vec::new();
    let mut weight = 0usize;
    let mut returns = Vec::new();
    let events = RefCell::new(summary::EffectJournal::default());
    let journal = SummaryTransferContext {
        site: None,
        registry: Some(registry),
        case_ordinal: 0,
        journal: &events,
        limit: config.max_relation_evidence,
        audit_limit: config.max_summary_evidence,
    };
    let AbstractValue::Pointer(root) = *entry.value(blocks[&f.entry].parameters[0].id)? else {
        return None;
    };
    if graft.is_some() {
        for (storage, binding) in abi
            .parameters()
            .iter()
            .map(|b| (false, b))
            .chain(abi.results().iter().map(|b| (true, b)))
        {
            let &[slot, _] = binding.parameter_slots() else {
                return None;
            };
            let AbstractValue::Pointer(p) =
                *entry.value(blocks[&f.entry].parameters.get(slot as usize)?.id)?
            else {
                return None;
            };
            let AbstractProvenance::Known(id) = p.provenance() else {
                return None;
            };
            let size = entry.allocation(id)?.size_bytes();
            for kind in [summary::EffectKind::Read, summary::EffectKind::Write] {
                if storage && kind == summary::EffectKind::Read {
                    continue;
                }
                journal.record(summary::EffectEvent {
                    kind,
                    pointer: Some(p),
                    range: crate::AbstractByteRange::Exact(crate::ByteRange::new(0, size).ok()?),
                });
            }
        }
    } else if let Some(proof) = &drain {
        // The route checker restricts all memory operations to this whole
        // root. Projection lifts these conservative bounds to every child.
        let size = entry.allocations().values().next()?.size_bytes();
        for kind in [
            summary::EffectKind::Read,
            summary::EffectKind::Write,
            summary::EffectKind::Free,
        ] {
            journal.record(summary::EffectEvent {
                kind,
                pointer: Some(root),
                range: crate::AbstractByteRange::Exact(crate::ByteRange::new(0, size).ok()?),
            });
        }
        if proof.descents.is_empty() {
            return None;
        }
    } else if let Some(insert) = &insertion {
        let AbstractValue::Pointer(item) = *entry.value(blocks[&f.entry].parameters[2].id)? else {
            return None;
        };
        journal.forward_package_effects(&[(0, root), (2, item)], &insert.effects);
    } else {
        journal.forward_owner_effects(root, 0, &removal.as_ref()?.effects);
    }
    let mut descent = None;
    let mut segment_traces = vec![];
    let mut position_traces = vec![];
    for (world, mut path) in paths.into_iter().enumerate() {
        if let Route::Graft(p) = &path {
            position_traces.push(p.trace(memory)?);
        }
        if let Route::Segment(p) = &path {
            segment_traces.push(p.trace(abi)?);
        }
        let route = path.blocks();
        for (at, &id) in route.iter().enumerate() {
            crate::verifier::work::count(|w| w.block_visits = w.block_visits.saturating_add(1));
            visits += 1;
            if visits > config.max_block_visits {
                return None;
            }
            let b = blocks[&id];
            let block = states
                .entry(id)
                .or_insert_with(|| vec![Vec::new(); b.instructions.len() + 1]);
            let case_ordinal = block[0].len();
            if matches!(path, Route::Segment(_)) {
                segment_traces.last_mut()?.visits.push((id, case_ordinal));
            }
            if matches!(path, Route::Graft(_)) {
                position_traces.last_mut()?.visits.push((id, case_ordinal));
            }
            block[0].push(path.state().clone());
            for (index, op) in b.instructions.iter().enumerate() {
                let location = VirLocation::Instruction {
                    function: f.id,
                    block: id,
                    ordinal: index as u64,
                };
                if let Route::Graft(p) = &path {
                    p.observe(
                        f,
                        id,
                        index,
                        &op.instruction,
                        memory,
                        position_traces.last_mut()?,
                    )?;
                }
                if let Route::Segment(p) = &path {
                    p.observe_access(
                        segment_traces.last_mut()?,
                        abi,
                        memory,
                        id,
                        index,
                        &op.instruction,
                    )?;
                }
                let prior_queries = queries.len();
                let prior_checks = obligations.len();
                let mut add = |o: ResourceObligation| {
                    if !o.is_proven() {
                        return None;
                    }
                    let site = if matches!(
                        o.kind(),
                        ResourceObligationKind::CallContractAvailable { .. }
                            | ResourceObligationKind::CallContractPrecondition { .. }
                    ) {
                        VirLocation::CallEdge {
                            function: f.id,
                            block: id,
                            instruction: index as u64,
                        }
                    } else {
                        location
                    };
                    obligations.push(
                        cfg_obligation(
                            program,
                            id,
                            CfgObligationOrigin::Instruction { index },
                            site,
                            o,
                        )
                        .ok()?,
                    );
                    Some(())
                };
                match &op.instruction {
                    I::PermissionAttach { parent, .. }
                    | I::PermissionDetach { parent, .. }
                    | I::PermissionAttachAt { parent, .. }
                    | I::PermissionDetachAt { parent, .. } => {
                        path.transport(&op.instruction)?;
                        add(ResourceObligation::new(
                            ResourceObligationKind::PredicateCarrierMovable {
                                permission: *parent,
                            },
                            ObligationStatus::Proven,
                            op.source_span,
                        ))?;
                    }
                    I::Call {
                        arguments,
                        results,
                        target,
                    } => {
                        if !removal.as_ref().is_some_and(|e| location == e.descent)
                            && !drain
                                .as_ref()
                                .is_some_and(|p| p.descents.contains_key(&location))
                        {
                            return None;
                        }
                        let binding = if let Some(proposal) = &registry.proposing {
                            proposal.clone()
                        } else {
                            let hypothesis = registry.get(target)?;
                            if !registry.is_inductive(&target.symbol)
                                || hypothesis.state != summary::SummaryState::Hypothesis
                                || hypothesis.extraction != removal
                                || hypothesis.drain != drain
                            {
                                return None;
                            }
                            hypothesis.binding.clone()
                        };
                        let contract = contracts.get(target.contract)?;
                        let (_, checks) = contract::check_preconditions(
                            path.state(),
                            arguments,
                            contract,
                            config,
                        );
                        for c in checks {
                            add(ResourceObligation::new(
                                ResourceObligationKind::CallContractPrecondition {
                                    contract: target.contract,
                                    clause: c.clause,
                                    fact_origin: c.origin,
                                },
                                c.status,
                                op.source_span,
                            ))?;
                        }
                        let mut observation = CallObservation {
                            finding: Some(VerifierFinding::runtime(
                                program,
                                location,
                                op.source_span,
                            )?),
                            case_ordinal: 0,
                            instance_site: sites[&(id, index)],
                            guard: path.state().path_condition().clone(),
                            dependency: Some(binding),
                            arguments: arguments
                                .iter()
                                .map(|&a| (a, path.state().value(a).copied()))
                                .collect(),
                            concatenation: None,
                            mapping_loss: None,
                            worlds: vec![],
                        };
                        let [parameter, _] = recursive_owner(abi)?;
                        let actual = observation.arguments.get(parameter)?.1?;
                        let input = substitution(path.state(), actual, parameter, false)?;
                        let suffix = match &mut path {
                            Route::Graft(_) => return None,
                            Route::Segment(p) => {
                                let suffix =
                                    substitution(&p.state, p.remainder()?, parameter, true)?;
                                p.descend(arguments, results)?;
                                p.observe_cut(
                                    segment_traces.last_mut()?,
                                    location,
                                    abi,
                                    block[index].last()?,
                                    arguments,
                                    results,
                                )?;
                                suffix
                            }
                            Route::Positions(p) => {
                                p.descend(
                                    *drain.as_ref()?.descents.get(&location)?,
                                    arguments,
                                    results,
                                )?;
                                input.clone()
                            }
                        };
                        let result = results
                            .iter()
                            .map(|v| path.state().value(v.id).copied())
                            .collect::<Option<Vec<_>>>()?;
                        if contract::check_postconditions(path.state(), &result, contract)
                            .iter()
                            .any(|c| !c.status.is_proven())
                        {
                            return None;
                        }
                        add(ResourceObligation::new(
                            ResourceObligationKind::PredicateInterfaceValid {
                                predicate,
                                ensures: false,
                            },
                            ObligationStatus::Proven,
                            op.source_span,
                        ))?;
                        add(ResourceObligation::new(
                            ResourceObligationKind::CallContractAvailable {
                                contract: target.contract,
                            },
                            ObligationStatus::Proven,
                            op.source_span,
                        ))?;
                        match &path {
                            Route::Graft(_) => return None,
                            Route::Positions(_) => {
                                let interface = drain.as_ref()?;
                                for i in 0..count {
                                    observation.worlds.push(summary::audit::WorldInstantiation {
                                        alternative: 0,
                                        return_evidence: i,
                                        entry_links: vec![],
                                        exit_links: vec![],
                                        guard: vec![],
                                        resources: vec![suffix.clone()],
                                        effects: interface.effects.clone(),
                                        results: result.clone(),
                                    });
                                }
                                journal.call(&f.name, CallSummaryOutcome::Inductive, observation);
                            }
                            Route::Segment(path) => {
                                let interface = removal.as_ref()?;
                                let (prior, worlds) = descent
                                    .get_or_insert_with(|| (observation.clone(), Vec::new()));
                                if *prior != observation {
                                    return None;
                                }
                                // Bind this actual continuation, not an arbitrary
                                // route returning the same kind of owner.
                                let detached = segment_traces.last()?.outcome()?;
                                for i in interface.plan.child_evidence(world, detached)? {
                                    let mut resources = vec![input.clone()];
                                    if detached {
                                        resources.push(substitution(
                                            &path.state,
                                            *result.first()?,
                                            parameter,
                                            true,
                                        )?);
                                    } else {
                                        resources.push(suffix.clone());
                                    }
                                    worlds.push(summary::audit::WorldInstantiation {
                                        alternative: 0,
                                        return_evidence: i,
                                        entry_links: vec![],
                                        exit_links: vec![],
                                        guard: vec![],
                                        resources,
                                        effects: interface.effects.clone(),
                                        results: result.clone(),
                                    });
                                }
                            }
                        }
                    }
                    _ => {
                        let t = transfer::transfer_instruction_with_loans_and_memory(
                            path.state(),
                            op,
                            memory,
                            config.relation_limits,
                            LoanTransferContext {
                                borrows: program.runtime().borrows,
                                function: f.id,
                                limits: config.loan_limits(),
                            },
                        )
                        .ok()?;
                        if t.states.len() != 1 {
                            return None;
                        }
                        append_queries(
                            program,
                            &sources,
                            id,
                            op.source_span,
                            location,
                            case_ordinal,
                            None,
                            t.queries.clone(),
                            &mut queries,
                            config,
                        )
                        .ok()?;
                        for (ordinal, &o) in t.obligations().iter().enumerate() {
                            add(o)?;
                            if let Some(r) = crate::verifier::relation::capture(
                                VerifierFinding::runtime(program, location, op.source_span)?,
                                config,
                                case_ordinal,
                                ordinal,
                                &op.instruction,
                                memory,
                                path.state(),
                                t.states.first(),
                                o,
                            )
                            .ok()?
                            {
                                relations.push(r);
                            }
                        }
                        *path.state_mut() = t.states.into_iter().next()?;
                    }
                }
                if let Some(evidence) = (crate::verifier::provenance::Capture {
                    finding: VerifierFinding::runtime(program, location, op.source_span)?,
                    config,
                    case_ordinal,
                    outcome_ordinal: 0,
                    instruction: &op.instruction,
                    before: block[index].last()?,
                    after: path.state(),
                    obligations: &obligations[prior_checks..]
                        .iter()
                        .map(CfgObligation::obligation)
                        .collect::<Vec<_>>(),
                    query_count: queries.len() - prior_queries,
                    sources: &sources,
                })
                .record()
                {
                    weight = weight.checked_add(evidence.weight())?;
                    provenance.push(evidence);
                }
                if weight
                    .saturating_add(queries.len())
                    .saturating_add(relations.len())
                    > config.max_relation_evidence
                {
                    return None;
                }
                block[index + 1].push(path.state().clone());
            }
            let next = route.get(at + 1).copied();
            let span = b.terminator.source_span;
            let location = VirLocation::Terminator {
                function: f.id,
                block: id,
            };
            match &b.terminator.terminator {
                VirTerminator::Jump { target } if Some(target.block) == next => {
                    path.edge(target, blocks[&target.block])?
                }
                VirTerminator::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    let yes = Some(then_target.block) == next;
                    if matches!(path, Route::Graft(_)) {
                        use crate::verifier::AbstractBool::{False, True};
                        if path.state().value(*condition)
                            != Some(&AbstractValue::Bool(if yes { True } else { False }))
                        {
                            return None;
                        }
                    }
                    let target = if yes { then_target } else { else_target };
                    if then_target.block == else_target.block
                        || Some(target.block) != next
                        || !path.state_mut().narrow_bool_value(*condition, yes)
                    {
                        return None;
                    }
                    path.edge(target, blocks[&target.block])?;
                }
                VirTerminator::Return { values } if next.is_none() => {
                    if let Route::Segment(p) = &path {
                        p.observe_return(segment_traces.last_mut()?, values)?;
                    }
                    let exports = ReturnPredicateExports {
                        attached: path.export(values)?,
                        ..Default::default()
                    };
                    let t = transfer_return(
                        id,
                        path.state(),
                        values,
                        &exports,
                        &BTreeMap::new(),
                        abi,
                        memory,
                        span,
                    )
                    .ok()?;
                    if !t.successful || !t.obligations.iter().all(ResourceObligation::is_proven) {
                        return None;
                    }
                    let post = ResourceObligation::new(
                        ResourceObligationKind::PredicateInterfaceValid {
                            predicate,
                            ensures: true,
                        },
                        ObligationStatus::Proven,
                        span,
                    );
                    for o in t.obligations.into_iter().chain([post]) {
                        obligations.push(
                            cfg_obligation(program, id, CfgObligationOrigin::Return, location, o)
                                .ok()?,
                        );
                    }
                    returns.push(FunctionReturnState {
                        case_ordinal,
                        finding: VerifierFinding::runtime(program, location, span)?,
                        block: id,
                        source_span: span,
                        state: t.state,
                        observation_state: Some(path.state().clone()),
                        field_exports: BTreeMap::new(),
                        values: t.values,
                    });
                }
                _ => return None,
            }
        }
    }
    if graft
        .as_ref()
        .is_some_and(|p| !p.observed(&position_traces))
        || removal
            .as_ref()
            .is_some_and(|p| !p.plan.observed_selection(&segment_traces, abi, memory))
        || insertion
            .as_ref()
            .is_some_and(|p| !p.plan.observed_suffix(&segment_traces))
    {
        return None;
    }
    if removal.is_some() {
        let (mut observation, mut worlds) = descent?;
        worlds.sort_by_key(|w| w.return_evidence);
        observation.worlds = worlds;
        journal.call(&f.name, CallSummaryOutcome::Inductive, observation);
    }
    if events.borrow().incomplete || states.len() != blocks.len() || returns.len() != count {
        return None;
    }
    let mut analyzed = BTreeMap::new();
    for (id, steps) in states {
        let mut snapshots = steps.into_iter().map(|cases| {
            // A constructor path has already fixed the ordinal of each return.
            // In particular, distinct occupancies can share a block and guard.
            if drain.is_none() {
                return ConditionalResourceState::routes(cases, config.guarded_limits());
            }
            ConditionalResourceState::from_cases(
                cases,
                BTreeSet::new(),
                config.guarded_limits(),
                GuardedReduction::PreserveGuards,
            )
            .ok()
            .filter(ConditionalResourceState::is_precise)
        });
        let entry = snapshots.next()??;
        let instructions = snapshots.collect::<Option<Vec<_>>>()?;
        let exit = instructions.last().unwrap_or(&entry).clone();
        analyzed.insert(
            id,
            CfgBlockAnalysis {
                entry_state: entry.collapsed(),
                instruction_states: instructions
                    .iter()
                    .map(ConditionalResourceState::collapsed)
                    .collect(),
                exit_state: exit.collapsed(),
                entry_conditional_state: entry,
                instruction_conditional_states: instructions,
                split_calls: BTreeMap::new(),
                exit_conditional_state: exit,
                loop_block: false,
            },
        );
    }
    Some(FunctionCfgAnalysis {
        pool: None,
        graft,
        insertion,
        segment_traces,
        position_traces,
        drain,
        extraction: removal,
        closure_audited: false,
        loop_candidate_attempts: vec![],
        summary_events: events.into_inner(),
        summary_pending: vec![],
        provenance_evidence: provenance,
        function: f.id,
        function_entry_state: entry.clone(),
        blocks: analyzed,
        obligations,
        relation_evidence: relations,
        relation_queries: queries,
        returns,
        loop_blocks: BTreeSet::new(),
        widened_blocks: BTreeSet::new(),
        refined_blocks: BTreeSet::new(),
        guarded_precision_losses: BTreeMap::new(),
        refinement_passes: 0,
        refinement_block_visits: 0,
        block_visits: visits,
    })
}

// A strict recursive call transfers one direct owner. Formal substitutions
// refer to its physical pointer slot, not to a proof-local allocation id.
pub(super) fn recursive_owner(abi: &crate::VirAbiSignature) -> Option<[usize; 2]> {
    let mut owners = abi
        .parameters()
        .iter()
        .filter(|b| b.interface().transfer == crate::VirInterfaceTransfer::Move);
    let &[pointer, permission] = owners.next()?.parameter_slots() else {
        return None;
    };
    (owners.next().is_none() && pointer != permission)
        .then_some([pointer as usize, permission as usize])
}

pub(super) fn substitution(
    state: &ResourceState,
    v: AbstractValue,
    parameter: usize,
    child: bool,
) -> Option<summary::audit::ResourceSubstitution> {
    let AbstractValue::Pointer(p) = v else {
        return None;
    };
    let AbstractProvenance::Known(allocation) = p.provenance() else {
        return None;
    };
    if p.offset_bytes().exact_value() != Some(0) {
        return None;
    }
    Some(summary::audit::ResourceSubstitution {
        formal: if child {
            summary::ResourceName::InductiveChild { parameter }
        } else {
            summary::ResourceName::Input {
                parameter,
                payload_offsets: vec![],
            }
        },
        allocation,
        base: 0,
        size: state.allocation(allocation)?.size_bytes(),
    })
}

//! One parametric pool cut. Enumerate the acyclic routes between cuts, not
//! loop iterations. Only a proven incoming package can discharge a backedge;
//! every return must account for the whole suffix. No join by union of IDs.
use super::*;
use crate::predicate_logic::LogicBudget;
use crate::verifier::{
    PredicateBinding,
    owner_sets::symbolic::{
        Incoming, PoolEvent, PoolProof, Record,
        induction::{Frame, Schema},
    },
    summary, transfer,
};
use VirInstruction as I;
mod call;

pub(super) struct Iteration<'a> {
    frame: Frame,
    schema: Schema,
    proof: &'a mut PoolProof,
    budget: &'a mut LogicBudget,
}
impl Iteration<'_> {
    fn record(&mut self, location: VirLocation, case: usize, event: PoolEvent) -> Option<()> {
        self.budget.charge(1).ok()?;
        self.proof.events.push(Record {
            location,
            case,
            event,
        });
        Some(())
    }
    pub(super) fn apply(
        &mut self,
        cx: &BlockEvaluationContext<'_, '_>,
        block: &VirBasicBlock,
        index: usize,
        case: usize,
        instance_site: u64,
        state: &ResourceState,
    ) -> Option<Option<transfer::ConditionalInstructionTransfer>> {
        let op = &block.instructions[index];
        let location = VirLocation::Instruction {
            function: cx.function.id,
            block: block.id,
            ordinal: index as u64,
        };
        let mut next = state.clone();
        let memory = cx.program.runtime().memory;
        let (event, obligations) = match &op.instruction {
            I::PermissionAttach { parent, .. } | I::PermissionDetach { parent, .. } => {
                let event = self.frame.transport(
                    &mut next,
                    memory,
                    self.schema,
                    &op.instruction,
                    self.budget,
                )?;
                (
                    event,
                    vec![ResourceObligation::new(
                        ResourceObligationKind::PredicateCarrierMovable {
                            permission: *parent,
                        },
                        ObligationStatus::Proven,
                        op.source_span,
                    )],
                )
            }
            I::Call { .. } => self.call(cx, op, location, case, instance_site, &mut next)?,
            _ => {
                self.frame.ordinary(state, self.schema, &op.instruction)?;
                return Some(None);
            }
        };
        self.record(location, case, event)?;
        Some(Some(transfer::ConditionalInstructionTransfer {
            exits: Vec::new(),
            states: vec![next],
            queries: Some(Vec::new()),
            obligations,
        }))
    }
}

fn failure(block: VirBlockId, reason: &'static str) -> CfgAnalysisError {
    CfgAnalysisError::ClosureAuditFailed { block, reason }
}

pub(super) fn analyze(
    program: &ResolvedVirUnit<'_>,
    function: &VirFunction,
    contracts: &InstantiatedContracts,
    config: CfgAnalysisConfig,
    registry: &summary::SummaryRegistry,
    supplied: &ResourceState,
    header: VirBlockId,
) -> Result<FunctionCfgAnalysis, CfgAnalysisError> {
    let blocks: BTreeMap<_, _> = function.blocks.iter().map(|b| (b.id, b)).collect();
    let loops = find_loop_blocks(&blocks);
    if !loops.contains(&header)
        || loops.contains(&function.entry)
        || !supplied.allocations().is_empty()
        || contracts
            .get(function.contract)
            .is_none_or(|c| c.has_explicit_contract())
    {
        return Err(failure(header, "unsupported pool boundary"));
    }
    let entry = initialize_entry_state(function, supplied)?;
    let sites = assign_instruction_sites(&blocks)?;
    let sources = crate::verifier::relation::audit::SourceIndex::new(program, function);
    let run = || {
        let journal = std::cell::RefCell::new(summary::EffectJournal::default());
        let context = BlockEvaluationContext {
            function_entry: &entry,
            loop_blocks: &loops,
            scalar_anchors: &[],
            summary_context: summary::SummaryTransferContext {
                site: None,
                case_ordinal: 0,
                audit_limit: config.max_summary_evidence,
                registry: Some(registry),
                journal: &journal,
                limit: config.max_relation_evidence,
            },
            relation_sources: &sources,
            program,
            function,
            blocks: &blocks,
            contracts: Some(contracts),
            instruction_sites: &sites,
            loan_limits: config.loan_limits(),
            config,
        };
        walk(context, header)
    };
    let mut candidate = run()?;
    let cost = candidate
        .pool
        .as_ref()
        .ok_or_else(|| failure(header, "missing pool proof"))?
        .logic_steps as u64;
    if cost > config.max_closure_audit_steps {
        return Err(CfgAnalysisError::ClosureAuditBudgetExceeded {
            limit: config.max_closure_audit_steps,
        });
    }
    if candidate != run()? {
        return Err(failure(header, "pool routes changed during closure audit"));
    }
    candidate.closure_audited = true;
    Ok(candidate)
}

fn walk(
    cx: BlockEvaluationContext<'_, '_>,
    header: VirBlockId,
) -> Result<FunctionCfgAnalysis, CfgAnalysisError> {
    crate::verifier::work::count(|w| w.cfg_attempts = w.cfg_attempts.saturating_add(1));
    let mut budget = LogicBudget::default();
    let start = budget.remaining();
    let f = cx.function;
    let unit = cx.program.as_unit();
    let config = cx.config;
    let callee = f
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|op| match &op.instruction {
            I::Call { target, .. } => cx.program.runtime().call_target_id(target),
            _ => None,
        })
        .ok_or(CfgAnalysisError::ContractInstantiation)?;
    let predicate = unit
        .specs
        .predicate_interfaces()
        .iter()
        .find(|i| i.function == callee)
        .ok_or(CfgAnalysisError::ContractInstantiation)?
        .predicate;
    let schema = Schema::new(unit, predicate, &mut budget)
        .ok_or_else(|| failure(header, "unsupported pool representation"))?;
    let params = &cx
        .blocks
        .get(&header)
        .ok_or(CfgAnalysisError::MissingBlock(header))?
        .parameters;
    let mut proof = PoolProof {
        header,
        predicate,
        routes: BTreeMap::new(),
        events: vec![],
        logic_steps: 0,
    };
    let mut obligations = vec![];
    let mut relations = vec![];
    let mut queries = vec![];
    let mut provenance = vec![];
    let mut weight = 0usize;
    let mut returns = vec![];
    let mut visits = 0u64;
    let mut states = BTreeMap::new();
    let mut losses = BTreeMap::<_, BTreeSet<_>>::new();
    let mut pending = vec![(
        f.entry,
        cx.function_entry.clone(),
        Frame::default(),
        None,
        None,
    )];
    let mut root = None;
    let mut backs = BTreeSet::new();
    while let Some((id, mut state, frame, opening, incoming)) = pending.pop() {
        crate::verifier::work::count(|w| w.block_visits = w.block_visits.saturating_add(1));
        visits += 1;
        if visits > config.max_block_visits {
            return Err(CfgAnalysisError::BlockVisitLimitExceeded {
                limit: config.max_block_visits,
            });
        }
        let block = *cx
            .blocks
            .get(&id)
            .ok_or(CfgAnalysisError::MissingBlock(id))?;
        let exhausted = || failure(id, "pool proof budget exhausted");
        budget
            .charge(block.instructions.len() + 1)
            .map_err(|_| exhausted())?;
        let mut path = Iteration {
            frame,
            schema,
            proof: &mut proof,
            budget: &mut budget,
        };
        let snapshots = states
            .entry(id)
            .or_insert_with(|| vec![vec![]; block.instructions.len() + 1]);
        let case = snapshots[0].len();
        if case >= config.max_guarded_cases_per_block
            || path.proof.routes.insert((id, case), incoming).is_some()
        {
            return Err(failure(id, "pool route limit or duplicate case"));
        }
        if let Some(event) = opening {
            path.record(
                VirLocation::BlockEntry {
                    function: f.id,
                    block: id,
                },
                case,
                event,
            )
            .ok_or_else(exhausted)?;
        }
        for (step, snapshot) in snapshots.iter_mut().enumerate() {
            snapshot.push(state.clone());
            let result =
                evaluate_block_step(&cx, block, &state, case, step, Some(&mut path), |_| {})?;
            if !result
                .obligations
                .iter()
                .all(|o| o.obligation().is_proven())
            {
                return Err(failure(id, "unproved instruction or edge on a pool route"));
            }
            for p in &result.provenance_evidence {
                weight = weight.checked_add(p.weight()).ok_or_else(exhausted)?;
            }
            provenance.extend(result.provenance_evidence);
            obligations.extend(result.obligations);
            relations.extend(result.relation_evidence);
            queries.extend(result.relation_queries);
            if weight
                .saturating_add(queries.len())
                .saturating_add(relations.len())
                > config.max_relation_evidence
            {
                return Err(CfgAnalysisError::RelationEvidenceBudgetExceeded {
                    block: id,
                    limit: config.max_relation_evidence,
                });
            }
            if let Some(op) = block.instructions.get(step) {
                let [next]: [ResourceState; 1] = result
                    .outcomes
                    .try_into()
                    .map_err(|_| failure(id, "expected one pool instruction outcome"))?;
                state = next;
                if let Some(event) = path
                    .frame
                    .observe(&state, cx.program.runtime().memory, schema, &op.instruction)
                    .ok_or_else(|| failure(id, "pool allocation or release mismatch"))?
                {
                    path.record(
                        VirLocation::Instruction {
                            function: f.id,
                            block: id,
                            ordinal: step as u64,
                        },
                        case,
                        event,
                    )
                    .ok_or_else(exhausted)?;
                }
                continue;
            }
            let location = VirLocation::Terminator {
                function: f.id,
                block: id,
            };
            if let Some(ret) = result.returned {
                if !path.frame.empty()
                    || state.allocations().values().any(|a| {
                        a.liveness() != crate::verifier::LivenessState::Dead
                            || a.ownership() != crate::verifier::OwnershipState::Unowned
                    })
                {
                    return Err(failure(id, "outstanding pool or owner at return"));
                }
                path.record(location, case, PoolEvent::Return)
                    .ok_or_else(exhausted)?;
                returns.push(ret);
            } else if result.successors.is_empty() {
                return Err(failure(id, "pool route has no successor"));
            }
            for edge in result.successors {
                let source = Some(Incoming {
                    block: id,
                    case,
                    arm: edge.edge_ordinal,
                });
                if edge.guard_projection_lost {
                    losses
                        .entry(edge.block)
                        .or_default()
                        .insert(GuardedStatePrecisionLoss::GuardProjection);
                }
                if edge.block != header {
                    pending.push((edge.block, edge.state, path.frame.clone(), None, source));
                    continue;
                }
                if !matches!(block.terminator.terminator, VirTerminator::Jump { .. }) {
                    return Err(failure(id, "pool cut requires a jump"));
                }
                let cut = || failure(id, "pool invariant not restored on this edge");
                let (binding, mut order) = path
                    .frame
                    .cut(
                        &edge.state,
                        cx.program.runtime().memory,
                        schema,
                        params,
                        path.budget,
                    )
                    .ok_or_else(cut)?;
                let event = if id == f.entry {
                    if root.replace(binding).is_some() || !order.is_empty() {
                        return Err(cut());
                    }
                    for nonempty in [true, false] {
                        let (frame, seed, opening) =
                            Frame::arbitrary(&edge.state, params, binding, schema, nonempty)
                                .ok_or_else(cut)?;
                        pending.push((header, seed, frame, Some(opening), source));
                    }
                    PoolEvent::Entry { root: binding }
                } else {
                    if root != Some(binding) {
                        return Err(cut());
                    }
                    backs.insert(id);
                    let tail = order.pop().ok_or_else(cut)?;
                    PoolEvent::Back {
                        root: binding,
                        prefix: order,
                        tail,
                    }
                };
                path.record(location, case, event).ok_or_else(exhausted)?;
                obligations.push(cfg_obligation(
                    cx.program,
                    id,
                    CfgObligationOrigin::Jump { target: header },
                    location,
                    ResourceObligation::new(
                        ResourceObligationKind::PredicateInterfaceValid {
                            predicate,
                            ensures: true,
                        },
                        ObligationStatus::Proven,
                        block.terminator.source_span,
                    ),
                )?);
            }
            break;
        }
    }
    let missed_back = f.blocks.iter().any(|b| {
        b.id != f.entry && !backs.contains(&b.id)
            && matches!(&b.terminator.terminator, VirTerminator::Jump { target } if target.block == header)
    });
    if returns.is_empty() || states.len() != cx.blocks.len() || backs.is_empty() || missed_back {
        return Err(failure(header, "missing pool block, backedge or exit"));
    }
    let mut blocks = BTreeMap::new();
    for (id, snapshots) in states {
        let mut states = snapshots
            .into_iter()
            .map(|cases| ConditionalResourceState::routes(cases, config.guarded_limits()));
        let lost = || failure(id, "incomplete guarded pool routes");
        let entry = states.next().flatten().ok_or_else(lost)?;
        let instructions = states.collect::<Option<Vec<_>>>().ok_or_else(lost)?;
        let exit = instructions.last().unwrap_or(&entry).clone();
        blocks.insert(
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
                loop_block: cx.loop_blocks.contains(&id),
            },
        );
    }
    let journal = cx.summary_context.journal.borrow();
    if journal.incomplete
        || journal.audit_overflow
        || proof.weight().saturating_add(journal.audit_weight) > config.max_summary_evidence
    {
        return Err(failure(header, "incomplete pool summary evidence"));
    }
    proof.logic_steps = start - budget.remaining();
    Ok(FunctionCfgAnalysis {
        pool: Some(Box::new(proof)),
        graft: None,
        insertion: None,
        segment_traces: vec![],
        position_traces: vec![],
        drain: None,
        extraction: None,
        closure_audited: false,
        loop_candidate_attempts: vec![],
        summary_events: journal.clone(),
        summary_pending: vec![],
        provenance_evidence: provenance,
        function: f.id,
        function_entry_state: cx.function_entry.clone(),
        blocks,
        obligations,
        relation_evidence: relations,
        relation_queries: queries,
        returns,
        loop_blocks: cx.loop_blocks.clone(),
        widened_blocks: BTreeSet::new(),
        refined_blocks: BTreeSet::new(),
        guarded_precision_losses: losses,
        refinement_passes: 0,
        refinement_block_visits: 0,
        block_visits: visits,
    })
}

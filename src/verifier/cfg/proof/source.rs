//! Recover obligations from the validated program and canonical transfer.
//! No candidate, rule references or caller-supplied state enter this walk.
use super::*;
use crate::{VirPredicateAction, VirPredicateActionKind as Action};
use std::{cell::RefCell, collections::VecDeque};

fn charge(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    spend(b, Stage::Goal, n)
}

pub(super) fn one(state: &ConditionalResourceState) -> Result<&ResourceState, E> {
    match state.cases() {
        [s] if state.is_precise() && s.path_condition().is_reachable() => Ok(s),
        _ => Err(E::Unsupported),
    }
}

/// Only precise, non-joining, loop-free local paths in this first slice.
/// Even a statically dead arm is unsupported rather than silently omitted.
pub fn goal(
    v: &VerificationPreview,
    function: VirFunctionId,
    b: &mut LogicBudget,
) -> Result<Goal, E> {
    walk(v, function, b, None)
}

/// The linear fragment also consumes allocations and releases. Keep those
/// sites in execution order and never admit them in the scalar proof path.
pub(super) fn walk(
    v: &VerificationPreview,
    function: VirFunctionId,
    b: &mut LogicBudget,
    effects: Option<&mut Vec<Site>>,
) -> Result<Goal, E> {
    charge(b, 1)?;
    let report = v.verification().ok_or(E::Unchecked)?;
    let body = report.functions().get(&function).ok_or(E::Unsupported)?;
    if !v.is_checked()
        || !report.trust_report().entries().is_empty()
        || !body.is_verified()
        || !body.summary().audit_complete
        || body.summary().state != SummaryState::Closed
    {
        return Err(E::Unchecked);
    }
    let cfg = body.cfg();
    if !cfg.loop_blocks().is_empty()
        || cfg.pool.is_some()
        || cfg.extraction.is_some()
        || cfg.graft.is_some()
        || cfg.drain.is_some()
        || cfg.insertion.is_some()
    {
        return Err(E::Unsupported);
    }
    let program = v
        .validated_unit()
        .ok_or(E::Unchecked)?
        .resolve()
        .map_err(|_| E::Unchecked)?;
    let f = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::Unsupported)?;
    charge(b, f.blocks.len() + cfg.returns().len())?;
    let mut blocks = BTreeMap::new();
    for block in &f.blocks {
        charge(b, block.instructions.len())?;
        blocks.insert(block.id, block);
    }
    let mut actions = BTreeMap::new();
    for a in program.as_unit().specs.predicate_actions() {
        charge(b, 1)?;
        // A group of folds may be ONE atomic repartition. Don't represent
        // it as a sequence of independently available intermediate states.
        if a.location.function() == function
            && (effects.is_some() || actions.insert(a.location, a).is_some())
        {
            return Err(E::Unsupported);
        }
    }
    let config = v.config();
    let contracts = instantiate_contracts(&program).map_err(|_| E::Unsupported)?;
    let context = BlockEvaluationContext {
        function_entry: cfg.function_entry_state(),
        loop_blocks: cfg.loop_blocks(),
        scalar_anchors: &[],
        summary_context: summary::SummaryTransferContext {
            site: None,
            case_ordinal: 0,
            audit_limit: config.max_summary_evidence,
            registry: None,
            journal: &RefCell::new(summary::EffectJournal::default()),
            limit: config.max_relation_evidence,
        },
        relation_sources: &crate::verifier::relation::audit::SourceIndex::new(&program, f),
        program: &program,
        function: f,
        blocks: &blocks,
        contracts: Some(&contracts),
        instruction_sites: &assign_instruction_sites(&blocks).map_err(|_| E::Unsupported)?,
        loan_limits: config.loan_limits(),
        config,
    };
    let mut result = Goal {
        binding: Binding {
            summary: body.summary().binding.clone(),
            versions: CompilerVersions::CURRENT,
        },
        entry: f.entry,
        objectives: vec![],
        instructions: 0,
        exits: 0,
    };
    let mut pending = VecDeque::from([(f.entry, None)]);
    let mut reached = BTreeSet::from([f.entry]);
    let exits: BTreeMap<_, _> = cfg
        .returns()
        .iter()
        .enumerate()
        .map(|(i, r)| ((r.block(), r.case_ordinal()), i))
        .collect();
    let mut walk = Walk {
        cfg,
        context,
        actions,
        exits,
        result: &mut result,
        effects,
        b,
    };
    while let Some((id, incoming)) = pending.pop_front() {
        for edge in walk.block(id, incoming)? {
            let target = cfg.block(edge.block).ok_or(E::Unsupported)?;
            if edge.guard_projection_lost
                || !reached.insert(edge.block)
                || &edge.state != one(target.entry_conditional_state())?
            {
                return Err(E::Unsupported);
            }
            let source = Incoming {
                block: id,
                case: 0,
                arm: edge.edge_ordinal,
            };
            pending.push_back((edge.block, Some(source)));
        }
    }
    if !walk.actions.is_empty()
        || reached.len() != blocks.len()
        || result.exits == 0
        || result.exits != cfg.returns().len()
    {
        return Err(E::Unsupported);
    }
    Ok(result)
}

struct Walk<'a, 'unit> {
    cfg: &'a FunctionCfgAnalysis,
    context: BlockEvaluationContext<'a, 'unit>,
    actions: BTreeMap<VirLocation, &'a VirPredicateAction>,
    exits: BTreeMap<(VirBlockId, usize), usize>,
    result: &'a mut Goal,
    effects: Option<&'a mut Vec<Site>>,
    b: &'a mut LogicBudget,
}

impl Walk<'_, '_> {
    fn block(
        &mut self,
        id: VirBlockId,
        incoming: Option<Incoming>,
    ) -> Result<Vec<SuccessorState>, E> {
        let context = self.context;
        let f = context.function;
        let function = f.id;
        let block = context.blocks[&id];
        let retained = self.cfg.block(id).ok_or(E::Unsupported)?;
        let mut before = one(retained.entry_conditional_state())?;
        if (id == f.entry && before != context.function_entry)
            || retained.instruction_conditional_states().len() != block.instructions.len()
        {
            return Err(E::Unsupported);
        }
        let entry = Site {
            location: VirLocation::BlockEntry {
                function,
                block: id,
            },
            incoming,
            case: 0,
            instance: None,
            phase: Phase::Before,
        };
        self.action(entry)?;
        for (i, op) in block.instructions.iter().enumerate() {
            let location = VirLocation::Instruction {
                function,
                block: id,
                ordinal: i as u64,
            };
            let site = Site {
                location,
                instance: Some(context.instruction_sites[&(id, i)]),
                phase: Phase::Instruction,
                ..entry
            };
            // Never execute a call, structural adapter or unsupported resource
            // instruction as if it were a pure, unrecorded instruction.
            use VirInstruction as I;
            match op.instruction {
                I::Constant { .. }
                | I::FieldAddress { .. }
                | I::WordAdd { .. }
                | I::Compare { .. } => (),
                I::Initialize { .. } | I::Store { .. } | I::Write { .. } => {
                    if let Some(sites) = &mut self.effects {
                        sites.push(site);
                    }
                }
                I::Allocate { .. } | I::Free { .. } => {
                    self.effects.as_mut().ok_or(E::Unsupported)?.push(site);
                }
                _ => return Err(E::Unsupported),
            }
            let mut raw = None;
            let eval = evaluate_block_step(&context, block, before, 0, i, None, |event| {
                if let StepObservation::Instruction(pre, post) = event {
                    raw = Some(write(&op.instruction, site, pre, post));
                }
            })
            .map_err(|_| E::Transfer(location))?;
            let after = one(&retained.instruction_conditional_states()[i])?;
            if !eval.obligations.iter().all(|o| o.obligation().is_proven())
                || eval.outcomes.as_slice() != std::slice::from_ref(after)
            {
                return Err(E::Transfer(location));
            }
            if let Some(w) = raw.ok_or(E::Transfer(location))?? {
                self.push(site, Claim::Write(Box::new(w)))?;
            }
            self.result.instructions += 1;
            self.action(site)?;
            before = after;
        }
        if before != one(retained.exit_conditional_state())? {
            return Err(E::Unsupported);
        }
        self.terminator(block, entry, before)
    }

    fn terminator(
        &mut self,
        block: &VirBasicBlock,
        entry: Site,
        before: &ResourceState,
    ) -> Result<Vec<SuccessorState>, E> {
        let id = block.id;
        let location = VirLocation::Terminator {
            function: self.context.function.id,
            block: id,
        };
        let mut exported = None;
        let eval = evaluate_block_step(
            &self.context,
            block,
            before,
            0,
            block.instructions.len(),
            None,
            |event| {
                if let StepObservation::Return(e) = event {
                    exported = Some((e.loans.clone(), e.attached.clone(), e.payloads.clone()));
                }
            },
        )
        .map_err(|_| E::Transfer(location))?;
        if !eval.obligations.iter().all(|o| o.obligation().is_proven()) {
            return Err(E::Transfer(location));
        }
        let mut site = Site {
            location,
            phase: Phase::Control,
            ..entry
        };
        let claim = match &block.terminator.terminator {
            VirTerminator::Return { values } => {
                let index = *self.exits.get(&(id, 0)).ok_or(E::Unsupported)?;
                if eval.returned.as_ref() != Some(&self.cfg.returns()[index])
                    || !eval.successors.is_empty()
                {
                    return Err(E::Transfer(location));
                }
                site.phase = Phase::Exit(index);
                self.result.exits += 1;
                let (loans, attached, payloads) = exported.ok_or(E::Transfer(location))?;
                Claim::Return {
                    values: values.clone(),
                    loans,
                    attached,
                    payloads,
                }
            }
            VirTerminator::Jump { target } if eval.successors.len() == 1 => {
                Claim::Jump(target.block)
            }
            VirTerminator::Branch {
                condition,
                then_target,
                else_target,
            } if eval.successors.len() == 2 => Claim::Branch {
                condition: *condition,
                arms: [then_target.block, else_target.block],
            },
            _ => return Err(E::Unsupported),
        };
        if let Some(sites) = &mut self.effects {
            sites.push(site);
        }
        self.push(site, claim)?;
        Ok(eval.successors)
    }

    fn push(&mut self, site: Site, claim: Claim) -> Result<(), E> {
        charge(self.b, claim.weight())?;
        self.result.objectives.push(Objective { site, claim });
        Ok(())
    }

    fn action(&mut self, site: Site) -> Result<(), E> {
        if let Some(a) = self.actions.remove(&site.location) {
            let (open, holder, bindings) = match &a.kind {
                Action::Fold { holder, bindings } => (false, *holder, bindings),
                Action::Unfold { holder, bindings } => (true, *holder, bindings),
                _ => return Err(E::Unsupported),
            };
            let phase = if site.instance.is_some() {
                Phase::AfterAction(a.id)
            } else {
                Phase::EntryAction(a.id)
            };
            self.push(
                Site { phase, ..site },
                Claim::Predicate {
                    open,
                    predicate: a.predicate,
                    holder,
                    bindings: bindings.clone(),
                },
            )?;
        }
        Ok(())
    }
}

pub(super) fn write(
    op: &VirInstruction,
    site: Site,
    pre: &ResourceState,
    post: &ResourceState,
) -> Result<Option<Write>, E> {
    use VirInstruction as I;
    let (kind, pointer, value, ssa, access) = match *op {
        I::Initialize {
            pointer,
            value,
            permission,
            access,
        } => (WriteKind::Initialize, pointer, value, permission, access),
        I::Write {
            pointer,
            value,
            permission,
            access,
        } => (WriteKind::Write, pointer, value, permission, access),
        I::Store {
            pointer,
            value,
            permission,
            access,
        } => (WriteKind::Store, pointer, value, permission, access),
        _ => return Ok(None),
    };
    let (Some(AbstractValue::Pointer(p)), Some(AbstractValue::U64(n))) =
        (pre.value(pointer), pre.value(value))
    else {
        return Err(E::Unsupported);
    };
    let permission = resource_steps::token(
        pre,
        ssa,
        resource_steps::Site {
            world: 0,
            location: site.location,
        },
    )
    .map_err(|_| E::Transfer(site.location))?;
    if p.provenance() != AbstractProvenance::Known(permission.allocation)
        || p.memory_access() != Some(access)
        || permission.availability != PermissionAvailability::Available
        || pre.value(ssa) != post.value(ssa)
    {
        return Err(E::Transfer(site.location));
    }
    Ok(Some(Write {
        kind,
        pointer,
        value,
        access,
        offset: p.offset_bytes().exact_value().ok_or(E::Unsupported)?,
        word: n.exact_value().ok_or(E::Unsupported)?,
        permission,
    }))
}

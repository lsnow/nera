//! Ordinary, single-path SSA. Record from retained states except at action
//! boundaries, where the raw instruction snapshot is not retained. Checking
//! runs the production transfer from the original entry, never from a tape.
use super::*;
use std::cell::RefCell;
use summary::SummaryTransferContext;

fn singleton(state: &ConditionalResourceState) -> Result<&ResourceState, E> {
    match state.cases() {
        [s] if state.is_precise() && s.path_condition().is_reachable() => Ok(s),
        _ => Err(E::Unsupported),
    }
}

pub(super) fn walk(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
    cursor: &mut Cursor<'_>,
) -> Result<(), E> {
    let [block] = f.blocks.as_slice() else {
        return Err(E::Unsupported);
    };
    let VirTerminator::Return { values } = &block.terminator.terminator else {
        return Err(E::Unsupported);
    };
    let cfg = proof.cfg();
    let [exit] = cfg.returns() else {
        return Err(E::Unsupported);
    };
    if cfg.drain.is_some()
        || block
            .instructions
            .iter()
            .any(|op| matches!(op.instruction, I::Call { .. }))
    {
        return Err(E::Unsupported);
    }
    let retained = cfg.block(block.id).ok_or(E::Unsupported)?;
    let mut before = singleton(retained.entry_conditional_state())?;
    if before != cfg.function_entry_state() {
        return Err(E::Unsupported);
    }
    let actions = program
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == f.id)
        .collect::<Vec<_>>();
    let mut visited = 0;
    let mut emit_actions = |cursor: &mut Cursor<'_>, location| -> Result<(), E> {
        for a in actions.iter().filter(|a| a.location == location) {
            cursor.emit(
                Site { world: 0, location },
                Rule::Predicate {
                    action: a.id,
                    predicate: a.predicate,
                    kind: Box::new(a.kind.clone()),
                },
            )?;
            visited += 1;
        }
        Ok(())
    };
    let blocks = BTreeMap::from([(block.id, block)]);
    let journal = RefCell::new(summary::EffectJournal::default());
    let contracts = instantiate_contracts(program).map_err(|_| E::Unsupported)?;
    let context = BlockEvaluationContext {
        function_entry: before,
        loop_blocks: &BTreeSet::new(),
        scalar_anchors: &[],
        summary_context: SummaryTransferContext {
            site: None,
            case_ordinal: 0,
            audit_limit: config.max_summary_evidence,
            registry: None,
            journal: &journal,
            limit: config.max_relation_evidence,
        },
        relation_sources: &crate::verifier::relation::audit::SourceIndex::new(program, f),
        program,
        function: f,
        blocks: &blocks,
        contracts: Some(&contracts),
        instruction_sites: &assign_instruction_sites(&blocks).map_err(|_| E::Unsupported)?,
        loan_limits: config.loan_limits(),
        config,
    };
    emit_actions(
        cursor,
        VirLocation::BlockEntry {
            function: f.id,
            block: block.id,
        },
    )?;
    for i in 0..=block.instructions.len() {
        cursor.charge()?;
        let op = block.instructions.get(i);
        let location = if op.is_some() {
            VirLocation::Instruction {
                function: f.id,
                block: block.id,
                ordinal: i as u64,
            }
        } else {
            VirLocation::Terminator {
                function: f.id,
                block: block.id,
            }
        };
        let site = Site { world: 0, location };
        let after = retained
            .instruction_conditional_states()
            .get(i)
            .map(singleton)
            .transpose()?;
        let anchored = actions.iter().any(|a| {
            a.location == location
                || (i == 0 && matches!(a.location, VirLocation::BlockEntry { .. }))
        });
        if matches!(cursor.tape, Tape::Check(_)) || anchored || op.is_none() {
            // Before and after here are the actual raw instruction states,
            // not post-fold facts attributed to the preceding instruction.
            let mut recorded = None;
            let step = evaluate_block_step(&context, block, before, 0, i, None, |event| {
                recorded = Some(match (op, event) {
                    (Some(op), StepObservation::Instruction(raw_before, raw_after)) => {
                        cursor.instruction(site, &op.instruction, raw_before, raw_after, None)
                    }
                    (None, StepObservation::Return(exports)) => {
                        cursor.emit(site, Rule::exported(values, exports))
                    }
                    _ => Err(E::State(site)),
                });
            })
            .map_err(|_| E::Transfer(site))?;
            recorded.ok_or(E::State(site))??;
            if !step.obligations.iter().all(|o| o.obligation().is_proven()) {
                return Err(E::Transfer(site));
            }
            match (op, after, step.outcomes.as_slice(), step.returned.as_ref()) {
                (Some(_), Some(expected), [actual], None) if expected == actual => {}
                (None, None, [], Some(actual)) if actual == exit => {}
                _ => return Err(E::State(site)),
            }
        } else if let Some(op) = op {
            cursor.instruction(
                site,
                &op.instruction,
                before,
                after.ok_or(E::State(site))?,
                None,
            )?;
        }
        if op.is_some() {
            emit_actions(cursor, location)?;
            before = after.ok_or(E::State(site))?;
        }
    }
    if actions.len() != visited {
        return Err(E::Unsupported);
    }
    cursor.report.worlds += 1;
    Ok(())
}

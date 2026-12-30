//! Closed executable refinement, never a stronger public ABI. Proposals are
//! untrusted. Only a fresh callee-first replay with every edge applied may
//! replace the generic report. Failure retains the original diagnostics.
use super::*;
use crate::verifier::{
    VerifierFindingSite,
    summary::{self, SummaryState, links::Plan},
};
use crate::{VirFunction, VirInstruction, VirTerminator};
use std::collections::BTreeSet;

type Bodies = BTreeMap<VirFunctionId, FunctionVerification>;
type Functions<'a> = BTreeMap<&'a str, &'a VirFunction>;

pub(super) fn refine(
    program: &ResolvedVirUnit<'_>,
    contracts: &super::super::contract::InstantiatedContracts,
    config: CfgAnalysisConfig,
    unit: &std::sync::Arc<summary::BoundUnit>,
    generic: &Bodies,
) -> Option<Bodies> {
    let runtime = program.runtime();
    if !generic.iter().any(|(id, f)| {
        *id != runtime.entry
            && f.cfg.obligations().iter().any(|o| {
                matches!(
                    o.obligation().kind(),
                    ResourceObligationKind::CheckTrue { .. }
                ) && o.obligation().status() == ObligationStatus::Unknown
            })
    }) {
        return None;
    }
    // Never strengthen a declared interface, specialize an entry point, or
    // use recursive hypotheses to justify their own link requirements.
    let specs = &program.as_unit().specs;
    if !specs.predicate_interfaces().is_empty()
        || specs
            .clauses()
            .iter()
            .any(|c| matches!(c.origin, crate::VirSpecClauseOrigin::Explicit { .. }))
        || runtime.functions.iter().any(|f| {
            f.blocks.len() != 1
                || !matches!(
                    f.blocks[0].terminator.terminator,
                    VirTerminator::Return { .. }
                )
                || f.id == runtime.entry && !f.signature.parameters.is_empty()
        })
    {
        return None;
    }
    let order = summary::components(program);
    if order.iter().any(|c| c.recursive) {
        return None;
    }
    let functions: Functions = runtime
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut remaining = config.summary_limits.max_body_analyses;
    let mut previous = None;
    let mut plan = Plan::new();
    for _ in 0..config.summary_limits.max_iterations {
        remaining = remaining.checked_sub(functions.len())?;
        let proposed = propose(
            program,
            &functions,
            generic,
            previous.as_ref().unwrap_or(generic),
            config.max_summary_evidence,
        )?;
        if proposed.is_empty() || proposed == plan {
            return None;
        }
        crate::verifier::work::count(|w| w.link_rounds = w.link_rounds.saturating_add(1));
        plan = proposed;
        let mut registry = summary::SummaryRegistry::new(summary::SummaryBinding::new(
            unit.clone(),
            runtime.entry,
            config,
        ));
        registry.links = plan.clone();
        let mut replay = BTreeMap::new();
        for component in &order {
            let id = component.members[0];
            let function = runtime.functions.iter().find(|f| f.id == id)?;
            let mut result = analyze_one(program, id, contracts, config, &registry, unit).ok()?;
            registry.close(&function.name, &mut result.summary, &result.cfg);
            replay.insert(id, result);
        }
        if runtime
            .functions
            .iter()
            .all(|f| covered(f, &replay, &functions))
        {
            crate::verifier::work::count(|w| {
                w.accepted_rounds = w.accepted_rounds.saturating_add(1)
            });
            return Some(replay);
        }
        previous = Some(replay);
    }
    None
}

/// Read actual pre-call states, never the asserted expression. Intersect
/// proposals from resolved prefixes first. Only if no such use exists, try
/// the intersection from provisional prefixes. Neither set is evidence:
/// instantiation and `covered` still check all sites in the final replay.
fn propose(
    program: &ResolvedVirUnit<'_>,
    functions: &Functions<'_>,
    generic: &Bodies,
    bodies: &Bodies,
    mut remaining: usize,
) -> Option<Plan> {
    let runtime = program.runtime();
    let mut proposed = Plan::new();
    let mut provisional = Plan::new();
    let mut called = BTreeSet::new();
    for caller in runtime.functions {
        let cfg = &bodies[&caller.id].cfg;
        let block = &caller.blocks[0];
        let states = cfg.block(block.id)?.instruction_states().ok()?;
        // Do not intersect an actual owner with the opaque placeholder
        // produced after an unresolved call. A later use can depend on the
        // very summary being discovered (detach, then reinsert). Recompute
        // this frontier every round; it never filters publication checks.
        let frontier = bodies[&caller.id]
            .summary
            .call_uses
            .iter()
            .filter(|c| c.outcome != summary::CallSummaryOutcome::Applied)
            .filter_map(|c| match c.observation.finding?.site() {
                VerifierFindingSite::Runtime(VirLocation::Instruction { ordinal, .. }) => {
                    Some(ordinal)
                }
                _ => None,
            })
            .min();
        for (index, inst) in block.instructions.iter().enumerate() {
            let VirInstruction::Call {
                target, arguments, ..
            } = &inst.instruction
            else {
                continue;
            };
            let callee = functions.get(target.symbol.as_str())?;
            if callee.id == runtime.entry {
                return None;
            }
            called.insert(callee.id);
            let body = &generic[&callee.id].summary;
            if body.state == SummaryState::Closed {
                continue;
            }
            let state = if index == 0 {
                cfg.function_entry_state()
            } else {
                states.get(index - 1)?
            };
            remaining = remaining.checked_sub(1 + body.input_resources.len())?;
            let mut facts = summary::links::propose(
                state,
                runtime.memory,
                arguments,
                &body.input_resources,
                remaining,
            );
            remaining = remaining.checked_sub(facts.len())?;
            facts.sort();
            let candidates = if frontier.is_some_and(|first| first < index as u64) {
                &mut provisional
            } else {
                &mut proposed
            };
            candidates
                .entry(callee.id)
                .and_modify(|v| v.retain(|f| facts.binary_search(f).is_ok()))
                .or_insert(facts);
        }
    }
    for (id, facts) in provisional {
        proposed.entry(id).or_insert(facts);
    }
    proposed.retain(|_, v| !v.is_empty());
    // In a DAG, excluding calls to entry and requiring every other vertex
    // to have an incoming edge makes entry the sole root.
    (called.len() + 1 == functions.len()).then_some(proposed)
}

/// No opaque/contract fallback can pass for a checked edge. Require every
/// actual case and every static call site, including calls with no link uses.
fn covered(caller: &VirFunction, bodies: &Bodies, functions: &Functions<'_>) -> bool {
    let body = &bodies[&caller.id].summary;
    if body.state != SummaryState::Closed {
        return false;
    }
    let mut seen = BTreeSet::new();
    for call in &body.call_uses {
        let Some(VerifierFindingSite::Runtime(VirLocation::Instruction {
            function,
            block,
            ordinal,
        })) = call.observation.finding.map(|f| f.site())
        else {
            return false;
        };
        let Some(callee) = functions.get(call.symbol.as_str()) else {
            return false;
        };
        let dependency = &bodies[&callee.id].summary;
        if function != caller.id
            || block != caller.entry
            || call.outcome != summary::CallSummaryOutcome::Applied
            || call.observation.dependency.as_ref() != Some(&dependency.binding)
            || call.observation.worlds.is_empty()
            || !call
                .observation
                .worlds
                .iter()
                .all(|w| w.entry_links == dependency.link_requirements)
        {
            return false;
        }
        seen.insert((ordinal, call.symbol.as_str()));
    }
    caller.blocks[0]
        .instructions
        .iter()
        .enumerate()
        .all(|(i, inst)| {
            let VirInstruction::Call { target, .. } = &inst.instruction else {
                return true;
            };
            seen.remove(&(i as u64, target.symbol.as_str()))
        })
        && seen.is_empty()
}

//! Only a published structural dependency may prepare a physical candidate.
//! Its caller-facing world is reconstructed separately, before publication.
use super::*;
use crate::verifier::{PredicateError, summary::audit::MappingLoss};

pub(in crate::verifier::cfg) fn call(
    cx: &BlockEvaluationContext<'_, '_>,
    block: &VirBasicBlock,
    index: usize,
    case_ordinal: usize,
    instance_site: u64,
    state: &ResourceState,
) -> Option<transfer::ConditionalInstructionTransfer> {
    let op = &block.instructions[index];
    let I::Call {
        arguments,
        target,
        results,
    } = &op.instruction
    else {
        return None;
    };
    let program = cx.program;
    let id = program.runtime().call_target_id(target)?;
    if id == cx.function.id {
        return None;
    }
    // Absence of a published dependency is not absence of an obligation.
    // Without a registry (local replay), reserve the same sites but never
    // apply a structural world. Only ordinary calls return None here.
    let journal = cx.summary_context;
    let goal = match journal.registry {
        Some(registry) => registry.structural_goal(id)?,
        None => summary::structural::Goal::derive(
            program.as_unit(),
            program.runtime().functions.iter().find(|f| f.id == id)?,
        )?,
    };
    let span = op.source_span;
    let site = VirLocation::Instruction {
        function: cx.function.id,
        block: block.id,
        ordinal: index as u64,
    };
    let mut observation = CallObservation {
        finding: VerifierFinding::runtime(program, site, span),
        case_ordinal,
        instance_site,
        guard: state.path_condition().clone(),
        dependency: None,
        arguments: arguments
            .iter()
            .map(|&a| (a, state.value(a).copied()))
            .collect(),
        concatenation: None,
        mapping_loss: None,
        worlds: vec![],
    };
    let body = journal
        .registry
        .and_then(|r| r.structural_body(program, cx.config, target, id));
    let mut obligations = vec![ResourceObligation::new(
        ResourceObligationKind::CallContractAvailable {
            contract: target.contract,
        },
        if body.is_some() {
            ObligationStatus::Proven
        } else {
            ObligationStatus::Unknown
        },
        span,
    )];
    let mut outcome = CallSummaryOutcome::NotClosed;
    let mut states = Vec::new();
    let mut exits = Vec::new();
    if let (Some(body), Some(predicate)) = (body, goal.predicate) {
        observation.dependency = Some(body.binding.clone());
        outcome = CallSummaryOutcome::Preconditions;
        // Dispatch on the unique checked proof, never on an ABI shape.
        let prepared = match (&body.extraction, &body.insertion, &body.graft, &body.drain) {
            (Some(proof), None, None, None) => extraction::begin(
                state,
                program,
                site,
                arguments,
                proof,
                cx.config.max_guarded_cases_per_block,
            ),
            (None, Some(proof), None, None) => {
                extraction::insert(state, program, site, proof, &mut Default::default())
                    .map(|c| vec![c])
            }
            (None, None, Some(proof), None) => graft::apply(
                state,
                program,
                id,
                arguments,
                results,
                proof,
                &mut Default::default(),
            )
            .map(|c| vec![c]),
            (None, None, None, Some(proof)) => {
                drain::consume(state, arguments, results, proof, &mut Default::default())
                    .map(|c| vec![c])
            }
            _ => Err(extraction::ExtractionFailure::Profile),
        };
        let ok = prepared.as_ref().map(|_| ()).map_err(|e| {
            if matches!(e, extraction::ExtractionFailure::Budget) {
                PredicateError::Budget
            } else {
                PredicateError::PreconditionsNotEstablished
            }
        });
        obligations.push(ResourceObligation::predicate(
            ResourceObligationKind::PredicateInterfaceValid {
                predicate,
                ensures: false,
            },
            ok,
            span,
        ));
        if let Ok(calls) = prepared {
            let installed = (|| {
                let contract = cx.contracts?.get(target.contract)?;
                let inputs = summary::transition::covered_inputs(
                    body,
                    state,
                    arguments,
                    calls.iter().map(|c| &c.state),
                )?;
                let mut events = Vec::new();
                for (call, input) in calls.iter().zip(inputs) {
                    let (mapping, checks) =
                        contract::check_preconditions(&call.before, arguments, contract, cx.config);
                    for c in checks {
                        obligations.push(ResourceObligation::new(
                            ResourceObligationKind::CallContractPrecondition {
                                contract: target.contract,
                                clause: c.clause,
                                fact_origin: c.origin,
                            },
                            c.status,
                            span,
                        ));
                    }
                    let instance = summary::transition::substitute(
                        body,
                        &input,
                        &call.state,
                        arguments,
                        results,
                        call.evidence,
                    )?;
                    let values = &instance.world.results;
                    let post = if instance.indirect {
                        contract::check_mapped_postconditions(
                            &call.state,
                            values,
                            contract,
                            mapping,
                        )
                    } else {
                        contract::check_postconditions(&call.state, values, contract)
                    };
                    if !obligations.iter().all(ResourceObligation::is_proven)
                        || !post.iter().all(|c| c.status.is_proven())
                    {
                        return None;
                    }
                    observation.worlds.push(instance.world);
                    events.extend(instance.events);
                }
                // Publish nothing from a prefix if any cell failed.
                if observation
                    .weight()
                    .saturating_add(journal.journal.borrow().audit_weight)
                    > journal.audit_limit
                {
                    return None;
                }
                for e in events {
                    journal.record(e);
                }
                Some(())
            })();
            obligations.push(ResourceObligation::predicate(
                ResourceObligationKind::PredicateInterfaceValid {
                    predicate,
                    ensures: true,
                },
                installed.ok_or(PredicateError::UnprovedRepresentation),
                span,
            ));
            if installed.is_some() {
                outcome = CallSummaryOutcome::Applied;
                for call in calls {
                    exits.push(call.evidence);
                    states.push(call.state);
                }
            } else {
                outcome = CallSummaryOutcome::UnsupportedMapping;
                observation.worlds.clear();
            }
        }
        if outcome != CallSummaryOutcome::Applied {
            observation.mapping_loss = Some(MappingLoss::AbiOrResource);
        }
    }
    journal.call(&target.symbol, outcome, observation);
    Some(transfer::ConditionalInstructionTransfer {
        exits,
        states,
        obligations,
        queries: Some(vec![]),
    })
}

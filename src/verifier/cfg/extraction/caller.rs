//! Instantiate a *published* disposition on the actual sealed chain. Both
//! failure and absence of a summary forbid the ordinary owner-only fallback.
use super::*;
use crate::AbstractByteRange;
use crate::verifier::{
    PredicateError,
    summary::{
        EffectEvent, EffectKind, Knowledge, ResourceName, SummaryRange,
        audit::{MappingLoss, WorldInstantiation},
    },
};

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
    let callee = program.runtime().functions.iter().find(|f| f.id == id)?;
    if !crate::vir::inductive_interface::extraction_candidate(program.as_unit(), callee) {
        return None;
    }
    let span = op.source_span;
    let site = VirLocation::Instruction {
        function: cx.function.id,
        block: block.id,
        ordinal: index as u64,
    };
    let journal = cx.summary_context;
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
        .filter(|r| !r.is_inductive(&target.symbol))
        .and_then(|r| r.get(target))
        .filter(|s| summary::extraction::authorized(s));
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
    if let Some(body) = body {
        let interface = body.extraction.as_ref().unwrap();
        observation.dependency = Some(body.binding.clone());
        outcome = CallSummaryOutcome::Preconditions;
        let prepared = extraction::begin(state, program, site, arguments, interface);
        let ok = prepared.as_ref().map(|_| ()).map_err(|e| {
            if matches!(e, extraction::ExtractionFailure::Budget) {
                PredicateError::Budget
            } else {
                PredicateError::PreconditionsNotEstablished
            }
        });
        obligations.push(ResourceObligation::predicate(
            ResourceObligationKind::PredicateInterfaceValid {
                predicate: interface.predicate,
                ensures: false,
            },
            ok,
            span,
        ));
        if let Ok(call) = prepared {
            let installed = (|| {
                let contract = cx.contracts?.get(target.contract)?;
                let (_, checks) =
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
                let values = results
                    .iter()
                    .map(|r| call.state.value(r.id).copied())
                    .collect::<Option<Vec<_>>>()?;
                if !obligations.iter().all(ResourceObligation::is_proven)
                    || !contract::check_postconditions(&call.state, &values, contract)
                        .iter()
                        .all(|c| c.status.is_proven())
                {
                    return None;
                }
                let resources = call
                    .members
                    .iter()
                    .enumerate()
                    .map(|(i, &p)| substitution(state, AbstractValue::Pointer(p), i != 0))
                    .collect::<Option<Vec<_>>>()?;
                let mut events = Vec::new();
                for (footprint, kind) in [
                    (&body.effects.may_read, EffectKind::Read),
                    (&body.effects.may_write, EffectKind::Write),
                ] {
                    let Knowledge::Known(ranges) = footprint else {
                        return None;
                    };
                    for r in ranges {
                        let SummaryRange::Exact(range) = r.range else {
                            return None;
                        };
                        let pointers = match &r.resource {
                            ResourceName::Input {
                                parameter: 0,
                                payload_offsets,
                            } if payload_offsets.is_empty() => &call.members[..1],
                            ResourceName::InductiveChild { parameter: 0 } => &call.members[1..],
                            _ => return None,
                        };
                        for &p in pointers {
                            events.push(EffectEvent {
                                kind,
                                pointer: Some(p),
                                range: AbstractByteRange::Exact(range),
                            });
                        }
                    }
                }
                let world = WorldInstantiation {
                    alternative: 0,
                    return_evidence: call.evidence,
                    entry_links: vec![],
                    exit_links: vec![],
                    guard: vec![],
                    resources,
                    effects: body.effects.clone(),
                    results: values,
                };
                observation.worlds.push(world);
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
                    predicate: interface.predicate,
                    ensures: true,
                },
                installed.ok_or(PredicateError::UnprovedRepresentation),
                span,
            ));
            if installed.is_some() {
                outcome = CallSummaryOutcome::Applied;
                states.push(call.state);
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
        states,
        obligations,
        queries: Some(vec![]),
    })
}

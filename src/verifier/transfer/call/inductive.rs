//! Sealed-package calls use their own resource adapter. The generic
//! owner summary mapper must never rebuild hidden children from a root owner.
use super::*;
use crate::predicate_logic::LogicBudget;
use crate::verifier::PredicateError;
use crate::verifier::contract::{InstantiatedContract, inductive::Interface};
use crate::verifier::summary::audit::{
    CallObservation, MappingLoss, ResourceSubstitution, WorldInstantiation,
};
use crate::verifier::summary::{self, CallSummaryOutcome as Outcome, Knowledge};

impl TransferBuilder<'_> {
    pub(super) fn call_inductive(
        &mut self,
        results: &[VirValue],
        target: &VirCallTarget,
        arguments: &[VirValueId],
        contract: &InstantiatedContract,
        interface: &Interface,
    ) -> Result<(), TransferError> {
        if arguments.len() != target.signature.parameters.len()
            || results.len() != target.signature.results.len()
        {
            return Err(TransferError::InvalidValidatedCallShape {
                arguments: arguments.len(),
                parameters: target.signature.parameters.len(),
                results: results.len(),
                expected_results: target.signature.results.len(),
            });
        }
        let original = self.state.clone();
        let context = self.contract_context.unwrap();
        let closed = context
            .summary
            .and_then(|s| s.registry)
            .and_then(|r| r.get(target));
        let authorized = contract.signature() == &target.signature
            && closed.is_some_and(|s| summary::inductive::authorizes_call(s, interface))
            && context
                .summary
                .and_then(|s| s.registry)
                .is_some_and(|r| !r.is_inductive(&target.symbol));
        self.require(
            ResourceObligationKind::CallContractAvailable {
                contract: target.contract,
            },
            if authorized {
                ObligationStatus::Proven
            } else {
                ObligationStatus::Unknown
            },
        );
        let mut budget = LogicBudget::default();
        let premises = contract
            .helper_address_preconditions
            .iter()
            .try_for_each(|(a, b)| {
                match arguments
                    .get(*a as usize)
                    .and_then(|id| original.value(*id))
                    .zip(
                        arguments
                            .get(*b as usize)
                            .and_then(|id| original.value(*id)),
                    ) {
                    Some((AbstractValue::Pointer(a), AbstractValue::Pointer(b))) => {
                        match original.observed_address_equality(*a, *b) {
                            Some(true) => Ok(()),
                            Some(false) => Err(PredicateError::UnequalAddresses),
                            None => Err(PredicateError::UnprovedRepresentation),
                        }
                    }
                    _ => Err(PredicateError::InvalidBinding),
                }
            });
        let prepared =
            premises.and_then(|()| interface.prepare_call(&original, arguments, &mut budget));
        self.require_predicate(
            ResourceObligationKind::PredicateInterfaceValid {
                predicate: interface.predicate(),
                ensures: false,
            },
            prepared.as_ref().map(|_| ()).map_err(|e| *e),
        );
        let mut outcome = if authorized {
            Outcome::Preconditions
        } else {
            Outcome::NotClosed
        };
        let mut post = Err(if authorized {
            PredicateError::PreconditionsNotEstablished
        } else {
            PredicateError::CallNotClosed
        });
        let mut worlds = Vec::new();
        let mut concatenation = None;
        if let Ok(prepared) = prepared {
            let before = prepared.abi_view();
            let (_, checks) = check_preconditions(
                &before,
                arguments,
                contract,
                crate::CfgAnalysisConfig {
                    relation_limits: self.relation_limits,
                    max_region_pairs_per_instruction: self.relations.limit,
                    ..Default::default()
                },
            );
            for check in checks {
                self.require(
                    ResourceObligationKind::CallContractPrecondition {
                        contract: target.contract,
                        clause: check.clause,
                        fact_origin: check.origin,
                    },
                    check.status,
                );
            }
            if authorized && self.obligations.iter().all(|o| o.is_proven()) {
                let summary = closed.unwrap();
                let root = prepared.root();
                let forwarded = prepared.forwarded_owner();
                let witness = prepared.concatenation().cloned();
                let descendants = if interface.consumes_segment
                    || interface.branching()
                    || matches!(
                        root,
                        crate::verifier::AbstractAllocationId::SummaryInstance { .. }
                    ) {
                    prepared.attached_descendants()
                } else {
                    Vec::new()
                };
                let returned = if interface.consumes_segment {
                    prepared.consume_segment(&mut budget)
                } else if interface.consumes_head() {
                    interface
                        .entry_parameters(arguments)
                        .map_err(crate::verifier::inductive::InductiveCheckError::Resource)
                        .and_then(|parameters| {
                            if interface.returns_successor {
                                prepared.consume_returning_successor(
                                    parameters,
                                    results[0].id,
                                    &mut budget,
                                )
                            } else {
                                prepared.consume_head(parameters, &mut budget)
                            }
                        })
                } else if interface.is_borrowed() {
                    prepared.return_borrowed(results[1].id)
                } else {
                    prepared.return_unchanged(
                        crate::verifier::PredicateBinding {
                            pointer: results[0].id,
                            permission: results[1].id,
                        },
                        &mut budget,
                    )
                };
                match returned {
                    Ok(mut returned) => {
                        if interface.is_borrowed()
                            || interface.consumes_segment
                            || (interface.consumes_head() && !interface.returns_successor)
                        {
                            returned.define_value(
                                results[0].id,
                                AbstractValue::U64(
                                    summary::inductive::scalar_result(summary)
                                        .expect("authorized scalar return"),
                                ),
                            )?;
                        }
                        for result in results {
                            ensure_fact_type(&returned, result.id, result.ty)?;
                        }
                        let input = &summary.inductive.as_ref().unwrap().inputs[0];
                        let values = if interface.consumes_segment || interface.consumes_head() {
                            vec![*returned.value(results[0].id).unwrap()]
                        } else {
                            vec![
                                if interface.is_borrowed() {
                                    *returned.value(results[0].id).unwrap()
                                } else {
                                    *before.value(arguments[input.pointer]).unwrap()
                                },
                                *before.value(arguments[input.permission]).unwrap(),
                            ]
                        };
                        if let Knowledge::Known(alternatives) = &summary.normal_returns {
                            // A complete retirement has one checked physical post-state.
                            // Preserve its alternative scalar answers, not just their hull:
                            // they can choose different owners at a subsequent call. Never
                            // use an answer to infer which retirement occurred or skip one.
                            let split = summary::inductive::split_retirement(summary, values[0]);
                            for (alternative, body) in alternatives.iter().enumerate() {
                                for world in &body.worlds {
                                    let mut actual = values.clone();
                                    if split {
                                        let summary::SummaryValue::Word { interval, .. } =
                                            world.values[0].value
                                        else {
                                            return Err(TransferError::InvalidDerivedRange);
                                        };
                                        actual[0] = AbstractValue::U64(interval);
                                        let mut case = returned.clone();
                                        *case
                                            .value_mut(results[0].id)
                                            .ok_or(TransferError::InvalidDerivedRange)? = actual[0];
                                        self.cases.get_or_insert_with(Vec::new).push(case);
                                        self.exits.push(world.return_evidence);
                                    }
                                    worlds.push(WorldInstantiation {
                                        entry_links: Vec::new(),
                                        exit_links: Vec::new(),
                                        alternative,
                                        return_evidence: world.return_evidence,
                                        guard: body.guard.clone(),
                                        resources: std::iter::once(ResourceSubstitution {
                                            formal: summary::ResourceName::Input {
                                                parameter: input.pointer,
                                                payload_offsets: vec![],
                                            },
                                            allocation: root,
                                            base: 0,
                                            size: before.allocation(root).unwrap().size_bytes(),
                                        })
                                        .chain(descendants.iter().map(|&allocation| {
                                            ResourceSubstitution {
                                                formal: summary::ResourceName::InductiveChild {
                                                    parameter: input.pointer,
                                                },
                                                allocation,
                                                base: 0,
                                                size: before
                                                    .allocation(allocation)
                                                    .unwrap()
                                                    .size_bytes(),
                                            }
                                        }))
                                        .collect(),
                                        effects: world.effects.clone(),
                                        results: actual,
                                    });
                                }
                            }
                        }
                        if let (Some(root), Some(journal)) = (forwarded, context.summary) {
                            journal.forward_owner_effects(root, input.pointer, &summary.effects);
                        }
                        self.state = returned;
                        concatenation = witness;
                        outcome = Outcome::Applied;
                        post = Ok(());
                    }
                    Err(error) => {
                        outcome = Outcome::UnsupportedMapping;
                        post = Err(error.into());
                    }
                }
            }
        }
        self.require_predicate(
            ResourceObligationKind::PredicateInterfaceValid {
                predicate: interface.predicate(),
                ensures: true,
            },
            post,
        );
        if outcome != Outcome::Applied {
            // No lost package and no available substitute owner on rejection.
            self.state = original.clone();
            for result in results {
                let value = match unknown_value(result.ty) {
                    AbstractValue::Permission(p) => AbstractValue::Permission(
                        p.with_availability(crate::verifier::PermissionAvailability::Consumed),
                    ),
                    other => other,
                };
                self.define(*result, value)?;
            }
        }
        if let Some(summary_context) = context.summary {
            summary_context.call(
                &target.symbol,
                outcome,
                CallObservation {
                    concatenation,
                    finding: summary_context.site,
                    case_ordinal: summary_context.case_ordinal,
                    instance_site: context.call_site,
                    guard: original.path_condition().clone(),
                    dependency: closed.map(|s| s.binding.clone()),
                    arguments: arguments
                        .iter()
                        .map(|id| (*id, original.value(*id).copied()))
                        .collect(),
                    mapping_loss: (outcome == Outcome::UnsupportedMapping)
                        .then_some(MappingLoss::AbiOrResource),
                    worlds,
                },
            );
        }
        Ok(())
    }
}

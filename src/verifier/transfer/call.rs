//! The sole call transfer: contract application, ABI resource mapping and restoration.
//! No body traversal or interprocedural scheduling belongs in instruction transfer.
use super::{
    AbstractAllocation, AbstractAllocationId, AbstractByteRange, AbstractLoan, AbstractPermission,
    AbstractPointer, AbstractProvenance, AbstractValue, AccessPermission, BTreeMap, BTreeSet,
    ByteRange, ContractApplicationError, FreeCapability, GuaranteedAlignment,
    InitializationRequirement, InstantiatedContracts, LoanAccess, LoanActivity, MovePathState,
    ObligationStatus, PermissionAuthority, RelationComparison, RelationTerm, ResourceFailure,
    ResourceObligation, ResourceObligationKind, ResourcePayloadKey, ResourceState, TransferBuilder,
    TransferError, TypedResourcePayload, U64Interval, VirCallTarget, VirLoanKind, VirMemoryAccess,
    VirMemorySchema, VirPointerKind, VirRegionId, VirType, VirValue, VirValueId,
    abstract_value_type, active_object_mask, apply_postconditions, check_preconditions,
    combine_statuses, ensure_fact_type, exact_abstract_range, loan_authority_access_status,
    mark_permission_consumed, memory_access_status, movable_object_status,
    object_drop_payload_check, owned_resource_pointee, owner_authority_status,
    permission_availability_status, permission_fact, pointer_fact, subtract_intervals,
    unknown_value, word, word_expression,
};
use super::{AbstractBool, PathFact};
use crate::verifier::contract::{InstantiatedContract, ResourceInstantiation};
use crate::verifier::summary::Instantiation;
mod abi;
mod body;
mod entry;
mod inductive;
mod opaque;
mod payload;

pub(in crate::verifier) use entry::{
    AggregateEntryLoan, install_aggregate_abi_payloads, install_aggregate_parameter_payloads,
};
pub(in crate::verifier) use payload::{
    aggregate_abi_payload_status, aggregate_payload_check, reference_ssa_export_status,
};

#[cfg(test)]
mod aggregate_entry_tests;
#[cfg(test)]
mod projected_length_snapshot_tests;

/// Operands are immutable across all worlds. A contract is not a certificate.
#[derive(Clone, Copy)]
struct CallSite<'a> {
    target: &'a VirCallTarget,
    arguments: &'a [VirValueId],
    results: &'a [VirValue],
    contract: Option<&'a InstantiatedContract>,
}

impl CallSite<'_> {
    fn shape_error(self) -> TransferError {
        TransferError::InvalidValidatedCallShape {
            arguments: self.arguments.len(),
            parameters: self.target.signature.parameters.len(),
            results: self.results.len(),
            expected_results: self.target.signature.results.len(),
        }
    }
}

struct PredicateExports {
    arguments: BTreeSet<VirValueId>,
    payloads: BTreeSet<AbstractAllocationId>,
}

struct Preconditions {
    mapping: Option<ResourceInstantiation>,
    interface_available: bool,
}

#[derive(Default)]
struct AbiPlan {
    borrowed_permission_slots: BTreeSet<usize>,
    moved_permission_slots: BTreeSet<usize>,
    borrowed_authority_results: Vec<(crate::VirLoanId, VirValueId, Vec<u32>)>,
    transfers: Transfers,
}

/// A direct owner and an owner inside moved storage have distinct ABI paths.
/// Restorations are for the opaque fallback only, never a closed body world.
#[derive(Default)]
struct Transfers {
    direct: BTreeSet<AbstractAllocationId>,
    aggregate: BTreeSet<AbstractAllocationId>,
    values: BTreeMap<usize, AbstractValue>,
    words: BTreeMap<usize, crate::AffineExpression>,
}

enum BodyApplication {
    Worlds(Vec<Instantiation>),
    Fallback(Fallback),
}

#[derive(PartialEq, Eq)]
enum Fallback {
    TryContract,
    FreshInstanceFailure,
}

impl Transfers {
    fn retire_unpreserved(
        &self,
        state: &mut ResourceState,
        preserved: Option<&BTreeSet<AbstractAllocationId>>,
    ) {
        for id in self.direct.iter().chain(&self.aggregate) {
            if !preserved.is_some_and(|set| set.contains(id)) {
                state.transfer_opaque_instance(*id);
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::verifier) struct ContractTransferContext<'environment> {
    pub(in crate::verifier) contracts: &'environment InstantiatedContracts,
    pub(in crate::verifier) call_site: u64,
    /// Source unit of this Load, never inferred from a predicate declaration.
    pub(in crate::verifier) load_module: Option<u32>,
    pub(in crate::verifier) summary:
        Option<crate::verifier::summary::SummaryTransferContext<'environment>>,
}

impl TransferBuilder<'_> {
    pub(super) fn call(
        &mut self,
        results: &[VirValue],
        target: &VirCallTarget,
        arguments: &[VirValueId],
    ) -> Result<(), TransferError> {
        let prefixes = self.borrowed_call_prefix_frame(target, arguments);
        self.call_inner(results, target, arguments)?;
        if self.obligations.iter().all(|o| o.is_proven()) {
            Self::restore_borrowed_call_prefix_frame(&mut self.state, &prefixes);
            if let Some(cases) = &mut self.cases {
                for case in cases {
                    Self::restore_borrowed_call_prefix_frame(case, &prefixes);
                }
            }
        }
        Ok(())
    }

    fn call_inner(
        &mut self,
        results: &[VirValue],
        target: &VirCallTarget,
        arguments: &[VirValueId],
    ) -> Result<(), TransferError> {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::call();
        let contract = self
            .contract_context
            .and_then(|c| c.contracts.get(target.contract));
        if let Some(contract) = contract
            && let Some(interface) = &contract.inductive
        {
            return self.call_inductive(results, target, arguments, contract, interface);
        }
        let site = CallSite {
            results,
            target,
            arguments,
            contract,
        };
        self.check_call_boundary(site)?;
        let exports = self.export_call_predicates(site);
        // After predicate export, before physical permission consumption. Both
        // summary substitution and postcondition snapshots need this exact view.
        let before = self.state.clone();
        let pre = self.check_call_preconditions(site);
        let plan = self.plan_call_abi(site, &exports)?;
        let transfers = self.consume_call_inputs(site, plan)?;
        let applied = self.apply_call_summary(site, &before)?;
        if let Some(predicate) = contract.and_then(|c| c.factory) {
            let ready = self
                .contract_context
                .and_then(|c| c.summary)
                .and_then(|c| c.registry)
                .and_then(|r| r.get(target))
                .and_then(|s| s.factory.as_ref())
                .is_some_and(|factory| factory.predicate() == predicate);
            self.require(
                ResourceObligationKind::CallContractAvailable {
                    contract: target.contract,
                },
                if ready {
                    ObligationStatus::Proven
                } else {
                    ObligationStatus::Unknown
                },
            );
            let complete = ready && matches!(&applied,BodyApplication::Worlds(w) if w.len()==1);
            self.require_predicate(
                ResourceObligationKind::PredicateInterfaceValid {
                    predicate,
                    ensures: true,
                },
                if complete {
                    Ok(())
                } else {
                    Err(crate::verifier::PredicateError::UnprovedRepresentation)
                },
            );
            if complete && let BodyApplication::Worlds(mut worlds) = applied {
                // This no-input factory already installed and reserved the
                // whole result in the private substitution transaction.
                self.state = worlds.remove(0).state;
                for result in results {
                    ensure_fact_type(&self.state, result.id, result.ty)?;
                }
            } else {
                // There is no root-only fallback: it would lose a hidden debt.
                self.state = before;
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
            return Ok(());
        }
        match applied {
            BodyApplication::Worlds(worlds) => {
                self.install_call_worlds(site, &before, &transfers, worlds)
            }
            BodyApplication::Fallback(mode) => {
                self.finish_opaque_call(site, &before, pre, transfers, mode)
            }
        }
    }

    fn check_call_boundary(&mut self, site: CallSite<'_>) -> Result<(), TransferError> {
        let CallSite {
            target,
            arguments,
            results,
            ..
        } = site;
        let original = self.state.clone();
        // An indirect result contributes two physical arguments, but no
        // logical input. Its exact storage is checked again by substitution.
        let output_only = target.abi.as_ref().is_some_and(|abi| {
            abi.parameters().is_empty()
                && arguments.len() == 2
                && matches!(abi.results(), [out] if out.value().is_indirect_aggregate()
                    && out.parameter_slots()==[0,1] && out.result_slots()==[0])
        });
        let factory_frame = site.contract.is_some_and(|c| c.factory.is_some())
            && (arguments.is_empty() || output_only)
            && crate::verifier::inductive::boundary::caller::factory::check_frame(&original)
                .is_ok();
        for holder in original.inductive_predicate_holders() {
            self.require(
                ResourceObligationKind::PredicateBoundaryRestored {
                    holder: holder.0,
                    function_exit: false,
                },
                if factory_frame {
                    ObligationStatus::Proven
                } else {
                    ObligationStatus::Refuted
                },
            );
        }
        for (holder, instance) in original.predicate_instances() {
            self.require(
                ResourceObligationKind::PredicateBoundaryRestored {
                    holder: holder.0,
                    function_exit: false,
                },
                if instance.is_folded() {
                    ObligationStatus::Proven
                } else {
                    ObligationStatus::Refuted
                },
            );
        }
        if arguments.len() != target.signature.parameters.len()
            || results.len() != target.signature.results.len()
        {
            return Err(site.shape_error());
        }

        Ok(())
    }

    fn export_call_predicates(&mut self, site: CallSite<'_>) -> PredicateExports {
        let CallSite {
            arguments,
            contract,
            ..
        } = site;
        let mut predicate_arguments = BTreeSet::new();
        let mut predicate_payloads = BTreeSet::new();
        if let Some(contract) = contract {
            for interface in contract.predicates.iter().filter(|i| !i.metadata.ensures) {
                let exported = interface.export_call(&mut self.state, arguments);
                if exported.is_ok() {
                    predicate_payloads.extend(interface.projected_allocations(
                        &self.state,
                        arguments,
                        &[],
                    ));
                    for (_, slot) in &interface.metadata.bindings {
                        if let Some(argument) = arguments.get(*slot as usize) {
                            predicate_arguments.insert(*argument);
                        }
                    }
                }
                self.require_predicate(
                    ResourceObligationKind::PredicateInterfaceValid {
                        predicate: interface.metadata.predicate,
                        ensures: false,
                    },
                    exported,
                );
            }
        }
        PredicateExports {
            arguments: predicate_arguments,
            payloads: predicate_payloads,
        }
    }

    fn check_call_preconditions(&mut self, site: CallSite<'_>) -> Preconditions {
        let CallSite {
            arguments,
            target,
            contract,
            ..
        } = site;
        let contract_matches =
            contract.is_some_and(|contract| contract.signature() == &target.signature);
        // Declarations are not callable certificates. Only the private registry
        // supplies either a closed dependency or a scoped SCC hypothesis. Every
        // candidate call still checks requires; final replay checks the body.
        let interface_available = !contract.is_some_and(|c| c.has_explicit_contract())
            || self
                .contract_context
                .and_then(|c| c.summary)
                .and_then(|s| s.registry)
                .and_then(|r| r.get(target))
                .is_some();
        self.require(
            ResourceObligationKind::CallContractAvailable {
                contract: target.contract,
            },
            if contract_matches && interface_available {
                ObligationStatus::Proven
            } else if contract_matches {
                ObligationStatus::Unknown
            } else if contract.is_some() {
                ObligationStatus::Refuted
            } else {
                ObligationStatus::Unknown
            },
        );

        let instantiation = if contract_matches {
            let (mapping, checks) = check_preconditions(
                &self.state,
                arguments,
                contract.expect("matching contract exists"),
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
            Some(mapping)
        } else {
            None
        };

        Preconditions {
            mapping: instantiation,
            interface_available,
        }
    }
}

impl TransferBuilder<'_> {
    fn import_predicate_postconditions(
        &mut self,
        contract: &crate::verifier::contract::InstantiatedContract,
        results: &[VirValue],
        arguments: &[VirValueId],
        before: &ResourceState,
    ) {
        let ids = results.iter().map(|result| result.id).collect::<Vec<_>>();
        // Report every member in order, including those after a rejection.
        // Only the state is transactional; diagnosis survives a group rollback.
        let start = self.obligations.len();
        let committed = self.state.try_update(|next| {
            let mut result = Ok(());
            for interface in contract.predicates.iter().filter(|i| i.metadata.ensures) {
                let imported = interface.import_post(next, &ids, arguments, before);
                self.obligations.push(ResourceObligation::predicate(
                    ResourceObligationKind::PredicateInterfaceValid {
                        predicate: interface.metadata.predicate,
                        ensures: true,
                    },
                    imported,
                    self.source_span,
                ));
                result = result.and(imported);
            }
            result
        });
        debug_assert_eq!(
            committed.is_ok(),
            self.obligations[start..]
                .iter()
                .all(ResourceObligation::is_proven)
        );
    }

    fn require_borrow_projection_range(
        &mut self,
        abi: &crate::VirAbiSignature,
        arguments: &[VirValueId],
    ) -> Result<(), TransferError> {
        let Some(relation) = abi.borrow_result() else {
            return Ok(());
        };
        let Some((start, end)) = relation.projection.slice_bounds() else {
            return Ok(());
        };
        let source = abi
            .parameters()
            .get(relation.parameter as usize)
            .ok_or(TransferError::InvalidDerivedRange)?;
        let length = if let Some(length) = relation.projection.array_length() {
            RelationTerm::Constant(length)
        } else {
            let slot = *source
                .parameter_slots()
                .get(1)
                .ok_or(TransferError::InvalidDerivedRange)? as usize;
            word(
                *arguments
                    .get(slot)
                    .ok_or(TransferError::InvalidDerivedRange)?,
            )
        };
        let term = |bound| -> Result<RelationTerm, TransferError> {
            match bound {
                crate::BorrowSliceBound::ReturnedLength
                | crate::BorrowSliceBound::ReturnedOffset => {
                    Err(TransferError::InvalidDerivedRange)
                }
                crate::BorrowSliceBound::Constant(value) => Ok(RelationTerm::Constant(value)),
                crate::BorrowSliceBound::Parameter(parameter) => {
                    let binding = abi
                        .parameters()
                        .get(parameter as usize)
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let slot = *binding
                        .parameter_slots()
                        .first()
                        .ok_or(TransferError::InvalidDerivedRange)?
                        as usize;
                    Ok(word(
                        *arguments
                            .get(slot)
                            .ok_or(TransferError::InvalidDerivedRange)?,
                    ))
                }
                crate::BorrowSliceBound::SourceLength => Ok(length),
            }
        };
        let start = term(start)?;
        let end = term(end)?;
        self.require(
            ResourceObligationKind::BorrowProjectionRangeOrdered {
                source_parameter: relation.parameter,
            },
            self.compare_words(RelationComparison::LessOrEqual, start, end),
        );
        self.require(
            ResourceObligationKind::BorrowProjectionRangeWithinSource {
                source_parameter: relation.parameter,
            },
            self.compare_words(RelationComparison::LessOrEqual, end, length),
        );
        Ok(())
    }

    fn refine_projected_result_length(
        &mut self,
        abi: &crate::VirAbiSignature,
        arguments: &[VirValueId],
        results: &[VirValue],
    ) -> Result<(), TransferError> {
        let Some(relation) = abi.borrow_result() else {
            return Ok(());
        };
        let Some((start, end)) = relation.projection.slice_bounds() else {
            return Ok(());
        };
        let source = abi
            .parameters()
            .get(relation.parameter as usize)
            .ok_or(TransferError::InvalidDerivedRange)?;
        let interval = |bound| -> Result<U64Interval, TransferError> {
            if bound == crate::BorrowSliceBound::SourceLength
                && let Some(length) = relation.projection.array_length()
            {
                return Ok(U64Interval::exact(length));
            }
            let argument = match bound {
                crate::BorrowSliceBound::ReturnedLength
                | crate::BorrowSliceBound::ReturnedOffset => {
                    return Err(TransferError::InvalidDerivedRange);
                }
                crate::BorrowSliceBound::Constant(value) => {
                    return Ok(U64Interval::exact(value));
                }
                crate::BorrowSliceBound::Parameter(parameter) => {
                    let binding = abi
                        .parameters()
                        .get(parameter as usize)
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    *arguments
                        .get(
                            *binding
                                .parameter_slots()
                                .first()
                                .ok_or(TransferError::InvalidDerivedRange)?
                                as usize,
                        )
                        .ok_or(TransferError::InvalidDerivedRange)?
                }
                crate::BorrowSliceBound::SourceLength => *arguments
                    .get(
                        *source
                            .parameter_slots()
                            .get(1)
                            .ok_or(TransferError::InvalidDerivedRange)?
                            as usize,
                    )
                    .ok_or(TransferError::InvalidDerivedRange)?,
            };
            match self.state.value(argument) {
                Some(AbstractValue::U64(value)) => Ok(*value),
                _ => Err(TransferError::InvalidDerivedRange),
            }
        };
        let start = interval(start)?;
        let end = interval(end)?;
        let length = start
            .exact_value()
            .zip(end.exact_value())
            .and_then(|(start, end)| end.checked_sub(start))
            .map_or_else(|| subtract_intervals(end, start), U64Interval::exact);
        let result = abi
            .results()
            .get(relation.result as usize)
            .and_then(|binding| binding.result_slots().get(1))
            .and_then(|slot| results.get(*slot as usize))
            .ok_or(TransferError::InvalidDerivedRange)?;
        let Some(AbstractValue::U64(actual)) = self.state.value(result.id) else {
            return Err(TransferError::InvalidDerivedRange);
        };
        // A closed body already supplied this value and its historical ABI
        // source. The projection checks the same result; it is not a new
        // assignment and must neither widen it nor discard its identity.
        let length = actual
            .intersection(length)
            .ok_or(TransferError::InvalidDerivedRange)?;
        self.state.narrow_word_interval(result.id, length);
        Ok(())
    }
}

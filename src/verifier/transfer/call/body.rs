//! Closed-world substitution, audit recording and result installation.
use super::*;

impl TransferBuilder<'_> {
    pub(super) fn apply_call_summary(
        &mut self,
        site: CallSite<'_>,
        before: &ResourceState,
    ) -> Result<BodyApplication, TransferError> {
        let CallSite {
            target,
            results,
            arguments,
            ..
        } = site;
        let mut body_failure = false;
        let mut body_outcomes = None;
        if let Some(context) = self.contract_context
            && let Some(summary_context) = context.summary
        {
            use crate::verifier::summary::CallSummaryOutcome as Outcome;
            use crate::verifier::summary::audit::{CallObservation, MappingLoss};
            let mapping_loss = std::cell::Cell::new(Some(MappingLoss::AbiOrResource));
            let closed = summary_context.registry.and_then(|r| r.get(target));
            let outcome = if let Some(closed) = closed {
                if self.obligations.iter().all(|o| o.is_proven()) {
                    match crate::verifier::summary::instantiate(
                        closed,
                        crate::verifier::summary::CallInstantiation {
                            results,
                            loss: &mapping_loss,
                            before,
                            consumed: &self.state,
                            arguments,
                            memory: self.memory,
                            site: context.call_site,
                            target,
                            queries: &self.relations.queries,
                            limits: self.relation_limits,
                        },
                    ) {
                        Ok(Some(applied))
                            if applied.iter().all(|outcome| {
                                outcome.state.loans().values().all(|loan| {
                                    loan.authorities().len()
                                        <= self.loan_context.map_or(usize::MAX, |context| {
                                            context.limits.max_aliases_per_loan
                                        })
                                })
                            }) =>
                        {
                            for outcome in &applied {
                                for event in &outcome.events {
                                    summary_context.record(event.clone());
                                }
                            }
                            body_outcomes = Some(applied);
                            if summary_context
                                .registry
                                .is_some_and(|r| r.is_inductive(&target.symbol))
                            {
                                Outcome::Inductive
                            } else {
                                Outcome::Applied
                            }
                        }
                        Ok(None) | Ok(Some(_)) => Outcome::UnsupportedMapping,
                        Err(TransferError::StateDefinition(error)) => {
                            self.instance_failure(error)?;
                            body_failure = true;
                            Outcome::FreshInstanceFailure
                        }
                        Err(error) => return Err(error),
                    }
                } else {
                    Outcome::Preconditions
                }
            } else {
                Outcome::NotClosed
            };
            summary_context.call(
                &target.symbol,
                outcome,
                CallObservation {
                    concatenation: None,
                    finding: summary_context.site,
                    case_ordinal: summary_context.case_ordinal,
                    instance_site: context.call_site,
                    guard: before.path_condition().clone(),
                    dependency: closed.map(|s| s.binding.clone()),
                    arguments: arguments
                        .iter()
                        .map(|id| (*id, before.value(*id).copied()))
                        .collect(),
                    mapping_loss: if outcome == Outcome::UnsupportedMapping {
                        mapping_loss.get()
                    } else {
                        None
                    },
                    worlds: body_outcomes
                        .as_ref()
                        .map(|a| a.iter().map(|o| o.audit.clone()).collect())
                        .unwrap_or_default(),
                },
            );
        }
        Ok(match body_outcomes {
            Some(worlds) => BodyApplication::Worlds(worlds),
            None if body_failure => BodyApplication::Fallback(Fallback::FreshInstanceFailure),
            None => BodyApplication::Fallback(Fallback::TryContract),
        })
    }

    pub(super) fn install_call_worlds(
        &mut self,
        site: CallSite<'_>,
        before: &ResourceState,
        transfers: &Transfers,
        outcomes: Vec<Instantiation>,
    ) -> Result<(), TransferError> {
        let CallSite {
            target,
            results,
            arguments,
            contract,
        } = site;
        let conditional = outcomes.len() > 1;
        let mut cases = Vec::new();
        for outcome in outcomes {
            self.state = outcome.state;
            transfers.retire_unpreserved(&mut self.state, Some(&outcome.preserved));
            for (index, result) in results.iter().enumerate() {
                // Closed body worlds have checked interface exports. Do not
                // overwrite their pointer/length/domain with an identity
                // skeleton; that skeleton belongs only to the fallback.
                let value = outcome.values[index];
                self.define(*result, value)?;
                if let Some(expression) = outcome.expressions.get(&index) {
                    self.state.set_word_expression(result.id, *expression);
                }
                if let Some(origin) = outcome.origins.get(&index) {
                    self.state.set_word_origin(result.id, *origin);
                }
                if let Some(origin) = outcome.bool_origins.get(&index) {
                    self.state.set_bool_origin(result.id, *origin);
                }
                if conditional && let AbstractValue::Bool(value) = value {
                    match value {
                        super::AbstractBool::True => self
                            .state
                            .conjoin_path_fact(super::PathFact::boolean(result.id, true)),
                        super::AbstractBool::False => self
                            .state
                            .conjoin_path_fact(super::PathFact::boolean(result.id, false)),
                        super::AbstractBool::Unknown => {}
                    }
                }
            }
            if let Some(abi) = target.abi.as_ref() {
                self.refine_projected_result_length(abi, arguments, results)?;
            }
            for (index, result) in results.iter().enumerate() {
                if let AbstractValue::Permission(permission) = outcome.values[index]
                    && let PermissionAuthority::Loan(loan) = permission.authority()
                    && let Some(loan) = self.state.loan_mut(loan)
                {
                    loan.add_authority(result.id);
                }
            }
            self.restore_return_reborrow(site, before)?;
            if let Some(contract) = contract {
                self.import_predicate_postconditions(contract, results, arguments, before);
            }
            self.exits.push(outcome.exit);
            cases.push(self.state.clone());
        }
        self.cases = Some(cases);
        Ok(())
    }

    fn restore_return_reborrow(
        &mut self,
        site: CallSite<'_>,
        before: &ResourceState,
    ) -> Result<(), TransferError> {
        let CallSite {
            target,
            results,
            arguments,
            ..
        } = site;
        if let Some(abi) = target.abi.as_ref()
                    && abi.results().first().and_then(|b| b.result_slots().last())
                        .and_then(|slot| results.get(*slot as usize))
                        .and_then(|r| self.state.value(r.id)).is_some_and(|returned|
                            matches!(returned, AbstractValue::Permission(output) if abi.borrow_result_parameters().iter().any(|index|
                                abi.parameters()[*index].parameter_slots().last()
                                    .and_then(|slot| arguments.get(*slot as usize))
                                    .and_then(|id| before.value(*id)).is_some_and(|input|
                                        matches!(input, AbstractValue::Permission(input) if input.authority() == output.authority())))))
                    && ((!abi.borrow_result_alternatives().is_empty()
                        && abi.results()[0].interface().transfer
                            == crate::VirInterfaceTransfer::BorrowMutable)
                        || abi.borrow_result().is_some_and(|relation| {
                            relation.projection != crate::BorrowProjection::Whole
                        }))
                {
                    let slot = *abi.results()[0]
                        .result_slots()
                        .last()
                        .ok_or(TransferError::InvalidDerivedRange)?
                        as usize;
                    let result = results
                        .get(slot)
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let permission = permission_fact(&self.state, result.id)?;
                    let PermissionAuthority::Loan(parent_id) = permission.authority() else {
                        return Err(TransferError::InvalidDerivedRange);
                    };
                    let parent = self
                        .state
                        .loan(parent_id)
                        .cloned()
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let candidate = abi
                        .borrow_result_parameters()
                        .iter()
                        .position(|parameter| {
                            abi.parameters()[*parameter]
                                .parameter_slots()
                                .last()
                                .and_then(|slot| arguments.get(*slot as usize))
                                .and_then(|argument| self.state.value(*argument))
                                .is_some_and(|value| {
                                    matches!(
                                        value,
                                        AbstractValue::Permission(input)
                                            if input.authority()
                                                == PermissionAuthority::Loan(parent_id)
                                    )
                                })
                        })
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let candidate = u32::try_from(candidate)
                        .ok()
                        .filter(|candidate| *candidate < 4)
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    // The upper half of the verifier-only loan namespace is
                    // reserved for call-return reborrows. Four bounded source
                    // alternatives receive distinct instances at one SSA call
                    // result, so worlds selecting different parents remain
                    // joinable without conflating their child metadata.
                    let child_site = result
                        .id
                        .get()
                        .checked_mul(4)
                        .and_then(|site| site.checked_add(candidate))
                        .filter(|site| *site < (1 << 31))
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let child_id = crate::VirLoanId::new((1 << 31) | child_site);
                    let child_kind = if abi.results()[0].interface().transfer
                        == crate::VirInterfaceTransfer::BorrowMutable
                    {
                        VirLoanKind::Mutable
                    } else {
                        VirLoanKind::Shared
                    };
                    if let Some(parent) = self.state.loan_mut(parent_id) {
                        parent.remove_authority(result.id);
                        if child_kind == VirLoanKind::Mutable {
                            parent.set_activity(LoanActivity::Suspended);
                        }
                    }
                    // Keep the actual exported subview in the permission and
                    // footprint. Its offset and length may differ across
                    // return worlds of the very same call and parent.
                    let (start, end) = permission
                        .range()
                        .bounds()
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let envelope = ByteRange::new(start.interval().lower(), end.interval().upper())
                        .map_err(|_| TransferError::InvalidDerivedRange)?;
                    let pointer_slot = abi.results()[0].result_slots()[0] as usize;
                    let pointer = pointer_fact(&self.state, results[pointer_slot].id)?;
                    let access = pointer
                        .memory_access()
                        .ok_or(TransferError::InvalidDerivedRange)?;
                    let footprint = crate::verifier::MemoryFootprint {
                        provenance: permission.provenance(),
                        access,
                        stride_bytes: self
                            .memory
                            .layout(access.layout)
                            .ok_or(TransferError::InvalidDerivedRange)?
                            .size_bytes,
                        range: permission.range(),
                        envelope,
                    };
                    let mut child = AbstractLoan::new(
                        parent.provenance(),
                        envelope,
                        child_kind,
                        parent.region(),
                        Some(parent_id),
                        LoanActivity::Active,
                    )
                    .with_footprint(Some(footprint))
                    .with_authority(result.id);
                    if abi.borrow_result().is_some_and(|relation| {
                        matches!(relation.projection, crate::BorrowProjection::ArraySlice { .. })
                    }) {
                        child = child.with_slice_selection(parent.range())
                            .ok_or(TransferError::InvalidDerivedRange)?;
                    }
                    self.state.define_next_loan_instance(child_id, child)?;
                    *self
                        .state
                        .value_mut(result.id)
                        .ok_or(TransferError::InvalidDerivedRange)? = AbstractValue::Permission(
                        permission.with_authority(PermissionAuthority::Loan(child_id)),
                    );
                }
        Ok(())
    }
}

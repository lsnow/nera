//! Finite predicate ownership at checked owner ABI boundaries.
use super::*;
use crate::verifier::{PredicateBinding, PredicateDefinition, PredicateError, PredicateHolder};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Interface {
    pub definition: PredicateDefinition,
    pub helper_premise: Option<PredicateDefinition>,
    pub metadata: crate::VirPredicateInterface,
    pub projections: Vec<Option<(u64, crate::VirMemoryAccess)>>,
}

impl Interface {
    /// Resolve the declared interface itself. A helper premise, if any, is a
    /// separate call adapter and cannot replace the declared result seal.
    pub(in crate::verifier) fn resolve(
        unit: &crate::VirUnit,
        usage: &crate::VirPredicateInterface,
    ) -> Result<Self, ContractDefinitionError> {
        use ContractDefinitionError::{InvalidRange, MissingOrigin};
        let declaration = unit
            .specs
            .predicates()
            .get(usage.predicate.get() as usize)
            .ok_or(InvalidRange)?;
        let module = unit
            .source_map
            .source_span_for_origin(declaration.origin)
            .ok_or(MissingOrigin(declaration.origin))?
            .source
            .get();
        let definition = PredicateDefinition::from_vir(&unit.memory, declaration, module)
            .map_err(|_| MissingOrigin(declaration.origin))?;
        let abi = &unit
            .runtime
            .abis
            .function(usage.function)
            .ok_or(InvalidRange)?
            .signature;
        let projections = usage
            .bindings
            .iter()
            .zip(&usage.fields)
            .map(|(&(p, q), path)| {
                if path.is_empty() {
                    return Ok(None);
                }
                let binding = if usage.ensures {
                    abi.results().iter().find(|b| {
                        b.parameter_slots().first() == Some(&p) && b.result_slots() == [q]
                    })
                } else {
                    abi.parameters()
                        .iter()
                        .find(|b| b.parameter_slots() == [p, q])
                }
                .ok_or(InvalidRange)?;
                let crate::VirAbiValue::IndirectAggregate { access } = binding.value() else {
                    return Err(InvalidRange);
                };
                let (offset, access, _) =
                    crate::vir::predicate_owner_field(&unit.memory, *access, path)
                        .ok_or(InvalidRange)?;
                Ok(Some((offset, access)))
            })
            .collect::<Result<_, ContractDefinitionError>>()?;
        Ok(Self {
            definition,
            projections,
            metadata: usage.clone(),
            helper_premise: None,
        })
    }

    fn arguments(
        &self,
        values: &[VirValueId],
        results: &[VirValueId],
    ) -> Result<
        crate::predicate_logic::WitnessArguments<crate::VirMemoryAccess, VirValueId>,
        PredicateError,
    > {
        let args = &self.metadata.arguments;
        if !args.values.is_empty() {
            return Err(PredicateError::InvalidBinding);
        }
        Ok(crate::predicate_logic::WitnessArguments {
            values: vec![],
            arguments: args.arguments.clone(),
            inputs: args
                .inputs
                .iter()
                .map(|(ty, input)| {
                    if let crate::predicate_logic::WitnessInput::Memory {
                        base,
                        offset,
                        access,
                        time,
                    } = input
                    {
                        return Ok((
                            *ty,
                            crate::predicate_logic::WitnessInput::Memory {
                                base: *values
                                    .get(*base as usize)
                                    .ok_or(PredicateError::InvalidBinding)?,
                                offset: *offset,
                                access: *access,
                                time: *time,
                            },
                        ));
                    }
                    if let crate::predicate_logic::WitnessInput::ResultField {
                        base,
                        offset,
                        access,
                    } = input
                    {
                        if !self.metadata.ensures {
                            return Err(PredicateError::InvalidBinding);
                        }
                        return Ok((
                            *ty,
                            crate::predicate_logic::WitnessInput::ResultField {
                                base: *values
                                    .get(*base as usize)
                                    .ok_or(PredicateError::InvalidBinding)?,
                                offset: *offset,
                                access: *access,
                            },
                        ));
                    }
                    let (slot, values) = match input {
                        crate::predicate_logic::WitnessInput::Scalar(slot) => (slot, values),
                        crate::predicate_logic::WitnessInput::Result(slot)
                            if self.metadata.ensures =>
                        {
                            (slot, results)
                        }
                        _ => return Err(PredicateError::InvalidBinding),
                    };
                    Ok((
                        *ty,
                        crate::predicate_logic::WitnessInput::Scalar(
                            *values
                                .get(*slot as usize)
                                .ok_or(PredicateError::InvalidBinding)?,
                        ),
                    ))
                })
                .collect::<Result<_, _>>()?,
        })
    }
    fn bindings(
        &self,
        values: &[VirValueId],
        inputs: &[VirValueId],
    ) -> Result<Vec<PredicateBinding>, PredicateError> {
        self.metadata
            .bindings
            .iter()
            .zip(&self.projections)
            .map(|((p, q), projection)| {
                Ok(PredicateBinding {
                    pointer: *(if self.metadata.in_place
                        || (self.metadata.ensures && projection.is_some())
                    {
                        inputs
                    } else {
                        values
                    })
                    .get(*p as usize)
                    .ok_or(PredicateError::InvalidBinding)?,
                    permission: *values
                        .get(*q as usize)
                        .ok_or(PredicateError::InvalidBinding)?,
                })
            })
            .collect()
    }
    pub fn projected_allocations(
        &self,
        state: &ResourceState,
        values: &[VirValueId],
        inputs: &[VirValueId],
    ) -> Vec<AbstractAllocationId> {
        self.metadata
            .bindings
            .iter()
            .zip(&self.projections)
            .filter_map(|((p, _), projection)| {
                let (offset, access) = (*projection)?;
                let AbstractValue::Pointer(pointer) = state.value(
                    *(if self.metadata.ensures {
                        inputs
                    } else {
                        values
                    })
                    .get(*p as usize)?,
                )?
                else {
                    return None;
                };
                let AbstractProvenance::Known(storage) = pointer.provenance() else {
                    return None;
                };
                let key = super::super::ResourcePayloadKey::new(
                    pointer.offset_bytes().exact_value()?.checked_add(offset)?,
                    access,
                );
                let super::super::MovePathState::Available(payload) =
                    state.allocation(storage)?.resource_payload(key)
                else {
                    return None;
                };
                let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                    return None;
                };
                Some(id)
            })
            .collect()
    }

    /// A source candidate is usable only after independent VIR proof replay.
    /// The canonical export checks the concrete carrier, initialization and
    /// outstanding loans, and consumes exactly the selected closed instance.
    pub fn export_call(
        &self,
        state: &mut ResourceState,
        values: &[VirValueId],
    ) -> Result<(), PredicateError> {
        let Some(premise) = &self.helper_premise else {
            return self.export(state, values, &[]);
        };
        let mut adapter = self.clone();
        adapter.definition = premise.clone();
        adapter.helper_premise = None;
        adapter.export(state, values, &[])
    }

    pub fn export(
        &self,
        state: &mut ResourceState,
        values: &[VirValueId],
        inputs: &[VirValueId],
    ) -> Result<(), PredicateError> {
        // Storage projection stages all field and loan changes together.
        state.predicate_storage_interface_with_arguments(
            &self.definition,
            &self.bindings(values, inputs)?,
            &self.projections,
            None,
            &self.arguments(
                if self.metadata.ensures {
                    inputs
                } else {
                    values
                },
                if self.metadata.ensures { values } else { &[] },
            )?,
        )
    }
    pub fn export_post(
        &self,
        state: &mut ResourceState,
        results: &[VirValueId],
        inputs: &[VirValueId],
        abi: &crate::VirAbiSignature,
        entry: &ResourceState,
    ) -> Result<Vec<AbstractAllocationId>, PredicateError> {
        let mut buffers = std::collections::BTreeSet::new();
        for (&(p, q), projection) in self.metadata.bindings.iter().zip(&self.projections) {
            if projection.is_none() {
                continue;
            }
            let binding = abi
                .results()
                .iter()
                .find(|b| {
                    b.parameter_slots().first() == Some(&p)
                        && b.result_slots() == [q]
                        && b.value().is_indirect_aggregate()
                })
                .ok_or(PredicateError::InvalidBinding)?;
            let &[_, source] = binding.parameter_slots() else {
                return Err(PredicateError::InvalidBinding);
            };
            // Compare the real return SSA with the original storage token.
            // Only the pointer is read in the temporary entry view below.
            let token = inputs.get(source as usize).and_then(|id| entry.value(*id));
            if !matches!(token, Some(AbstractValue::Permission(_)))
                || token != results.get(q as usize).and_then(|id| state.value(*id))
            {
                return Err(PredicateError::MissingAuthority);
            }
            buffers.insert(p);
        }
        let mut payloads = Vec::new();
        state.with_predicate_post_snapshots(
            entry,
            inputs,
            &self.metadata.arguments,
            &buffers,
            |state, inputs, arguments| {
                let mut interface = self.clone();
                interface.metadata.arguments = arguments.clone();
                interface.export_post_with_inputs(state, results, inputs, abi)?;
                payloads = interface.projected_allocations(state, results, inputs);
                if payloads.len() != self.projections.iter().flatten().count() {
                    return Err(PredicateError::InvalidBinding);
                }
                Ok(())
            },
        )?;
        Ok(payloads)
    }

    fn export_post_with_inputs(
        &self,
        state: &mut ResourceState,
        results: &[VirValueId],
        inputs: &[VirValueId],
        abi: &crate::VirAbiSignature,
    ) -> Result<(), PredicateError> {
        if !self.metadata.in_place {
            return self.export(state, results, inputs);
        }
        let parameters = self
            .metadata
            .bindings
            .iter()
            .map(|(pointer, permission)| {
                let parameter = abi
                    .parameters()
                    .iter()
                    .position(|binding| {
                        binding.parameter_slots().first() == Some(pointer)
                            && binding.result_slots() == [*permission]
                    })
                    .ok_or(PredicateError::InvalidBinding)?;
                Ok((
                    crate::vir::interface_loan_id(parameter as u32),
                    *results
                        .get(*permission as usize)
                        .ok_or(PredicateError::InvalidBinding)?,
                ))
            })
            .collect::<Result<Vec<_>, PredicateError>>()?;
        state.try_update(|next| {
            next.export_predicate_parameters_with_arguments(
                &self.definition,
                &parameters,
                &self.arguments(inputs, results)?,
            )
        })
    }

    pub fn import_post(
        &self,
        state: &mut ResourceState,
        results: &[VirValueId],
        inputs: &[VirValueId],
        entry: &ResourceState,
    ) -> Result<(), PredicateError> {
        state.with_predicate_input_snapshots(
            entry,
            inputs,
            &self.metadata.arguments,
            |state, inputs, arguments| {
                let mut interface = self.clone();
                interface.metadata.arguments = arguments.clone();
                interface.import(state, results, false, inputs)
            },
        )
    }

    pub fn import(
        &self,
        state: &mut ResourceState,
        values: &[VirValueId],
        entry: bool,
        inputs: &[VirValueId],
    ) -> Result<(), PredicateError> {
        let holder = if entry {
            PredicateHolder(self.metadata.holder)
        } else {
            state.available_predicate_holder()?
        };
        state.predicate_storage_interface_with_arguments(
            &self.definition,
            &self.bindings(values, inputs)?,
            &self.projections,
            Some((holder, entry)),
            &self.arguments(
                if self.metadata.ensures {
                    inputs
                } else {
                    values
                },
                if self.metadata.ensures { values } else { &[] },
            )?,
        )
    }
}

impl InstantiatedContract {
    pub(in crate::verifier) fn install_predicate_entry(
        &self,
        state: &mut ResourceState,
        parameters: &[VirValueId],
    ) -> Result<(), (crate::VirPredicateId, PredicateError)> {
        state.try_update(|next| {
            for interface in self.predicates.iter().filter(|i| !i.metadata.ensures) {
                interface
                    .import(next, parameters, true, &[])
                    .map_err(|error| (interface.definition.id(), error))?;
            }
            if let Some(interface) = &self.inductive {
                interface
                    .install_entry(next, parameters)
                    .map_err(|error| (interface.predicate(), error))?;
            }
            Ok(())
        })
    }
    /// Summary inputs describe the existing owner ABI. The call adapter separately
    /// checks and consumes each closed predicate before it can use this view.
    pub(in crate::verifier) fn predicate_entry_abi_view(
        &self,
        state: &ResourceState,
        parameters: &[VirValueId],
    ) -> Result<ResourceState, PredicateError> {
        // Opaque input disposition is not represented by the finite summary
        // schema. Never publish it as an ordinary owner-only summary.
        if self.inductive.is_some() {
            return Err(PredicateError::InvalidBinding);
        }
        let mut result = state.clone();
        for interface in self.predicates.iter().filter(|i| !i.metadata.ensures) {
            interface.export(&mut result, parameters, &[])?;
        }
        Ok(result)
    }
}

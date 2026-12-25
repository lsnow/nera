//! Unchanged packages, head-only retirement and complete segment consumption.
//! Package identity, separation and frozen arguments remain resource checks.
use super::*;
use crate::predicate_logic::{LogicBudget, LogicType, WitnessInput};
use crate::verifier::resource::inductive::{
    InductiveCheckError, InductiveResourceDefinition,
    boundary::{self, ExitArgument},
};
use crate::verifier::{PredicateBinding, PredicateError, PredicateHolder};
use crate::{
    PredicateBody, VirFunctionId, VirMemorySchema, VirPredicateInterface, VirUnit, VirValue,
};

#[cfg(test)]
pub(in crate::verifier) mod tests;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Interface {
    definition: InductiveResourceDefinition,
    memory: VirMemorySchema,
    requires: VirPredicateInterface,
    ensures: Option<VirPredicateInterface>,
    pub(in crate::verifier) returns_successor: bool,
    pub(in crate::verifier) consumes_segment: bool,
    concatenation: Option<Concatenation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Concatenation {
    id: u32,
    helper: crate::predicate_logic::auxiliary::CheckedDeclaration<VirMemoryAccess>,
    slots: Vec<u32>,
}

impl Interface {
    pub(in crate::verifier) fn branching(&self) -> bool {
        self.definition.body.step.children.len() > 1
    }

    pub(in crate::verifier) fn is_borrowed(&self) -> bool {
        self.ensures.as_ref().is_some_and(|post| post.in_place)
    }

    pub(in crate::verifier) fn consumes_head(&self) -> bool {
        self.ensures.is_none() && !self.consumes_segment
    }

    pub(in crate::verifier) fn check_segment_backedge(
        &self,
        state: &ResourceState,
        entry: &ResourceState,
        args: &[VirValueId],
    ) -> Result<(), PredicateError> {
        if !self.consumes_segment {
            return Err(PredicateError::InvalidBinding);
        }
        let parameters = self.entry_parameters(args)?;
        state
            .finish_segment_iteration(
                entry,
                PredicateHolder(self.requires.holder),
                Some((binding(&self.requires, args)?, &parameters)),
                &mut LogicBudget::default(),
            )
            .map(|_| ())
    }

    pub(in crate::verifier) fn prepare_call(
        &self,
        caller: &ResourceState,
        arguments: &[VirValueId],
        budget: &mut LogicBudget,
    ) -> Result<boundary::PreparedCall, PredicateError> {
        if self.branching() {
            if self.ensures.is_none() || self.is_borrowed() || self.concatenation.is_some() {
                return Err(PredicateError::InvalidBinding);
            }
            return boundary::caller::prepare_positions(
                caller,
                &self.memory,
                &self.definition,
                &self.entry_parameters(arguments)?,
                binding(&self.requires, arguments)?,
                budget,
            );
        }
        if let Some(rule) = &self.concatenation {
            let actuals = rule
                .slots
                .iter()
                .zip(&rule.helper.definition.parameters)
                .map(|(slot, ty)| typed(*ty, *slot, arguments))
                .collect::<Result<Vec<_>, _>>()?;
            return boundary::caller::prepare_concatenation(
                caller,
                &self.memory,
                &self.definition,
                &self.entry_parameters(arguments)?,
                binding(&self.requires, arguments)?,
                (rule.id, &rule.helper, &actuals),
                budget,
            )
            .map_err(resource_error);
        }
        if self.is_borrowed() {
            return boundary::caller::prepare_borrow_call(
                caller,
                &self.memory,
                &self.definition,
                &self.entry_parameters(arguments)?,
                binding(&self.requires, arguments)?,
                budget,
            )
            .map_err(resource_error);
        }
        let prepare = if self.returns_successor {
            boundary::caller::prepare_successor_call
        } else if self.ensures.is_some() && !self.consumes_segment && !self.consumes_head() {
            boundary::caller::prepare_with_frame::<true>
        } else {
            boundary::prepare_call
        };
        let prepared = prepare(
            caller,
            &self.memory,
            &self.definition,
            &self.entry_parameters(arguments)?,
            binding(&self.requires, arguments)?,
            budget,
        )
        .map_err(resource_error)?;
        // A head-only leaf has no operation that extracts an attached
        // permission before Free. It may not strand that responsibility.
        if self.consumes_head() && prepared.has_attached_child() {
            return Err(PredicateError::OutstandingCleanup);
        }
        if self.consumes_segment {
            prepared
                .check_attached_segment(budget)
                .map_err(resource_error)?;
        }
        Ok(prepared)
    }

    pub(in crate::verifier) fn metadata(
        &self,
    ) -> (&VirPredicateInterface, Option<&VirPredicateInterface>) {
        (&self.requires, self.ensures.as_ref())
    }

    /// Diagnostic ABI projection only. The opaque responsibility must also be
    /// represented and replayed by the summary adapter before publication.
    pub(in crate::verifier) fn entry_abi_view(
        &self,
        entry: &ResourceState,
        inputs: &[VirValueId],
    ) -> Result<ResourceState, PredicateError> {
        if self.is_borrowed() {
            self.check_borrowed_entry(entry, inputs)?;
            return boundary::borrowed::export(
                entry,
                entry,
                PredicateHolder(self.requires.holder),
                binding(&self.requires, inputs)?,
            );
        }
        let mut budget = LogicBudget::default();
        let parameters = self.entry_parameters(inputs)?;
        let head = binding(&self.requires, inputs)?;
        boundary::check_argument(
            entry,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &parameters,
            head,
            &mut budget,
        )
        .map_err(resource_error)?;
        boundary::return_at_exit(
            entry,
            entry,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &parameters
                .into_iter()
                .map(ExitArgument::Result)
                .collect::<Vec<_>>(),
            head,
            &mut budget,
        )
        .map_err(resource_error)
    }

    pub(in crate::verifier) fn instantiate(
        unit: &VirUnit,
        function: VirFunctionId,
    ) -> Result<Option<Self>, ContractDefinitionError> {
        let interfaces: Vec<_> = unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == function)
            .collect();
        let recursive = |i: &&VirPredicateInterface| {
            matches!(
                unit.specs
                    .predicates()
                    .get(i.predicate.get() as usize)
                    .and_then(|p| p.representation.as_ref()),
                Some(PredicateBody::Inductive(_))
            )
        };
        if !interfaces.iter().any(recursive) {
            return Ok(None);
        }
        let invalid = || ContractDefinitionError::InvalidRange;
        let consumes_segment = crate::vir::inductive_interface::consumes_segment(unit, function);
        let consume =
            consumes_segment || crate::vir::inductive_interface::consumes_head(unit, function);
        if interfaces.len() != 2 && !consume {
            return Err(invalid());
        }
        let requires = interfaces.iter().find(|i| !i.ensures).ok_or_else(invalid)?;
        let ensures = interfaces.iter().copied().find(|i| i.ensures);
        if ensures.is_none() != consume
            || ensures.is_some_and(|post| requires.predicate != post.predicate)
        {
            return Err(invalid());
        }
        let declaration = unit
            .specs
            .predicates()
            .get(requires.predicate.get() as usize)
            .ok_or_else(invalid)?;
        let Some(PredicateBody::Inductive(body)) = &declaration.representation else {
            return Err(invalid());
        };
        let abi = &unit
            .runtime
            .abis
            .function(function)
            .ok_or_else(invalid)?
            .signature;
        if !interfaces
            .iter()
            .all(|i| crate::vir::inductive_interface::valid_bindings(&unit.memory, abi, i, body))
        {
            return Err(invalid());
        }
        let module = unit
            .source_map
            .source_span_for_origin(declaration.origin)
            .ok_or(ContractDefinitionError::MissingOrigin(declaration.origin))?
            .source
            .get();
        let mut concatenation = None;
        for app in unit
            .specs
            .helper_applications
            .iter()
            .filter(|a| a.function == function.get())
        {
            let helper = unit
                .specs
                .helpers
                .get(app.helper as usize)
                .ok_or_else(invalid)?;
            if helper.definition.induction.is_none() {
                continue;
            }
            let crate::predicate_logic::auxiliary::Target::Interface(i) = app.target else {
                return Err(invalid());
            };
            if ensures.is_none_or(|post| post.in_place)
                || concatenation.is_some()
                || unit.specs.predicate_interfaces().get(i as usize) != Some(*requires)
            {
                return Err(invalid());
            }
            let slots = app
                .parameters
                .iter()
                .map(|p| {
                    abi.parameters()
                        .get(*p as usize)
                        .and_then(|b| b.parameter_slots().first())
                        .copied()
                        .ok_or_else(invalid)
                })
                .collect::<Result<Vec<_>, _>>()?;
            concatenation = Some(Concatenation {
                id: app.helper,
                helper: helper.clone(),
                slots,
            });
        }
        Ok(Some(Self {
            concatenation,
            definition: InductiveResourceDefinition {
                declaration: declaration.id,
                module,
                body: body.as_ref().clone(),
            },
            memory: unit.memory.clone(),
            requires: (*requires).clone(),
            ensures: ensures.cloned(),
            consumes_segment,
            returns_successor: consume
                && matches!(
                    abi.physical().results.as_slice(),
                    [crate::VirType::Pointer { .. }]
                ),
        }))
    }

    pub(in crate::verifier) fn predicate(&self) -> crate::VirPredicateId {
        self.definition.declaration
    }

    pub(in crate::verifier) fn install_entry(
        &self,
        state: &mut ResourceState,
        inputs: &[VirValueId],
    ) -> Result<(), PredicateError> {
        let parameters = self.entry_parameters(inputs)?;
        state.try_replace(|input| {
            if self.is_borrowed() {
                return boundary::borrowed::assume(
                    input,
                    &self.memory,
                    &self.definition,
                    PredicateHolder(self.requires.holder),
                    &parameters,
                    binding(&self.requires, inputs)?,
                );
            }
            let (next, _conditional_assumption) = boundary::assume_parameter(
                input,
                &self.memory,
                &self.definition,
                PredicateHolder(self.requires.holder),
                &parameters,
                binding(&self.requires, inputs)?,
                &mut LogicBudget::default(),
            )
            .map_err(resource_error)?;
            Ok(next)
        })
    }

    fn check_borrowed_entry(
        &self,
        entry: &ResourceState,
        inputs: &[VirValueId],
    ) -> Result<(), PredicateError> {
        boundary::borrowed::check_argument(
            entry,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &self.entry_parameters(inputs)?,
            binding(&self.requires, inputs)?,
        )
    }

    pub(in crate::verifier) fn entry_parameters(
        &self,
        inputs: &[VirValueId],
    ) -> Result<Vec<VirValue>, PredicateError> {
        self.requires
            .arguments
            .inputs
            .iter()
            .map(|(ty, input)| {
                let WitnessInput::Scalar(slot) = input else {
                    return Err(PredicateError::InvalidBinding);
                };
                typed(*ty, *slot, inputs)
            })
            .collect()
    }

    pub(in crate::verifier) fn export_post(
        &self,
        state: &mut ResourceState,
        entry: &ResourceState,
        inputs: &[VirValueId],
        results: &[VirValueId],
    ) -> Result<(), PredicateError> {
        let Some(post) = &self.ensures else {
            self.entry_abi_view(entry, inputs)?;
            return state.try_replace(|current| {
                let holder = PredicateHolder(self.requires.holder);
                if self.consumes_segment {
                    return current.finish_segment_iteration(
                        entry,
                        holder,
                        None,
                        &mut LogicBudget::default(),
                    );
                }
                if self.returns_successor {
                    let [result] = results else {
                        return Err(PredicateError::InvalidBinding);
                    };
                    current.check_consumed_successor(
                        holder,
                        *result,
                        &mut LogicBudget::default(),
                    )?;
                }
                current.export_consumed_head(entry, holder)
            });
        };
        if self.is_borrowed() {
            self.check_borrowed_entry(entry, inputs)?;
            if self.requires.arguments != post.arguments
                || self.requires.bindings[0].0 != post.bindings[0].0
            {
                return Err(PredicateError::InvalidBinding);
            }
            let head = PredicateBinding {
                pointer: *inputs
                    .get(post.bindings[0].0 as usize)
                    .ok_or(PredicateError::InvalidBinding)?,
                permission: *results
                    .get(post.bindings[0].1 as usize)
                    .ok_or(PredicateError::InvalidBinding)?,
            };
            return state.try_replace(|input| {
                boundary::borrowed::export(
                    input,
                    entry,
                    PredicateHolder(self.requires.holder),
                    head,
                )
            });
        }
        let mut budget = LogicBudget::default();
        // Recheck the original input mapping as well: a supplied CFG entry
        // state must not substitute a different opaque package at this holder.
        boundary::check_argument(
            entry,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &self.entry_parameters(inputs)?,
            binding(&self.requires, inputs)?,
            &mut budget,
        )
        .map_err(resource_error)?;
        let parameters = post
            .arguments
            .inputs
            .iter()
            .map(|(ty, input)| match input {
                WitnessInput::Scalar(slot) => typed(*ty, *slot, inputs).map(ExitArgument::Entry),
                WitnessInput::Result(slot) => typed(*ty, *slot, results).map(ExitArgument::Result),
                _ => Err(PredicateError::InvalidBinding),
            })
            .collect::<Result<Vec<_>, _>>()?;
        state.try_replace(|current| {
            boundary::return_at_exit(
                entry,
                current,
                &self.memory,
                &self.definition,
                PredicateHolder(self.requires.holder),
                &parameters,
                binding(post, results)?,
                &mut budget,
            )
            .map_err(resource_error)
        })
    }
}

fn typed(
    ty: LogicType<VirMemoryAccess>,
    slot: u32,
    inputs: &[VirValueId],
) -> Result<VirValue, PredicateError> {
    Ok(VirValue {
        id: *inputs
            .get(slot as usize)
            .ok_or(PredicateError::InvalidBinding)?,
        ty: match ty {
            LogicType::Address(access) => VirType::Pointer { access },
            LogicType::U64 | LogicType::Usize => VirType::U64,
            LogicType::Bool => VirType::Bool,
            _ => return Err(PredicateError::InvalidBinding),
        },
    })
}
fn binding(
    interface: &VirPredicateInterface,
    values: &[VirValueId],
) -> Result<PredicateBinding, PredicateError> {
    let [(pointer, permission)] = interface.bindings.as_slice() else {
        return Err(PredicateError::InvalidBinding);
    };
    Ok(PredicateBinding {
        pointer: *values
            .get(*pointer as usize)
            .ok_or(PredicateError::InvalidBinding)?,
        permission: *values
            .get(*permission as usize)
            .ok_or(PredicateError::InvalidBinding)?,
    })
}
fn resource_error(error: InductiveCheckError) -> PredicateError {
    error.into()
}

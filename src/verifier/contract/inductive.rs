//! One opaque owner or borrowed parameter returned unchanged. ABI mapping lives here;
//! package identity, separation and frozen arguments remain resource checks.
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
    ensures: VirPredicateInterface,
    concatenation: Option<Concatenation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Concatenation {
    id: u32,
    helper: crate::predicate_logic::auxiliary::CheckedDeclaration<VirMemoryAccess>,
    slots: Vec<u32>,
}

impl Interface {
    pub(in crate::verifier) fn is_borrowed(&self) -> bool {
        self.ensures.in_place
    }

    pub(in crate::verifier) fn prepare_call(
        &self,
        caller: &ResourceState,
        arguments: &[VirValueId],
        budget: &mut LogicBudget,
    ) -> Result<boundary::PreparedCall, PredicateError> {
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
        boundary::prepare_call(
            caller,
            &self.memory,
            &self.definition,
            &self.entry_parameters(arguments)?,
            binding(&self.requires, arguments)?,
            budget,
        )
        .map_err(resource_error)
    }

    pub(in crate::verifier) fn metadata(&self) -> (&VirPredicateInterface, &VirPredicateInterface) {
        (&self.requires, &self.ensures)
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
        // This adapter checks exactly one unchanged opaque responsibility. No
        // finite/inductive mix or unmatched postcondition is silently ignored.
        let invalid = || ContractDefinitionError::InvalidRange;
        if interfaces.len() != 2 {
            return Err(invalid());
        }
        let requires = interfaces.iter().find(|i| !i.ensures).ok_or_else(invalid)?;
        let ensures = interfaces.iter().find(|i| i.ensures).ok_or_else(invalid)?;
        if requires.predicate != ensures.predicate {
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
            if ensures.in_place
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
            ensures: (*ensures).clone(),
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
        if self.is_borrowed() {
            *state = boundary::borrowed::assume(
                state,
                &self.memory,
                &self.definition,
                PredicateHolder(self.requires.holder),
                &parameters,
                binding(&self.requires, inputs)?,
            )?;
            return Ok(());
        }
        let (next, _conditional_assumption) = boundary::assume_parameter(
            state,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &parameters,
            binding(&self.requires, inputs)?,
            &mut LogicBudget::default(),
        )
        .map_err(resource_error)?;
        *state = next;
        Ok(())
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

    fn entry_parameters(&self, inputs: &[VirValueId]) -> Result<Vec<VirValue>, PredicateError> {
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
        if self.is_borrowed() {
            self.check_borrowed_entry(entry, inputs)?;
            if self.requires.arguments != self.ensures.arguments
                || self.requires.bindings[0].0 != self.ensures.bindings[0].0
            {
                return Err(PredicateError::InvalidBinding);
            }
            let head = PredicateBinding {
                pointer: *inputs
                    .get(self.ensures.bindings[0].0 as usize)
                    .ok_or(PredicateError::InvalidBinding)?,
                permission: *results
                    .get(self.ensures.bindings[0].1 as usize)
                    .ok_or(PredicateError::InvalidBinding)?,
            };
            *state = boundary::borrowed::export(
                state,
                entry,
                PredicateHolder(self.requires.holder),
                head,
            )?;
            return Ok(());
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
        let parameters = self
            .ensures
            .arguments
            .inputs
            .iter()
            .map(|(ty, input)| match input {
                WitnessInput::Scalar(slot) => typed(*ty, *slot, inputs).map(ExitArgument::Entry),
                WitnessInput::Result(slot) => typed(*ty, *slot, results).map(ExitArgument::Result),
                _ => Err(PredicateError::InvalidBinding),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let next = boundary::return_at_exit(
            entry,
            state,
            &self.memory,
            &self.definition,
            PredicateHolder(self.requires.holder),
            &parameters,
            binding(&self.ensures, results)?,
            &mut budget,
        )
        .map_err(resource_error)?;
        *state = next;
        Ok(())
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
    use crate::predicate_logic::{
        LogicError,
        inductive::{DefinitionError, evaluation::BranchError},
    };
    match error {
        InductiveCheckError::Resource(error) => error,
        InductiveCheckError::Definition(DefinitionError::Budget)
        | InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget)) => {
            PredicateError::Budget
        }
        InductiveCheckError::Definition(_) => PredicateError::InvalidDefinition,
        _ => PredicateError::InvalidBinding,
    }
}

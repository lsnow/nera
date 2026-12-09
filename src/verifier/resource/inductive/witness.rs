//! Frozen existential values and checked reads from a live opening. This module
//! stores no runtime locals, creates no permissions, and does not evaluate proof
//! rules. Branch evaluation still rechecks the frozen values against the body.
use super::instance::{Argument, snapshot_value};
use super::*;
use crate::predicate_logic::address::AddressValue;

/// A ghost reference identifies one binder of one opening, never a pointer or
/// a cached certificate. Consumers must resolve it against their current state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InductiveWitnessReference {
    pub holder: PredicateHolder,
    pub instance: InductiveInstanceId,
    pub opening: InductiveOpeningId,
    pub branch: BranchId,
    pub binder: u32,
    pub ty: LogicType<VirMemoryAccess>,
}

pub(super) fn freeze(
    values: Vec<ActualBranchValue>,
    budget: &mut LogicBudget,
) -> Result<Vec<Argument>, InductiveCheckError> {
    budget
        .charge(values.len())
        .map_err(BranchError::Logic)
        .map_err(InductiveCheckError::Branch)?;
    // Only immutable historical scalar atoms may survive mutation.
    values
        .into_iter()
        .map(|v| snapshot_value(v, budget))
        .collect()
}

pub(super) fn value(
    argument: &Argument,
    budget: &mut LogicBudget,
) -> Result<ActualBranchValue, InductiveCheckError> {
    Ok(match argument {
        Argument::Symbolic(value) => scalar::thaw(value, budget)?,
        Argument::SymbolicAddress(pointee, origin) => BranchValue::Address {
            pointee: *pointee,
            value: super::super::address_contents::StoredAddress::Symbolic(*origin)
                .pointer()
                .with_memory_access(Some(*pointee)),
        },
        Argument::Address(pointee, address) => {
            let pointer = match address {
                AddressValue::Null => AbstractPointer::null(),
                AddressValue::Location { allocation, offset } => AbstractPointer::new(
                    AbstractProvenance::Known(*allocation),
                    U64Interval::exact(*offset),
                    GuaranteedAlignment::new(1).unwrap(),
                )
                .with_domain(crate::VirPointerDomain::Unknown),
                AddressValue::Unknown => return Err(InductiveCheckError::Arguments),
            };
            BranchValue::Address {
                pointee: *pointee,
                value: pointer.with_memory_access(Some(*pointee)),
            }
        }
        Argument::Word(ty @ (LogicType::U64 | LogicType::Usize), word) => {
            BranchValue::Scalar(TypedLogicValue {
                ty: *ty,
                value: LogicValue::Word(AffineValue::exact(*word)),
            })
        }
        Argument::Word(..) => return Err(InductiveCheckError::Arguments),
        Argument::Bool(value) => BranchValue::Scalar(TypedLogicValue {
            ty: LogicType::Bool,
            value: LogicValue::Bool(Some(*value)),
        }),
    })
}

pub(super) fn restore(
    frozen: &[Argument],
    supplied: Vec<Option<ActualBranchValue>>,
    budget: &mut LogicBudget,
) -> Result<Vec<Option<ActualBranchValue>>, InductiveCheckError> {
    if frozen.len() != supplied.len() {
        return Err(InductiveCheckError::Arguments);
    }
    budget
        .charge(frozen.len())
        .map_err(BranchError::Logic)
        .map_err(InductiveCheckError::Branch)?;
    frozen
        .iter()
        .zip(supplied)
        .enumerate()
        .map(|(index, (stored, supplied))| {
            if let Some(supplied) = supplied
                && snapshot_value(supplied, budget)? != *stored
            {
                return Err(InductiveCheckError::Branch(BranchError::Witness(
                    index as u32,
                )));
            }
            value(stored, budget).map(Some)
        })
        .collect()
}

impl ResourceState {
    /// Resolve only against an active, non-stale, nominally matching opening.
    /// The result is a historical value: it grants no access to an address and
    /// makes no claim that an observed field still contains the same value.
    pub fn opened_inductive_witness(
        &self,
        memory: &VirMemorySchema,
        definition: &InductiveResourceDefinition,
        module: u32,
        reference: InductiveWitnessReference,
        budget: &mut LogicBudget,
    ) -> Result<ActualBranchValue, InductiveCheckError> {
        let resource = InductiveCheckError::Resource;
        if module != definition.module {
            return Err(resource(PredicateError::PrivateRepresentation));
        }
        if !self.path_condition().is_reachable() {
            return Err(InductiveCheckError::Arguments);
        }
        memory
            .validate()
            .map_err(|_| resource(PredicateError::InvalidDefinition))?;
        definition
            .body
            .validate(&crate::vir::inductive_schema::Schema(memory), budget)
            .map_err(InductiveCheckError::Definition)?;
        let instance = self
            .predicates
            .inductive
            .get(&reference.holder)
            .ok_or(resource(PredicateError::MissingHolder))?;
        if instance.definition != *definition || instance.memory != *memory {
            return Err(resource(PredicateError::WrongDeclaration));
        }
        if instance.folded
            || instance.stale
            || instance.id != reference.instance
            || instance
                .opening
                .as_ref()
                .is_none_or(|o| o.id != reference.opening)
            || instance.branch() != Some(reference.branch)
        {
            return Err(resource(PredicateError::InvalidBinding));
        }
        let branch = match reference.branch {
            BranchId::Base => &definition.body.base,
            BranchId::Step => &definition.body.step,
        };
        let binder = branch
            .witnesses
            .get(reference.binder as usize)
            .ok_or(resource(PredicateError::InvalidBinding))?;
        if binder.binder.ty != reference.ty || instance.witnesses.len() != branch.witnesses.len() {
            return Err(resource(PredicateError::InvalidBinding));
        }
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        let result = value(&instance.witnesses[reference.binder as usize], budget)?;
        if result.ty() != reference.ty {
            return Err(resource(PredicateError::InvalidBinding));
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests;

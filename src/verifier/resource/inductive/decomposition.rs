//! Read-only authentication of a decomposition path in the existing ledger.
//! IDs select sealed constructor edges, not raw-address reachability. The view
//! borrows its complete state and cannot become a portable authority token.
use super::instance::{Argument, Construction, snapshot, snapshot_value};
use super::*;
use crate::predicate_logic::auxiliary::induction::segment_shape;

#[derive(Clone, Copy, Debug)]
pub struct DecompositionRequest {
    pub holder: PredicateHolder,
    pub instance: InductiveInstanceId,
    pub cut: InductiveInstanceId,
    pub module: u32,
}

#[derive(Debug)]
pub struct CheckedDecomposition<'state> {
    state: &'state ResourceState,
    pub(super) whole: &'state InductiveInstance,
    pub(super) suffix: &'state InductiveInstance,
    // Kept as constructor identities, never a new owned resource list.
    pub(super) prefix: Vec<&'state InductiveInstance>,
}

impl CheckedDecomposition<'_> {
    pub(super) fn input(&self) -> &ResourceState {
        self.state
    }

    pub fn whole(&self) -> InductiveInstanceId {
        self.whole.id
    }
    pub fn cut(&self) -> InductiveInstanceId {
        self.suffix.id
    }
    pub fn prefix_steps(&self) -> usize {
        self.prefix.len()
    }

    /// Bind the ghost context to these typed whole/suffix arguments in its
    /// current state. This grants neither cut access nor a split ledger entry.
    pub fn matches(
        &self,
        definition: &InductiveResourceDefinition,
        memory: &VirMemorySchema,
        whole: &[VirValue],
        suffix: &[VirValue],
        budget: &mut LogicBudget,
    ) -> Result<(), InductiveCheckError> {
        if self.whole.definition != *definition || self.whole.memory != *memory {
            return Err(InductiveCheckError::Resource(
                PredicateError::WrongDeclaration,
            ));
        }
        if whole.len() != definition.body.parameters.len()
            || suffix.len() != definition.body.parameters.len()
        {
            return Err(invalid());
        }
        if snapshot(self.state, definition, whole, budget)? != self.whole.arguments
            || snapshot(self.state, definition, suffix, budget)? != self.suffix.arguments
        {
            return Err(invalid());
        }
        Ok(())
    }
}

fn invalid() -> InductiveCheckError {
    InductiveCheckError::Resource(PredicateError::InvalidBinding)
}
fn charge(budget: &mut LogicBudget) -> Result<(), InductiveCheckError> {
    budget
        .charge(1)
        .map_err(BranchError::Logic)
        .map_err(InductiveCheckError::Branch)
}

/// Authenticate a Here/There witness, sharing the caller's budget with the
/// closed responsibility audit and every constructor/argument check. Opaque
/// responsibilities may be the cut, but cannot be traversed to invent a child.
pub fn check_decomposition<'state>(
    state: &'state ResourceState,
    request: DecompositionRequest,
    budget: &mut LogicBudget,
) -> Result<CheckedDecomposition<'state>, InductiveCheckError> {
    let whole = state
        .inductive_predicate_instance(request.holder)
        .ok_or_else(invalid)?;
    if segment_shape(&whole.definition.body).is_none() {
        return Err(InductiveCheckError::Resource(
            PredicateError::InvalidDefinition,
        ));
    }
    check_path(state, request, budget)
}

/// Authenticate actual edges without manufacturing the terminal equality
/// required by splitting, concatenation or the public decomposition API.
pub(super) fn check_path<'s>(
    state: &'s ResourceState,
    request: DecompositionRequest,
    budget: &mut LogicBudget,
) -> Result<CheckedDecomposition<'s>, InductiveCheckError> {
    #[cfg(test)]
    let _cost = crate::verification::scale_tests::resource::Span::decomposition();
    if !state.path_condition().is_reachable() {
        return Err(invalid());
    }
    let whole = state
        .inductive_predicate_instance(request.holder)
        .ok_or_else(invalid)?;
    if whole.id != request.instance {
        return Err(invalid());
    }
    if whole.definition.module != request.module {
        return Err(InductiveCheckError::Resource(
            PredicateError::PrivateRepresentation,
        ));
    }
    whole
        .memory
        .validate()
        .map_err(|_| InductiveCheckError::Resource(PredicateError::InvalidDefinition))?;
    let profile =
        crate::predicate_logic::auxiliary::induction::traversal_shape(&whole.definition.body)
            .ok_or(InductiveCheckError::Resource(
                PredicateError::InvalidDefinition,
            ))?;
    // Audit once; repeatedly auditing every suffix would make this quadratic.
    closed::check(state, whole, budget)?;
    let shape = whole
        .definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(&whole.memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    let mut prefix = Vec::new();
    let mut current = whole;
    loop {
        charge(budget)?;
        let child = check_record(state, current, &shape, budget)?;
        if current.id == request.cut {
            break;
        }
        let Some(child) = child else {
            return Err(invalid());
        };
        prefix.push(current);
        current = child;
    }
    // Here: same root and predecessor as the selected suffix. There: each
    // preserved head differs from the cut and its actual child was checked
    // above. The cut predecessor is carried by the suffix's frozen arguments.
    let BranchValue::Address {
        value: cut_address, ..
    } = witness::value(
        current.arguments.get(profile.root).ok_or_else(invalid)?,
        budget,
    )?
    else {
        return Err(invalid());
    };
    for parent in &prefix {
        charge(budget)?;
        let head = parent.construction.carrier().ok_or_else(invalid)?;
        if current_address_equality(state, head.pointer, cut_address) != Some(false) {
            return Err(invalid());
        }
    }
    Ok(CheckedDecomposition {
        state,
        whole,
        suffix: current,
        prefix,
    })
}

fn check_record<'state>(
    state: &'state ResourceState,
    record: &'state InductiveInstance,
    shape: &ConstructorShape<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<Option<&'state InductiveInstance>, InductiveCheckError> {
    if let Some(head) = record.construction.carrier() {
        let root = snapshot_value(
            BranchValue::Address {
                pointee: shape.pointee,
                value: head.pointer,
            },
            budget,
        )?;
        if record.arguments.get(shape.root as usize) != Some(&root) {
            return Err(invalid());
        }
    }
    if record.arguments.len() != record.definition.body.parameters.len() {
        return Err(invalid());
    }
    let parameters = record
        .arguments
        .iter()
        .map(|a| {
            let value = witness::value(a, budget)?;
            if !matches!(value, BranchValue::Address { pointee, .. } if pointee == shape.pointee) {
                return Err(invalid());
            }
            Ok(value)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if matches!(record.construction, Construction::Opaque(_)) {
        // The existing ledger owns this opaque responsibility; no constructor
        // facts, hidden nodes or initialization are derived from its raw root.
        return Ok(None);
    }
    let branch = record.branch().ok_or_else(invalid)?;
    let expected_witnesses = match branch {
        BranchId::Base => record.definition.body.base.witnesses.len(),
        BranchId::Step => record.definition.body.step.witnesses.len(),
    };
    if record.witnesses.len() != expected_witnesses {
        return Err(invalid());
    }
    let witnesses = record
        .witnesses
        .iter()
        .map(|a| witness::value(a, budget).map(Some))
        .collect::<Result<Vec<_>, _>>()?;
    let evaluation = record
        .definition
        .body
        .evaluate_branch(
            &crate::vir::inductive_schema::Schema(&record.memory),
            branch,
            &parameters,
            &witnesses,
            &Observations {
                retired_back_link: None,
                state,
                memory: &record.memory,
                shape,
                head: record.construction.carrier().map(|h| h.allocation),
            },
            budget,
        )
        .map_err(InductiveCheckError::Branch)?;
    let Some(step) = record.construction.step() else {
        return Ok(None);
    };
    let child = state
        .predicates
        .sealed_inductive
        .get(&step.tail)
        .ok_or_else(invalid)?;
    let arguments: Vec<Argument> = evaluation
        .child_arguments
        .ok_or_else(invalid)?
        .into_iter()
        .map(|v| snapshot_value(v, budget))
        .collect::<Result<_, _>>()?;
    if child.id != step.tail || child.arguments != arguments {
        return Err(invalid());
    }
    Ok(Some(child))
}

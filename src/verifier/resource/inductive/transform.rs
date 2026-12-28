//! Atomic resource adaptation of replayed segment rules. Proof replay knows no
//! heap; this adapter binds its premises to actual closed ledger identities.
//! Only explicit constructor prefixes are rebuilt. An opaque suffix can be
//! retained, but an opaque left side cannot be searched for a hidden endpoint.
use super::decomposition::{CheckedDecomposition, DecompositionRequest, check_decomposition};
use super::instance::{Argument, Construction, snapshot_value};
use super::*;
use crate::predicate_logic::auxiliary::{self, CheckedDeclaration, Claim, Definitions, Proof};
use auxiliary::induction::{InductionRule, Segment, SegmentShape, segment_shape};
mod rewrite;
pub(super) mod sequence;
use rewrite::PackageRewrite;
pub use sequence::{Concatenation, SegmentPart, verify_concatenation};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackageSelection {
    pub holder: PredicateHolder,
    pub instance: InductiveInstanceId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransformEffect {
    Split {
        whole: PackageSelection,
        cut: InductiveInstanceId,
        left: PredicateHolder,
        right: PredicateHolder,
    },
    Concatenate {
        left: PackageSelection,
        right: PackageSelection,
        /// The actual sealed Base terminating the explicit left prefix.
        end: InductiveInstanceId,
        destination: PredicateHolder,
    },
}

#[derive(Debug)]
pub struct TransformRequest<'a> {
    pub definition: &'a InductiveResourceDefinition,
    pub memory: &'a VirMemorySchema,
    pub module: u32,
    /// Untrusted proof and substitution: both are independently checked here.
    /// The CFG adapter separately validates source obligation placement.
    /// Dependency applications remain gated in this resource profile.
    pub helper: &'a CheckedDeclaration<VirMemoryAccess>,
    pub arguments: &'a [VirValue],
    pub effect: TransformEffect,
}

struct Schema<'a> {
    definition: &'a InductiveResourceDefinition,
    body: crate::PredicateBody<VirMemoryAccess>,
}
impl Definitions<VirMemoryAccess> for Schema<'_> {
    fn predicate(&self, id: u32) -> Option<(u32, &crate::PredicateBody<VirMemoryAccess>)> {
        (crate::VirPredicateId::new(id) == self.definition.declaration)
            .then_some((self.definition.module, &self.body))
    }
}

fn invalid() -> InductiveCheckError {
    InductiveCheckError::Resource(PredicateError::InvalidBinding)
}
fn charge(budget: &mut LogicBudget, n: usize) -> Result<(), InductiveCheckError> {
    budget
        .charge(n)
        .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))
}

/// Resolve an explicit constructor-depth request in this state. The returned
/// identity is only a selection: `transfer_transform` must still authenticate
/// the complete responsibility and theorem premises with the same budget.
pub fn constructor_cut(
    state: &ResourceState,
    selection: PackageSelection,
    steps: u32,
    budget: &mut LogicBudget,
) -> Result<InductiveInstanceId, InductiveCheckError> {
    if steps > 4096 {
        return Err(invalid());
    }
    let mut record = state
        .inductive_predicate_instance(selection.holder)
        .ok_or_else(invalid)?;
    if record.id != selection.instance {
        return Err(invalid());
    }
    for _ in 0..steps {
        charge(budget, 1)?;
        let tail = record.construction.step().ok_or_else(invalid)?.tail;
        record = state
            .predicates
            .sealed_inductive
            .get(&tail)
            .ok_or_else(invalid)?;
        if record.id != tail {
            return Err(invalid());
        }
    }
    Ok(record.id)
}

/// Publishes a fresh state only after proof replay, premise authentication and
/// validation of the rebuilt packages. No permissions, heap cells or loans are
/// created or modified. Every failure leaves the complete input untouched.
pub fn transfer_transform(
    input: &ResourceState,
    request: &TransformRequest<'_>,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let d = request.definition;
    let h = request.helper;
    if request.module != d.module || h.definition.module != d.module {
        return Err(InductiveCheckError::Resource(
            PredicateError::PrivateRepresentation,
        ));
    }
    if !input.path_condition().is_reachable()
        || request.arguments.len() != h.definition.parameters.len()
        || request.arguments.len() > auxiliary::MAX_PARAMETERS
        || !h.definition.dependencies.is_empty()
    {
        return Err(invalid());
    }
    charge(budget, 1 + request.arguments.len())?;
    request
        .memory
        .validate()
        .map_err(|_| InductiveCheckError::Resource(PredicateError::InvalidDefinition))?;
    d.body
        .validate(
            &crate::vir::inductive_schema::Schema(request.memory),
            budget,
        )
        .map_err(InductiveCheckError::Definition)?;
    let schema = Schema {
        definition: d,
        body: crate::PredicateBody::Inductive(Box::new(d.body.clone())),
    };
    let replayed = {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::proof();
        auxiliary::replay(std::slice::from_ref(h), &schema)
    };
    if !replayed {
        return Err(invalid());
    }
    let (Proof::Induction(proof), Claim::Spatial(premise), Claim::Spatial(conclusion)) =
        (&h.proof, &h.definition.premise, &h.definition.conclusion)
    else {
        return Err(invalid());
    };
    let shape = segment_shape(&d.body).ok_or_else(invalid)?;
    transport(
        input, request, proof.rule, premise, conclusion, shape, budget,
    )
}

// This is a physical adapter, not a theorem. Both entry points establish
// the normalized signature and induction independently before calling it.
fn transport(
    input: &ResourceState,
    request: &TransformRequest<'_>,
    rule: InductionRule,
    premise: &auxiliary::induction::SpatialClaim,
    conclusion: &auxiliary::induction::SpatialClaim,
    shape: SegmentShape<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let actuals = request
        .arguments
        .iter()
        .zip(&request.helper.definition.parameters)
        .map(|(v, ty)| snapshot_value(actual(input, *v, *ty)?, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let bind = |segment: &Segment| -> Result<Vec<Argument>, InductiveCheckError> {
        segment
            .arguments
            .iter()
            .map(|p| actuals.get(*p as usize).cloned().ok_or_else(invalid))
            .collect()
    };
    let context = |selection: PackageSelection, cut| {
        check_decomposition(
            input,
            DecompositionRequest {
                holder: selection.holder,
                instance: selection.instance,
                cut,
                module: request.module,
            },
            budget,
        )
    };
    let mut context = context;
    match request.effect {
        TransformEffect::Split {
            whole,
            cut,
            left,
            right,
        } if rule == InductionRule::Split => {
            let path = context(whole, cut)?;
            check_definition(&path, request)?;
            let whole_args = bind(&premise.segments[0])?;
            let left_args = bind(&conclusion.segments[0])?;
            let right_args = bind(&conclusion.segments[1])?;
            if path.whole.arguments != whole_args || path.suffix.arguments != right_args {
                return Err(invalid());
            }
            let mut rewrite = PackageRewrite::prepare([whole], [left, right], &path, budget)?;
            let mut suffix = path.suffix.clone();
            suffix.id = rewrite.fresh()?;
            let right_id = suffix.id;
            let mut base = path.suffix.clone();
            base.id = rewrite.fresh()?;
            base.arguments[shape.end] = base.arguments[shape.root].clone();
            if let Some((before, last)) = shape.predecessor {
                base.arguments[last] = base.arguments[before].clone();
            }
            base.construction = Construction::Base;
            base.opaque_origin = None;
            base.witnesses.clear();
            let end = base.id;
            let prefix = rewrite.rebuild(base, &left_args, &shape, budget)?;
            if prefix.arguments != left_args {
                return Err(invalid());
            }
            rewrite.finish([(prefix, end), (suffix, right_id)], request.module, budget)
        }
        TransformEffect::Concatenate {
            left,
            right,
            end,
            destination,
        } if rule == InductionRule::Concatenate => {
            let path = context(left, end)?;
            let suffix = context(right, right.instance)?;
            check_definition(&path, request)?;
            check_definition(&suffix, request)?;
            let left_args = bind(&premise.segments[0])?;
            let right_args = bind(&premise.segments[1])?;
            let whole_args = bind(&conclusion.segments[0])?;
            if !matches!(path.suffix.construction, Construction::Base)
                || path.whole.arguments != left_args
                || suffix.whole.arguments != right_args
            {
                return Err(invalid());
            }
            outside(input, &path.prefix, &whole_args[shape.end], budget)?;
            let mut rewrite = PackageRewrite::prepare([left, right], [destination], &path, budget)?;
            let mut tail = suffix.whole.clone();
            tail.id = rewrite.fresh()?;
            let cut = tail.id;
            let whole = rewrite.rebuild(tail, &whole_args, &shape, budget)?;
            if whole.arguments != whole_args {
                return Err(invalid());
            }
            rewrite.finish([(whole, cut)], request.module, budget)
        }
        _ => Err(invalid()),
    }
}

/// Read-only application to an actual call. No rebuilt state or checked
/// handles escape. In particular, do not rerun the old helper proof here.
pub(in crate::verifier) fn audit_product(
    input: &ResourceState,
    request: &TransformRequest<'_>,
    expected: InductiveInstanceId,
    law: crate::predicate_logic::models::sequence::Associative,
    b: &mut LogicBudget,
) -> Result<Concatenation, InductiveCheckError> {
    let d = &request.helper.definition;
    let (Claim::Spatial(p), Claim::Spatial(q)) = (&d.premise, &d.conclusion) else {
        return Err(invalid());
    };
    let TransformEffect::Concatenate {
        left,
        right,
        end,
        destination,
    } = request.effect
    else {
        return Err(invalid());
    };
    if p.segments.len() != 2
        || q.segments.len() != 1
        || d.module != request.definition.module
        || d.module != request.module
        || d.parameters.len() != request.arguments.len()
        || !d.dependencies.is_empty()
    {
        return Err(invalid());
    }
    let shape = segment_shape(&request.definition.body).ok_or_else(invalid)?;
    if p.segments
        .iter()
        .chain(&q.segments)
        .any(|s| s.arguments.len() != request.definition.body.parameters.len())
    {
        return Err(invalid());
    }
    charge(b, 1 + request.arguments.len())?;
    let out = transport(input, request, InductionRule::Concatenate, p, q, shape, b)?;
    if out
        .inductive_predicate_instance(destination)
        .map(|x| x.id())
        != Some(expected)
    {
        return Err(invalid());
    }
    sequence::compare_with(input, &out, [left, right], end, destination, law, b)
}

fn check_definition(
    path: &CheckedDecomposition<'_>,
    r: &TransformRequest<'_>,
) -> Result<(), InductiveCheckError> {
    if path.whole.definition != *r.definition || path.whole.memory != *r.memory {
        return Err(InductiveCheckError::Resource(
            PredicateError::WrongDeclaration,
        ));
    }
    Ok(())
}

/// The entire left footprint is known here: each prefix head owns its complete
/// live allocation. Merely proving endpoint != head does not exclude interiors.
fn outside(
    state: &ResourceState,
    prefix: &[&InductiveInstance],
    endpoint: &Argument,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    use crate::predicate_logic::address::AddressValue;
    for record in prefix {
        charge(budget, 1)?;
        let head = record.construction.carrier().ok_or_else(invalid)?;
        let valid = match endpoint {
            Argument::Address(_, AddressValue::Null) => true,
            Argument::Address(_, AddressValue::Location { allocation, offset }) => {
                if *allocation == head.allocation {
                    *offset
                        >= state
                            .allocation(*allocation)
                            .ok_or_else(invalid)?
                            .size_bytes()
                } else {
                    // Another currently live interior is disjoint; stale/raw
                    // labels and one-past addresses do not prove separation.
                    state.allocation(*allocation).is_some_and(|a| {
                        a.liveness() == LivenessState::Live && *offset < a.size_bytes()
                    })
                }
            }
            _ => false,
        };
        if !valid {
            return Err(invalid());
        }
    }
    Ok(())
}

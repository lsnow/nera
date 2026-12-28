//! The declaration fixes the constructor and formal roles. At application
//! time rebind each actual from the instruction and ABI, and recheck the
//! selected packages in that exact incoming case, not just their names.
use super::*;
use crate::{
    PredicateBody, VerifierFindingSite, VirInstruction, VirType, VirUnit,
    predicate_logic::{
        LogicType,
        auxiliary::{
            self,
            induction::{Segment, segment_shape},
        },
        inductive::evaluation::BranchError,
    },
    verifier::{
        ResourceState,
        inductive::{
            InductiveResourceDefinition,
            transform::{self, TransformEffect, TransformRequest},
        },
        summary::CallSummaryOutcome,
    },
};

fn definition(unit: &VirUnit, id: u32) -> Result<InductiveResourceDefinition, E> {
    let h = &unit
        .specs
        .helpers
        .get(id as usize)
        .ok_or(E::Schema)?
        .definition;
    let auxiliary::Claim::Spatial(p) = &h.premise else {
        return Err(E::Schema);
    };
    let pred = p.segments.first().ok_or(E::Schema)?.predicate;
    let decl = unit
        .specs
        .predicates()
        .iter()
        .find(|d| d.id.get() == pred)
        .ok_or(E::Schema)?;
    let Some(PredicateBody::Inductive(body)) = &decl.representation else {
        return Err(E::Schema);
    };
    Ok(InductiveResourceDefinition {
        declaration: decl.id,
        module: h.module,
        body: (**body).clone(),
    })
}
pub(super) fn statement(unit: &VirUnit, id: u32, b: &mut LogicBudget) -> Result<Statement, E> {
    let d = definition(unit, id)?;
    let h = &unit.specs.helpers[id as usize].definition;
    let (auxiliary::Claim::Spatial(p), auxiliary::Claim::Spatial(q)) = (&h.premise, &h.conclusion)
    else {
        return Err(E::Schema);
    };
    let shape = segment_shape(&d.body).ok_or(E::Schema)?;
    if d.body.parameters.len() != 2
        || h.parameters
            .iter()
            .any(|ty| *ty != LogicType::Address(shape.ty))
        || p.decomposition.is_some()
        || q.decomposition.is_some()
        || q.outside.is_some()
        || !h.dependencies.is_empty()
    {
        return Err(E::Schema);
    }
    let part = |x: &Segment| {
        if x.predicate != d.declaration.get() || x.arguments.len() != 2 {
            return Err(E::Schema);
        }
        Ok(Package {
            root: x.arguments[shape.root] as usize,
            end: x.arguments[shape.end] as usize,
        })
    };
    let outside = p.outside.as_ref().ok_or(E::Schema)?;
    let Package { root, end } = part(&outside.segment)?;
    let claim = Statement {
        parameters: vec![Sort::Address(d.declaration.get()); h.parameters.len()],
        requires: vec![Guard::Outside {
            root,
            end,
            address: outside.address as usize,
        }],
        conclusion: Conclusion::Product {
            consume: p.segments.iter().map(part).collect::<Result<_, _>>()?,
            produce: q.segments.iter().map(part).collect::<Result<_, _>>()?,
        },
    };
    claim.validate(b).map_err(|e| logic(e, |_| E::Schema))?;
    Ok(claim)
}
pub(super) fn child(
    v: &VerificationPreview,
    id: u32,
    on: usize,
    b: &mut LogicBudget,
) -> Result<u32, E> {
    let unit = v.validated_unit().ok_or(E::Unchecked)?.as_unit();
    let d = definition(unit, id)?;
    let h = &unit.specs.helpers[id as usize].definition;
    let auxiliary::Claim::Spatial(p) = &h.premise else {
        return Err(E::Schema);
    };
    let shape = d
        .body
        .validate(&crate::vir::inductive_schema::Schema(&unit.memory), b)
        .map_err(|err| match err {
            crate::predicate_logic::inductive::DefinitionError::Budget => E::Budget,
            _ => E::Schema,
        })?;
    let selected = p.segments.get(on).ok_or(E::Schema)?;
    if selected.arguments.get(shape.root as usize).copied() != h.induction
        || p.outside.as_ref().map(|x| &x.segment) != Some(selected)
    {
        return Err(E::Schema);
    }
    Ok(shape.child_field)
}

fn pair(v: &VerificationPreview, site: VirLocation) -> Result<(&ResourceState, &ResourceState), E> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = site
    else {
        return Err(E::Site(site));
    };
    let cfg = v.verification().ok_or(E::Unchecked)?.functions()[&function].cfg();
    let block = cfg.block(block).ok_or(E::Site(site))?;
    let states = block.instruction_conditional_states();
    let i = ordinal as usize;
    let before = if i == 0 {
        block.entry_conditional_state()
    } else {
        states.get(i - 1).ok_or(E::Site(site))?
    };
    let after = states.get(i).ok_or(E::Site(site))?;
    let one = super::super::source::one;
    Ok((
        one(before).map_err(|_| E::Site(site))?,
        one(after).map_err(|_| E::Site(site))?,
    ))
}

pub(super) fn routes(
    v: &VerificationPreview,
    f: VirFunctionId,
    b: &mut LogicBudget,
) -> Result<Vec<Flow>, E> {
    let unit = v
        .validated_unit()
        .ok_or(E::Unchecked)?
        .resolve()
        .map_err(|_| E::Unchecked)?;
    let report = v.verification().ok_or(E::Unchecked)?;
    let body = &report.functions()[&f];
    let mut routes = vec![];
    let mut seen = BTreeSet::new();
    let code = unit
        .runtime()
        .functions
        .iter()
        .find(|func| func.id == f)
        .ok_or(E::Unsupported)?;
    // Independently enumerate interface applications in the real code. A
    // missing observation must not turn a required product into a pure goal.
    let specs = &unit.as_unit().specs;
    charge(
        b,
        body.summary().call_uses.len() + specs.helper_applications.len(),
    )?;
    let mut expected = BTreeSet::new();
    for bb in &code.blocks {
        charge(b, bb.instructions.len())?;
        for (ordinal, op) in bb.instructions.iter().enumerate() {
            let VirInstruction::Call { target, .. } = &op.instruction else {
                continue;
            };
            let called = unit
                .runtime()
                .call_target_id(target)
                .ok_or(E::Unsupported)?;
            for a in &specs.helper_applications {
                charge(b, 1)?;
                if a.function == called.get()
                    && matches!(a.target, auxiliary::Target::Interface(_))
                    && specs
                        .helpers
                        .get(a.helper as usize)
                        .is_some_and(|h| h.definition.induction.is_some())
                {
                    expected.insert((
                        VirLocation::Instruction {
                            function: f,
                            block: bb.id,
                            ordinal: ordinal as u64,
                        },
                        a.helper,
                    ));
                }
            }
        }
    }
    for call in &body.summary().call_uses {
        let obs = &call.observation;
        let Some(w) = &obs.concatenation else {
            continue;
        };
        let VerifierFindingSite::Runtime(
            site @ VirLocation::Instruction {
                function,
                block,
                ordinal,
            },
        ) = obs.finding.ok_or(E::Unsupported)?.site()
        else {
            return Err(E::Unsupported);
        };
        let [bb] = code.blocks.as_slice() else {
            return Err(E::Unsupported);
        };
        if function != f
            || block != bb.id
            || !seen.insert(site)
            || !expected.remove(&(site, w.helper))
            || obs.case_ordinal != 0
            || obs.instance_site != ordinal
            || call.outcome != CallSummaryOutcome::Applied
        {
            return Err(E::Site(site));
        }
        let VirInstruction::Call {
            target, arguments, ..
        } = &bb
            .instructions
            .get(ordinal as usize)
            .ok_or(E::Site(site))?
            .instruction
        else {
            return Err(E::Site(site));
        };
        let called = unit.runtime().call_target_id(target).ok_or(E::Site(site))?;
        let abi = target.abi.as_ref().ok_or(E::Site(site))?;
        let app = specs
            .helper_applications
            .iter()
            .find(|a| {
                a.function == called.get()
                    && a.helper == w.helper
                    && matches!(a.target, auxiliary::Target::Interface(_))
            })
            .ok_or(E::Site(site))?;
        let helper = specs.helpers.get(w.helper as usize).ok_or(E::Schema)?;
        if app.parameters.len() != helper.definition.parameters.len() {
            return Err(E::Schema);
        }
        let mut actuals = vec![];
        for (p, ty) in app.parameters.iter().zip(&helper.definition.parameters) {
            let LogicType::Address(access) = ty else {
                return Err(E::Schema);
            };
            let slot = abi
                .parameters()
                .get(*p as usize)
                .and_then(|x| x.parameter_slots().first())
                .ok_or(E::Site(site))?;
            actuals.push(VirValue {
                id: *arguments.get(*slot as usize).ok_or(E::Site(site))?,
                ty: VirType::Pointer { access: *access },
            });
        }
        if actuals != w.arguments {
            return Err(E::Site(site));
        }
        let (pre, post) = pair(v, site)?;
        let mut frame = vec![];
        charge(b, 1 + actuals.len() + pre.predicate_instance_count())?;
        for holder in pre.inductive_predicate_holders() {
            let row = pre
                .inductive_predicate_instance(holder)
                .ok_or(E::Unsupported)?;
            let slot = PackageSelection {
                holder,
                instance: row.id(),
            };
            let restored = post
                .inductive_predicate_instance(holder)
                .ok_or(E::Site(site))?;
            if restored.id() != row.id() || !row.is_folded() {
                return Err(E::Site(site));
            }
            if !w.inputs.contains(&slot) {
                if row != restored {
                    return Err(E::Site(site));
                }
                frame.push(slot);
            }
        }
        if pre.predicate_instance_count() != frame.len() + 2
            || post.predicate_instance_count() != frame.len() + 2
        {
            return Err(E::Site(site));
        }
        routes.push(Flow {
            site,
            case: 0,
            instance: ordinal,
            helper: w.helper,
            arguments: actuals,
            consume: w.inputs,
            boundary: w.boundary,
            produce: PackageSelection {
                holder: w.inputs[0].holder,
                instance: w.whole,
            },
            frame,
        });
    }
    if !expected.is_empty() {
        return Err(E::Coverage);
    }
    Ok(routes)
}

pub(super) fn matches(required: &Flow, actual: &Flow) -> bool {
    let mut candidate = actual.clone();
    candidate.frame.sort_by_key(|p| p.holder);
    &candidate == required
}

pub(super) fn apply(
    v: &VerificationPreview,
    w: &Flow,
    law: sequence::Associative,
    i: usize,
    b: &mut LogicBudget,
) -> Result<Concatenation, E> {
    let (before, _) = pair(v, w.site)?;
    let unit = v.validated_unit().ok_or(E::Unchecked)?.as_unit();
    let d = definition(unit, w.helper)?;
    let [left, right] = w.consume;
    let request = TransformRequest {
        definition: &d,
        memory: &unit.memory,
        module: d.module,
        helper: &unit.specs.helpers[w.helper as usize],
        arguments: &w.arguments,
        effect: TransformEffect::Concatenate {
            left,
            right,
            end: w.boundary,
            destination: w.produce.holder,
        },
    };
    transform::audit_product(before, &request, w.produce.instance, law, b).map_err(|error| {
        match error {
            InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget))
            | InductiveCheckError::Definition(
                crate::predicate_logic::inductive::DefinitionError::Budget,
            )
            | InductiveCheckError::Resource(crate::verifier::PredicateError::Budget) => E::Budget,
            _ => E::Physical(i, error),
        }
    })
}

//! Independent typed validation of erased helper declarations and applications.
use crate::predicate_logic::{LogicType, auxiliary::*};
use crate::*;
use std::collections::BTreeSet;

pub(crate) struct Schema<'a>(pub &'a VirUnit);
impl Definitions<VirMemoryAccess> for Schema<'_> {
    fn predicate(&self, id: u32) -> Option<(u32, &PredicateBody<VirMemoryAccess>)> {
        let p = self.0.specs.predicates().get(id as usize)?;
        Some((
            self.0
                .source_map
                .source_span_for_origin(p.origin)?
                .source
                .get(),
            p.representation.as_ref()?,
        ))
    }
}

pub(crate) fn validate(unit: &VirUnit) -> bool {
    if !replay(&unit.specs.helpers, &Schema(unit))
        || unit.specs.helper_applications.len()
            + unit
                .specs
                .predicate_actions()
                .iter()
                .filter(
                    |a| matches!(&a.kind, VirPredicateActionKind::Inductive(r) if r.uses_helper()),
                )
                .count()
            > MAX_APPLICATIONS
    {
        return false;
    }
    let mut targets = BTreeSet::new();
    for h in &unit.specs.helpers {
        if !unit
            .source_map
            .sources()
            .iter()
            .any(|s| s.id.get() == h.definition.module)
        {
            return false;
        }
        if h.definition.parameters.iter().any(|ty| match ty {
            LogicType::Address(a) | LogicType::Resource(a) => unit.memory.access(a.ty) != Some(*a),
            _ => false,
        }) {
            return false;
        }
    }
    for app in &unit.specs.helper_applications {
        let Some(h) = unit.specs.helpers.get(app.helper as usize) else {
            return false;
        };
        let function = VirFunctionId::new(app.function);
        let Some(f) = unit.runtime.functions.iter().find(|f| f.id == function) else {
            return false;
        };
        let Some(origin) = unit
            .source_map
            .origin_at(VirLocation::FunctionEntry { function })
        else {
            return false;
        };
        if unit
            .source_map
            .source_span_for_origin(origin.id)
            .is_none_or(|s| s.source.get() != h.definition.module)
        {
            return false;
        }
        let Some(abi) = unit.runtime.abis.function(function) else {
            return false;
        };
        if app.parameters.len() != h.definition.parameters.len() || !targets.insert(app.target) {
            return false;
        }
        let loop_header = if let Target::Loop(id) = app.target {
            let Some(c) = unit.specs.clause(VirSpecClauseId::new(id)) else {
                return false;
            };
            let VirSpecClauseOwner::LoopInvariant(index) = c.owner else {
                return false;
            };
            let Some(inv) = unit.specs.loop_invariants().get(index.get() as usize) else {
                return false;
            };
            if inv.function != function
                || inv.clause != c.id
                || matches!(c.origin, VirSpecClauseOrigin::InferredLoop { .. })
            {
                return false;
            }
            let Some(boundary) = &inv.boundary else {
                return false;
            };
            Some(boundary)
        } else {
            None
        };
        for (actual, expected) in app.parameters.iter().zip(&h.definition.parameters) {
            if let Some(boundary) = loop_header {
                let Some(binding) = boundary.bindings.iter().find(|b| b.local == *actual) else {
                    return false;
                };
                if !matches!(
                    (binding.ty, expected),
                    (VirType::U64, LogicType::U64) | (VirType::Bool, LogicType::Bool)
                ) {
                    return false;
                }
                continue;
            }
            let Some(binding) = abi.signature.parameters().get(*actual as usize) else {
                return false;
            };
            let actual = match binding.value() {
                VirAbiValue::Scalar { access, .. } => match unit.memory.kind(access.ty) {
                    Some(VirMemoryTypeKind::Pointer {
                        pointee,
                        kind: VirPointerKind::Raw,
                        ..
                    }) => {
                        let Some(pointee) = unit.memory.access(*pointee) else {
                            return false;
                        };
                        LogicType::Resource(pointee)
                    }
                    Some(VirMemoryTypeKind::Bool) => LogicType::Bool,
                    Some(VirMemoryTypeKind::Integer(VirIntegerType::U64)) => LogicType::U64,
                    Some(VirMemoryTypeKind::Integer(VirIntegerType::Usize)) => LogicType::Usize,
                    _ => return false,
                },
                VirAbiValue::Pointer { access, pointee }
                    if matches!(
                        unit.memory.kind(access.ty),
                        Some(VirMemoryTypeKind::Pointer {
                            kind: VirPointerKind::Own | VirPointerKind::Raw,
                            ..
                        })
                    ) =>
                {
                    LogicType::Resource(*pointee)
                }
                _ => return false,
            };
            let actual = match actual {
                LogicType::Resource(t) if h.definition.induction.is_some() => LogicType::Address(t),
                other => other,
            };
            if actual != *expected {
                return false;
            }
        }
        let target = match app.target {
            Target::Interface(i) => {
                let Some(i) = unit.specs.predicate_interfaces().get(i as usize) else {
                    return false;
                };
                if i.function != function
                    || i.ensures
                    || i.in_place
                    || i.bindings.len() != 1
                    || i.fields.iter().any(|p| !p.is_empty())
                {
                    return false;
                }
                let Some(argument) = abi
                    .signature
                    .parameters()
                    .iter()
                    .position(|p| p.parameter_slots() == [i.bindings[0].0, i.bindings[0].1])
                else {
                    return false;
                };
                if h.definition.induction.is_some() {
                    let Some(args) = i
                        .arguments
                        .inputs
                        .iter()
                        .map(|(_, input)| {
                            let crate::predicate_logic::WitnessInput::Scalar(slot) = input else {
                                return None;
                            };
                            abi.signature
                                .parameters()
                                .iter()
                                .position(|p| p.parameter_slots().first() == Some(slot))
                                .map(|x| x as u32)
                        })
                        .collect::<Option<Vec<_>>>()
                    else {
                        return false;
                    };
                    let Some(goal) = concatenation_goal(h, i.predicate.get(), args) else {
                        return false;
                    };
                    goal
                } else if matches!(
                    unit.specs
                        .predicates()
                        .get(i.predicate.get() as usize)
                        .and_then(|p| p.representation.as_ref()),
                    Some(PredicateBody::Inductive(_))
                ) {
                    let [
                        (_, crate::predicate_logic::WitnessInput::Scalar(root)),
                        (_, crate::predicate_logic::WitnessInput::Scalar(end)),
                    ] = i.arguments.inputs.as_slice()
                    else {
                        return false;
                    };
                    let parameter = |slot: &u32| {
                        abi.signature
                            .parameters()
                            .iter()
                            .position(|p| p.parameter_slots().first() == Some(slot))
                            .map(|x| x as u32)
                    };
                    let (Some(root), Some(end)) = (parameter(root), parameter(end)) else {
                        return false;
                    };
                    Claim::EmptySegment {
                        predicate: i.predicate.get(),
                        root,
                        end,
                    }
                } else {
                    Claim::Predicate {
                        predicate: i.predicate.get(),
                        argument: argument as u32,
                    }
                }
            }
            Target::Clause(i) | Target::Loop(i) => {
                let Some(c) = unit.specs.clause(VirSpecClauseId::new(i)) else {
                    return false;
                };
                if loop_header.is_none()
                    && c.owner
                        != (VirSpecClauseOwner::Contract {
                            contract: f.contract,
                            position: VirContractPosition::Requires,
                        })
                {
                    return false;
                }
                let VirSpecClauseKind::Logic { root } = c.kind else {
                    return false;
                };
                let Some(t) = unit.specs.terms().get(root.get() as usize) else {
                    return false;
                };
                let param =
                    |id: VirSpecTermId| match unit.specs.terms().get(id.get() as usize)?.kind {
                        VirSpecTermKind::Snapshot(VirSpecSnapshot::Value {
                            function: f,
                            value,
                        }) if f == function => loop_header?
                            .bindings
                            .iter()
                            .find(|b| b.head == value)
                            .map(|b| b.local),
                        VirSpecTermKind::Snapshot(VirSpecSnapshot::Parameter {
                            function: f,
                            slot,
                        }) if f == function && loop_header.is_none() => abi
                            .signature
                            .parameters()
                            .iter()
                            .position(|p| p.parameter_slots() == [slot])
                            .map(|x| x as u32),
                        _ => None,
                    };
                match t.kind {
                    VirSpecTermKind::Bool(true) => Claim::True,
                    VirSpecTermKind::Equal { left, right } => {
                        let (Some(a), Some(b)) = (param(left), param(right)) else {
                            return false;
                        };
                        Claim::Equal(a, b)
                    }
                    _ => return false,
                }
            }
        };
        if substitute(&h.definition.conclusion, &app.parameters) != Some(target) {
            return false;
        }
    }
    true
}

/// A definition used only to check a theorem has no runtime resource actions.
/// This exemption never admits an inductive call/action: all declarations are
/// subsequently replayed by `validate`, including unused ones.
pub(crate) fn declaration_only(unit: &VirUnit, predicate: VirPredicateId) -> bool {
    !unit
        .specs
        .predicate_actions()
        .iter()
        .any(|a| a.predicate == predicate)
        && !unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.predicate == predicate)
        && unit.specs.helpers.iter().any(|h| {
            matches!(&h.definition.conclusion, Claim::Spatial(c)
                    if c.segments.iter().any(|s| s.predicate == predicate.get()))
        })
}

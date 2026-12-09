//! Typed boundary descriptions only. They neither assume a package nor certify
//! a callee. Ordinary calls and exit replay independently consume them.
use super::*;
use crate::frontend::{AstFunctionClause, AstLogicalExpression, AstLogicalExpressionKind};
use crate::predicate_logic::{LogicType, WitnessArguments, WitnessInput, inductive::*};

fn input_type(expected: LogicType<HirTypeId>, actual: Option<&HirTypeKind>, root: bool) -> bool {
    match (expected, actual, root) {
        (
            LogicType::Address(p),
            Some(
                HirTypeKind::Own { pointee }
                | HirTypeKind::Reference {
                    pointee,
                    mutability: HirMutability::Mutable,
                    ..
                },
            ),
            true,
        )
        | (LogicType::Address(p), Some(HirTypeKind::RawPointer { pointee, .. }), false) => {
            p == *pointee
        }
        (LogicType::U64, Some(HirTypeKind::Integer(HirIntegerType::U64)), false)
        | (LogicType::Usize, Some(HirTypeKind::Integer(HirIntegerType::Usize)), false)
        | (LogicType::Bool, Some(HirTypeKind::Bool), false) => true,
        _ => false,
    }
}

pub(super) fn valid(
    program: &HirProgram,
    interface: &HirPredicateInterface,
    definition: &InductiveDefinition<HirTypeId>,
) -> bool {
    let Some(function) = program.function_by_id(interface.function) else {
        return false;
    };
    let [InductiveTerm::Parameter(root)] = definition.step.owns.as_slice() else {
        return false;
    };
    if (interface.in_place && !interface.ensures)
        || interface.fields != [Vec::<HirFieldId>::new()]
        || interface.parameters.len() != 1
        || !interface.arguments.values.is_empty()
        || !interface.arguments.arguments.is_empty()
        || interface.arguments.inputs.len() != definition.parameters.len()
        || interface.span.start() < function.span.start()
        || interface.span.end() > function.span.end()
    {
        return false;
    }
    interface
        .arguments
        .inputs
        .iter()
        .zip(&definition.parameters)
        .enumerate()
        .all(|(index, ((ty, input), parameter))| {
            let root = index == *root as usize;
            let actual = match input {
                WitnessInput::Scalar(index)
                    if !(root && interface.ensures && !interface.in_place) =>
                {
                    if root && interface.parameters != [index.get()] {
                        return false;
                    }
                    function.signature.parameters.get(index.index()).copied()
                }
                WitnessInput::Result(index)
                    if root
                        && interface.ensures
                        && !interface.in_place
                        && index.get() == 0
                        && interface.parameters == [0] =>
                {
                    Some(function.signature.return_type)
                }
                _ => return false,
            };
            let kind = actual.and_then(|ty| program.type_kind(ty));
            let mode = !root
                || if interface.in_place {
                    matches!(
                        kind,
                        Some(HirTypeKind::Reference {
                            mutability: HirMutability::Mutable,
                            ..
                        })
                    )
                } else if interface.ensures {
                    matches!(kind, Some(HirTypeKind::Own { .. }))
                } else {
                    true
                };
            mode && *ty == parameter.ty
                && input_type(*ty, actual.and_then(|ty| program.type_kind(ty)), root)
        })
}

impl Elaborator {
    pub(in crate::frontend::hir) fn seed_inductive_parameters(
        &mut self,
    ) -> Result<(), FrontendFailure> {
        for interface in self
            .specs
            .predicate_interfaces
            .iter()
            .filter(|i| Some(i.function) == self.current_function && !i.ensures)
        {
            if !matches!(
                self.predicates[interface.predicate.index()].representation,
                Some(crate::PredicateBody::Inductive(_))
            ) {
                continue;
            }
            let parameters = interface
                .arguments
                .inputs
                .iter()
                .map(|(_, input)| {
                    let WitnessInput::Scalar(local) = input else {
                        unreachable!("source precondition inputs");
                    };
                    *local
                })
                .collect();
            self.scopes
                .last_mut()
                .expect("parameter scope")
                .inductive_bindings
                .seed_opaque(
                    interface.predicate,
                    parameters,
                    HirLocalId::new(interface.parameters[0]),
                )
                .map_err(|message| FrontendFailure::elaboration(interface.span, message))?;
        }
        Ok(())
    }

    pub(super) fn inductive_contract(
        &mut self,
        clause: &AstFunctionClause,
        predicate: HirPredicateId,
        definition: &InductiveDefinition<HirTypeId>,
        actuals: &[AstLogicalExpression],
    ) -> Result<(), FrontendFailure> {
        let bad = |message| FrontendFailure::elaboration(clause.span, message);
        if clause.effect.is_some() || actuals.len() != definition.parameters.len() {
            return Err(bad(
                "inductive interface binding arity mismatch or unsupported effect",
            ));
        }
        let [InductiveTerm::Parameter(root)] = definition.step.owns.as_slice() else {
            return Err(bad("inductive interface requires a unique root"));
        };
        let mut inputs = Vec::new();
        let mut owner = None;
        let mut in_place = false;
        for (index, (actual, parameter)) in actuals.iter().zip(&definition.parameters).enumerate() {
            let AstLogicalExpressionKind::Value(value) = &actual.kind else {
                return Err(bad(
                    "inductive interface input must name a parameter or result",
                ));
            };
            let name = predicate_name(value)
                .ok_or_else(|| bad("inductive interface input must name a parameter or result"))?;
            let is_root = index == *root as usize;
            let (ty, input, slot) = if name == "result" {
                if !clause.ensures || !is_root {
                    return Err(bad(
                        "inductive interface result is only allowed as the ensures root",
                    ));
                }
                (
                    self.return_type,
                    WitnessInput::Result(HirLocalId::new(0)),
                    0,
                )
            } else {
                let binding = self.lookup(name, actual.span)?;
                if clause.ensures && is_root {
                    if !matches!(
                        self.type_definition(binding.value.ty).map(|t| &t.kind),
                        Some(HirTypeKind::Reference {
                            mutability: HirMutability::Mutable,
                            ..
                        })
                    ) {
                        return Err(bad(
                            "inductive interface ensures root must be the owner result or original mutable reference",
                        ));
                    }
                    in_place = true;
                }
                (
                    binding.value.ty,
                    WitnessInput::Scalar(binding.local),
                    binding.local.get(),
                )
            };
            if !input_type(
                parameter.ty,
                self.type_definition(ty).map(|t| &t.kind),
                is_root,
            ) {
                return Err(bad(
                    "inductive interface input type mismatch: root requires Own or a mutable reference and other addresses require ptr",
                ));
            }
            if is_root {
                owner = Some(slot);
            }
            inputs.push((parameter.ty, input));
        }
        self.specs.predicate_interfaces.push(HirPredicateInterface {
            predicate,
            function: self.current_function.unwrap(),
            ensures: clause.ensures,
            in_place,
            parameters: vec![owner.ok_or_else(|| bad("inductive interface requires a root"))?],
            fields: vec![vec![]],
            arguments: WitnessArguments {
                inputs,
                ..Default::default()
            },
            span: clause.span,
        });
        Ok(())
    }
}

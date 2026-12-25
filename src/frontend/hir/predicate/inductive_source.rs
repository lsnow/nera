//! Source inputs and branch-local witnesses, separate from resource matching.
//! This layer emits no proof and invents no head/tail authority. Independent VIR
//! admission limits execution to the supported local profile; CFG proves actions.
use super::*;
use crate::frontend::{
    AstLogicalExpression as L, AstLogicalExpressionKind as K, AstPredicateOperation as Op,
};
use crate::predicate_logic::{LogicType, inductive::*};
use crate::{
    InductivePredicateAction as Request, InductivePredicateActionKind as Kind,
    InductivePredicateCarrier as Carrier,
};

mod bindings;
mod transform;
pub(in crate::frontend::hir) use bindings::Bindings;

impl Elaborator {
    /// Retain untrusted requests across direct owner moves and unchanged-owner
    /// calls. Stable holders name the original package; current locals only
    /// select its proposed carrier. Resources must independently prove transfer.
    pub(in crate::frontend::hir) fn restore_inductive_binding(
        &mut self,
        destination: Option<HirLocalId>,
        value: &HirExpression,
        mut candidates: Bindings,
    ) {
        let owning = matches!(self.types[value.ty.index()].kind, HirTypeKind::Own { .. });
        let source = if let HirExpressionKind::Call(call) = &value.kind {
            // A direct borrow call leaves the owner candidates in place. This
            // retains requests only; its contract and loan return are checked independently.
            let borrowed_call = !owning
                && candidates.closed_for_call()
                && call.arguments.iter().any(|a| {
                    matches!(
                        self.types[a.ty.index()].kind,
                        HirTypeKind::Reference {
                            mutability: HirMutability::Mutable,
                            ..
                        }
                    )
                })
                && call.arguments.iter().all(|a| !contains_call(a));
            if borrowed_call {
                if let Some(scope) = self.scopes.last_mut() {
                    scope.inductive_bindings = candidates;
                }
                return;
            }
            if destination.is_none()
                || !owning
                || !call
                    .arguments
                    .iter()
                    .all(|argument| direct_local(argument).is_some())
            {
                return;
            }
            let owners: Vec<_> = call
                .arguments
                .iter()
                .filter(|argument| {
                    matches!(
                        self.types[argument.ty.index()].kind,
                        HirTypeKind::Own { .. }
                    )
                })
                .filter_map(direct_local)
                .collect();
            let [source] = owners.as_slice() else {
                return;
            };
            if !candidates.can_forward(*source) {
                return;
            }
            Some(*source)
        } else {
            // Field writes and ordinary expressions retain requests, but a
            // nested call cannot implicitly transport a package candidate.
            if contains_call(value) {
                return;
            }
            owning.then(|| direct_local(value)).flatten()
        };
        if let (Some(source), Some(destination)) = (source, destination) {
            candidates.move_owner(source, destination);
            if let HirExpressionKind::Call(call) = &value.kind
                && let [first, selector] = call.arguments.as_slice()
                && direct_local(first) == Some(source)
                && !self
                    .specs
                    .predicate_interfaces
                    .iter()
                    .any(|i| i.function == call.callee)
                && matches!(
                    self.types[selector.ty.index()].kind,
                    HirTypeKind::RawPointer { .. }
                )
            {
                candidates.mark_result(destination);
            }
        }
        if let Some(scope) = self.scopes.last_mut() {
            scope.inductive_bindings = candidates;
        }
    }

    fn inductive_action_local(
        &self,
        expression: &L,
        expected: LogicType<HirTypeId>,
    ) -> Result<HirLocalId, FrontendFailure> {
        let bad = |message| FrontendFailure::elaboration(expression.span, message);
        let K::Value(value) = &expression.kind else {
            return Err(bad("inductive action input must name a runtime local"));
        };
        let name = predicate_name(value)
            .ok_or_else(|| bad("inductive action input must name a runtime local"))?;
        self.inductive_action_name(name, expected, expression.span)
    }

    fn inductive_action_name(
        &self,
        name: &str,
        expected: LogicType<HirTypeId>,
        span: ByteSpan,
    ) -> Result<HirLocalId, FrontendFailure> {
        let bad = |message| FrontendFailure::elaboration(span, message);
        let binding = self.lookup(name, span)?;
        let actual = self.type_definition(binding.value.ty).map(|t| &t.kind);
        let valid = matches!((expected, actual),
            (LogicType::Address(p), Some(HirTypeKind::RawPointer { pointee, .. } | HirTypeKind::Own { pointee } | HirTypeKind::Reference { pointee, .. })) if p == *pointee)
            || matches!(
                (expected, actual),
                (
                    LogicType::U64,
                    Some(HirTypeKind::Integer(HirIntegerType::U64))
                ) | (
                    LogicType::Usize,
                    Some(HirTypeKind::Integer(HirIntegerType::Usize))
                ) | (LogicType::Bool, Some(HirTypeKind::Bool))
            );
        if !valid {
            return Err(bad("inductive action input type mismatch"));
        }
        Ok(binding.local)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn elaborate_inductive_action(
        &mut self,
        predicate: HirPredicateId,
        body: &InductiveDefinition<HirTypeId>,
        operation: Op,
        arguments: &[L],
        explicit: &[(String, L)],
        opened: Option<&[String]>,
        span: ByteSpan,
    ) -> Result<HirStatementKind, FrontendFailure> {
        if arguments.len() != body.parameters.len() {
            return Err(FrontendFailure::elaboration(
                span,
                "inductive action argument arity mismatch",
            ));
        }
        let parameters = arguments
            .iter()
            .zip(&body.parameters)
            .map(|(input, binder)| self.inductive_action_local(input, binder.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let InductiveTerm::Parameter(root) = body.step.owns[0] else {
            return Err(FrontendFailure::elaboration(span, "missing inductive root"));
        };
        let head = parameters[root as usize];
        if body.step.children.len() > 1 {
            // A standalone Base has a real raw result, not an invented
            // permission. Its exact root SSA selects a separate obligation.
            if matches!(
                self.types[self.locals[head.index()].ty.index()].kind,
                HirTypeKind::RawPointer { .. }
            ) {
                if root != 0
                    || !explicit.is_empty()
                    || opened.is_some()
                    || parameters.iter().any(|p| {
                        !matches!(
                            self.types[self.locals[p.index()].ty.index()].kind,
                            HirTypeKind::RawPointer { .. }
                        )
                    })
                {
                    return Err(FrontendFailure::unsupported(
                        span,
                        "standalone Base requires raw coordinates and default witnesses",
                    ));
                }
                let kind = match operation {
                    Op::Fold => Kind::Fold {
                        carrier: Carrier::Base,
                        witnesses: vec![None; body.base.witnesses.len()],
                    },
                    Op::Unfold => Kind::Unfold {
                        carrier: Carrier::Base,
                        witnesses: vec![],
                    },
                    Op::Finish => Kind::Finish {
                        head: None,
                        tail: None,
                    },
                };
                let mut seen = BTreeSet::new();
                let locals = parameters
                    .iter()
                    .copied()
                    .filter(|id| seen.insert(*id))
                    .collect();
                let id = self.specs.predicate_actions.len() as u32;
                self.specs.predicate_actions.push(HirPredicateAction {
                    id,
                    predicate,
                    function: self.current_function.unwrap(),
                    scope: self.scopes.last().unwrap().id,
                    kind: HirPredicateActionKind::Inductive(Request {
                        opened: vec![],
                        holder: head.get(),
                        parameters,
                        kind,
                    }),
                    witnesses: Default::default(),
                    span,
                });
                return Ok(HirStatementKind::Predicate { action: id, locals });
            }
            if !explicit.is_empty()
                || opened.is_some()
                || operation == Op::Finish
                || !matches!(
                    self.types[self.locals[head.index()].ty.index()].kind,
                    HirTypeKind::Own { .. }
                )
                || !body
                    .parameters
                    .iter()
                    .all(|p| matches!(p.ty, LogicType::Address(_)))
            {
                return Err(FrontendFailure::unsupported(
                    span,
                    "local composition requires a whole owner and default address witnesses",
                ));
            }
            let positions = body
                .validate_positions(
                    &super::inductive::SourceSchema(self),
                    &mut Default::default(),
                    false,
                )
                .map_err(|_| FrontendFailure::unsupported(span, "invalid descent positions"))?
                .into_iter()
                .map(|s| (s.child_field, None))
                .collect();
            let id = self.specs.predicate_actions.len() as u32;
            let mut seen = BTreeSet::new();
            let locals = parameters
                .iter()
                .copied()
                .filter(|id| seen.insert(*id))
                .collect();
            self.specs.predicate_actions.push(HirPredicateAction {
                id,
                predicate,
                function: self.current_function.unwrap(),
                scope: self.scopes.last().unwrap().id,
                kind: HirPredicateActionKind::Compose {
                    open: operation == Op::Unfold,
                    head,
                    arguments: parameters,
                    positions,
                },
                witnesses: Default::default(),
                span,
            });
            return Ok(HirStatementKind::Predicate { action: id, locals });
        }
        // This chooses a representable request, not the truth of the guard.
        // A raw address supplies no head authority, so it can only request the
        // empty constructor. Resource transfer must still establish equality.
        let same_local = match (&body.guard.left, &body.guard.right) {
            (InductiveTerm::Parameter(a), InductiveTerm::Parameter(b)) => {
                parameters[*a as usize] == parameters[*b as usize]
            }
            _ => false,
        };
        let raw_root = matches!(
            self.types[self.locals[head.index()].ty.index()].kind,
            HirTypeKind::RawPointer { .. }
        );
        let base = same_local || raw_root;
        if operation != Op::Fold && !explicit.is_empty() {
            return Err(FrontendFailure::elaboration(
                span,
                "only fold accepts explicit witnesses",
            ));
        }
        let branch = if base { &body.base } else { &body.step };
        let borrowed = matches!(
            self.types[self.locals[head.index()].ty.index()].kind,
            HirTypeKind::Reference {
                mutability: HirMutability::Mutable,
                ..
            }
        );
        if borrowed {
            self.scopes
                .last_mut()
                .unwrap()
                .inductive_bindings
                .select_borrowed(predicate, &parameters, head, root as usize)
                .map_err(|message| FrontendFailure::unsupported(span, message))?;
        }
        let holder = self
            .scopes
            .last()
            .unwrap()
            .inductive_bindings
            .action_holder(predicate, &parameters, head)
            .map_err(|message| FrontendFailure::unsupported(span, message))?;
        let branch_id = if base { BranchId::Base } else { BranchId::Step };
        let opaque = self
            .scopes
            .last()
            .unwrap()
            .inductive_bindings
            .opaque(holder);
        if opaque && (!explicit.is_empty() || opened.is_some()) {
            return Err(FrontendFailure::unsupported(
                span,
                "opaque head opening does not export or replace witnesses",
            ));
        }
        if let Some(names) = opened {
            if operation != Op::Unfold || names.len() != branch.witnesses.len() {
                return Err(FrontendFailure::elaboration(
                    span,
                    "opened binder arity mismatch",
                ));
            }
            let mut seen = BTreeSet::new();
            for name in names {
                if !seen.insert(name)
                    || self.scopes.iter().any(|s| {
                        s.bindings.contains_key(name)
                            || s.ghost_bindings.contains_key(name)
                            || s.inductive_ghost_bindings.contains_key(name)
                    })
                {
                    return Err(FrontendFailure::elaboration(
                        span,
                        "opened predicate names cannot shadow existing bindings",
                    ));
                }
            }
        }
        let mut ghost_inputs = Vec::new();
        let mut assigned = BTreeSet::new();
        let mut witnesses = vec![None; branch.witnesses.len()];
        for (name, input) in explicit {
            let (index, witness) = branch
                .witnesses
                .iter()
                .enumerate()
                .find(|(_, w)| &w.binder.name == name)
                .ok_or_else(|| {
                    FrontendFailure::elaboration(
                        input.span,
                        "unknown witness in the selected inductive branch",
                    )
                })?;
            if !assigned.insert(index) {
                return Err(FrontendFailure::elaboration(
                    input.span,
                    "duplicate existential witness",
                ));
            }
            let ghost = match &input.kind {
                K::Value(value) => predicate_name(value).and_then(|name| {
                    self.scopes
                        .iter()
                        .rev()
                        .find_map(|s| s.inductive_ghost_bindings.get(name).copied())
                }),
                _ => None,
            };
            if let Some((ty, source)) = ghost {
                if ty != witness.binder.ty
                    || source.binder != index as u32
                    || source.holder != holder
                    || source.branch != branch_id
                    || !self
                        .scopes
                        .last()
                        .unwrap()
                        .inductive_bindings
                        .live_opening(source)
                    || self.specs.predicate_actions[source.action as usize].predicate != predicate
                {
                    return Err(FrontendFailure::elaboration(
                        input.span,
                        "opened witness must name the same live package binder for refold",
                    ));
                }
                ghost_inputs.push(source);
            } else {
                witnesses[index] = Some(self.inductive_action_local(input, witness.binder.ty)?);
            }
        }
        if operation == Op::Fold
            && !opaque
            && witnesses.iter().zip(&branch.witnesses).enumerate().any(
                |(index, (actual, witness))| {
                    actual.is_none() && witness.default.is_none() && !assigned.contains(&index)
                },
            )
        {
            return Err(FrontendFailure::elaboration(
                span,
                "fold is missing an existential witness",
            ));
        }
        if !base
            && !borrowed
            && !matches!(
                self.types[self.locals[head.index()].ty.index()].kind,
                HirTypeKind::Own { .. }
            )
        {
            return Err(FrontendFailure::unsupported(
                span,
                "inductive step requires resource-checked tail selection and an Own head",
            ));
        }
        let child = body.step.children[0]
            .iter()
            .map(|term| bindings::child_local(term, body, &parameters, &witnesses))
            .collect::<Vec<_>>();
        let bindings = &mut self.scopes.last_mut().unwrap().inductive_bindings;
        if operation == Op::Fold && !base && !opaque && !borrowed && explicit.is_empty() {
            if let Some((before, _)) =
                crate::predicate_logic::auxiliary::induction::segment_shape(body)
                    .and_then(|shape| shape.predecessor)
            {
                let _ = bindings.propose_relink(predicate, holder, &parameters, before);
            } else {
                bindings.propose_local_change(predicate, holder, body, &parameters);
            }
        }
        let carrier = bindings
            .select(predicate, &parameters, head, base, &child, operation)
            .map_err(|message| FrontendFailure::unsupported(span, message))?;
        if matches!(carrier, Carrier::Opaque { .. }) {
            witnesses.clear();
        }
        let kind = match operation {
            Op::Fold => Kind::Fold { carrier, witnesses },
            Op::Unfold => Kind::Unfold {
                carrier,
                witnesses: if base { vec![] } else { witnesses },
            },
            Op::Finish => Kind::Finish {
                head: match carrier {
                    Carrier::Base => None,
                    Carrier::Step { head, .. } | Carrier::Opaque { head, .. } => Some(head),
                },
                tail: bindings.finish_tail(holder, carrier),
            },
        };
        let request = Request {
            opened: ghost_inputs,
            holder,
            parameters,
            kind,
        };
        let mut locals = request.values();
        let mut seen = BTreeSet::new();
        locals.retain(|id| seen.insert(*id));
        if self.specs.predicate_actions.len() >= 4096 {
            return Err(FrontendFailure::unsupported(
                span,
                "predicate effect budget exceeded",
            ));
        }
        let id = self.specs.predicate_actions.len() as u32;
        let function = self.current_function.ok_or_else(|| {
            FrontendFailure::elaboration(span, "predicate effect outside function")
        })?;
        self.scopes
            .last_mut()
            .unwrap()
            .inductive_bindings
            .record(id, predicate, head, &request, child);
        if let Some(names) = opened {
            for (index, (name, witness)) in names.iter().zip(&branch.witnesses).enumerate() {
                self.scopes
                    .last_mut()
                    .unwrap()
                    .inductive_ghost_bindings
                    .insert(
                        name.clone(),
                        (
                            witness.binder.ty,
                            crate::InductiveOpenedInput {
                                action: id,
                                holder,
                                branch: branch_id,
                                binder: index as u32,
                            },
                        ),
                    );
            }
        }
        self.specs.predicate_actions.push(HirPredicateAction {
            id,
            predicate,
            function,
            scope: self.scopes.last().unwrap().id,
            kind: HirPredicateActionKind::Inductive(request),
            witnesses: Default::default(),
            span,
        });
        Ok(HirStatementKind::Predicate { action: id, locals })
    }
}

fn contains_call(value: &HirExpression) -> bool {
    struct Calls(bool);
    impl<'h> super::super::visit::HirVisitor<'h> for Calls {
        fn visit_expression(&mut self, value: &'h HirExpression) {
            if matches!(value.kind, HirExpressionKind::Call(_)) {
                self.0 = true;
            }
            super::super::visit::walk_expression(self, value);
        }
    }
    use super::super::visit::HirVisitor;
    let mut calls = Calls(false);
    calls.visit_expression(value);
    calls.0
}

#[cfg(test)]
mod tests;

fn direct_local(value: &HirExpression) -> Option<HirLocalId> {
    let HirExpressionKind::Read { place, .. } = &value.kind else {
        return None;
    };
    let HirPlaceBase::Local(local) = place.base;
    place.projections.is_empty().then_some(local)
}

//! Resolve the private binder and operation names once. Downstream passes
//! use nominal IDs and formal positions, never spelling or textual offsets.
use super::*;
use crate::{frontend::parser::protocol::Declaration, predicate_logic::protocol::*};
use std::collections::{BTreeMap, BTreeSet};
use visit::{HirVisitor, walk_expression, walk_place};

type Op = Operation<HirFunctionId, ByteSpan>;
fn signature(
    types: &[HirTypeDefinition],
    owner: HirTypeId,
    f: &HirFunction,
    op: &Op,
) -> Option<()> {
    let kind = |id: HirTypeId| match types.get(id.index())?.kind {
        HirTypeKind::Own { pointee } if pointee == owner => Some(Carrier::Owner),
        HirTypeKind::Reference {
            pointee,
            mutability: HirMutability::Mutable,
            ..
        } if pointee == owner => Some(Carrier::Loan),
        HirTypeKind::Integer(HirIntegerType::U64) => Some(Carrier::Word),
        HirTypeKind::Bool => Some(Carrier::Bool),
        _ => None,
    };
    let args = f
        .signature
        .parameters
        .iter()
        .copied()
        .map(kind)
        .collect::<Option<Vec<_>>>()?;
    op.typed(&args, kind(f.signature.return_type)?)
        .then_some(())
}

pub(super) fn declare(
    t: &mut HirProgramTables,
    module: HirModuleId,
    d: &Declaration,
) -> Result<(), FrontendFailure> {
    let err = |span| {
        FrontendFailure::elaboration(
            span,
            "invalid private protocol representation or resource position",
        )
    };
    let owner = t
        .types
        .iter()
        .find(|ty| {
            ty.name.as_ref() == Some(&d.ty)
                && ty.opaque.is_none_or(|m| m == module)
                && matches!(ty.kind, HirTypeKind::Struct { .. })
        })
        .ok_or_else(|| err(d.span))?
        .id;
    let field = t
        .fields
        .iter()
        .find(|x| x.owner == owner && x.name == d.field)
        .ok_or_else(|| err(d.span))?;
    let mut operations = vec![];
    for op in &d.operations {
        let bad = || err(op.span);
        let f = t
            .functions
            .iter()
            .find(|f| f.module == module && f.name == op.name)
            .ok_or_else(bad)?;
        let body = f.body().ok_or_else(bad)?;
        let product = |atoms: &[(String, String)]| {
            atoms
                .iter()
                .map(|(name, place)| {
                    let role = if name == "owns" {
                        Role::Original
                    } else if name == &d.states[0] {
                        Role::Empty
                    } else if name == &d.states[1] {
                        Role::Registered
                    } else if name == &d.fragment {
                        Role::Fragment
                    } else {
                        return Err(bad());
                    };
                    let position = if place == "result" {
                        Position::Result
                    } else {
                        Position::Parameter(
                            body.parameters
                                .iter()
                                .position(|id| body.locals[id.index()].name == *place)
                                .ok_or_else(bad)?,
                        )
                    };
                    Ok(Atom { role, position })
                })
                .collect::<Result<Vec<_>, _>>()
        };
        let operation = Operation {
            function: f.id,
            requires: product(&op.requires)?,
            ensures: product(&op.ensures)?,
            origin: op.span,
        };
        signature(&t.types, owner, f, &operation).ok_or_else(bad)?;
        operations.push(operation);
    }
    let p = Protocol {
        name: d.name.clone(),
        states: d.states.clone(),
        fragment: d.fragment.clone(),
        owner,
        field: field.id,
        words: d.words,
        origin: d.span,
        operations,
    };
    if !p.well_formed() {
        return Err(err(d.span));
    }
    let caller = &t.functions[t.entry_function.index()];
    if !p.operations.iter().any(|o| o.function == caller.id)
        && !caller
            .body()
            .is_some_and(|body| linear_uses(body, &p.operations))
    {
        return Err(FrontendFailure::elaboration(
            caller.span,
            "each linear result must be bound once and consumed at its declared call position",
        ));
    }
    for op in &p.operations {
        let f = &t.functions[op.function.index()];
        if !f.body().is_some_and(|body| formal_uses(body, op)) {
            return Err(FrontendFailure::elaboration(
                f.span,
                "a linear parameter cannot be copied into another binding",
            ));
        }
    }
    t.specs.protocol = Some(p);
    Ok(())
}

pub(super) fn validate(h: &HirProgram) -> bool {
    let Some(p) = &h.specs().protocol else {
        return true;
    };
    let Some(field) = h.field(p.field) else {
        return false;
    };
    let inside = crate::diagnostic::span_contains;
    let Some(module) = p
        .operations
        .first()
        .and_then(|o| h.function_by_id(o.function))
        .and_then(|f| h.module(f.module))
    else {
        return false;
    };
    let public = p.has_factory();
    let provider = p
        .operations
        .iter()
        .any(|o| o.function == h.entry_function_id());
    let visibility = if public {
        HirVisibility::Public
    } else {
        HirVisibility::Private
    };
    (if public {
        p.complete()
            && h.type_definition(p.owner)
                .is_some_and(|t| t.opaque == Some(module.id))
            && (provider && h.modules().len() == 1
                || !provider && h.modules().len() == 2 && module.id != h.entry_module_id())
    } else {
        !provider && h.modules().len() == 1
    }) && p.well_formed()
        && inside(module.span, p.origin)
        && field.owner == p.owner
        && matches!(h.type_kind(p.owner), Some(HirTypeKind::Struct { .. }))
        && matches!(
            h.type_kind(field.ty),
            Some(HirTypeKind::Integer(HirIntegerType::U64))
        )
        && p.operations.len() + usize::from(!provider) == h.functions().len()
        && p.operations.iter().all(|op| {
            inside(p.origin, op.origin)
                && h.function_by_id(op.function).is_some_and(|f| {
                    f.module == module.id
                        && f.visibility == visibility
                        && f.body().is_some_and(|body| formal_uses(body, op))
                        && signature(h.types(), p.owner, f, op).is_some()
                })
        })
        && (provider
            || h.entry_function().visibility == HirVisibility::Private
                && h.entry_function()
                    .body()
                    .is_some_and(|body| linear_uses(body, &p.operations)))
}

// A runtime word may be Copy. Its linear use may not be silently erased
// by lowering two `let` bindings to the very same SSA operand.
fn linear_uses(body: &HirBody, ops: &[Op]) -> bool {
    let by_id: BTreeMap<_, _> = ops.iter().map(|o| (o.function, o)).collect();
    let mut check = Uses::default();
    let mut direct = BTreeSet::new();
    // A result may be discharged in mutually exclusive arms. Only check
    // syntactic use here; the production CFG checks each actual continuation.
    let mut blocks = vec![&body.root];
    while let Some(block) = blocks.pop() {
        let mut consumed = BTreeSet::new();
        for s in &block.statements {
            use HirStatementKind as S;
            let (local, value) = match &s.kind {
                S::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    blocks.push(then_block);
                    blocks.extend(else_block);
                    continue;
                }
                S::While { body: block, .. } | S::Block { block } => {
                    blocks.push(block);
                    continue;
                }
                S::Let { local, value } => (local, value),
                _ => continue,
            };
            let HirExpressionKind::Call(call) = &value.kind else {
                continue;
            };
            let Some(op) = by_id.get(&call.callee) else {
                return false;
            };
            direct.insert(value.id);
            if op.produces(Role::Fragment) {
                if body.locals.get(local.index()).is_none_or(|l| l.mutable) {
                    return false;
                }
                check.linear.insert(*local);
            }
            if let Some(i) = op.at(Role::Fragment) {
                let Some(HirExpression {
                    kind: HirExpressionKind::Read { place, .. },
                    ..
                }) = call.arguments.get(i)
                else {
                    return false;
                };
                let HirPlaceBase::Local(id) = place.base;
                if !place.projections.is_empty()
                    || !check.linear.contains(&id)
                    || !consumed.insert(id)
                {
                    return false;
                }
                check.allowed.insert(place.id);
            }
        }
        check.consumed.extend(consumed);
    }
    check.visit_block(&body.root);
    check.valid() && direct == check.calls
}
fn formal_uses(body: &HirBody, op: &Op) -> bool {
    let Some(i) = op.at(Role::Fragment) else {
        return true;
    };
    let Some(&formal) = body.parameters.get(i) else {
        return false;
    };
    let mut uses = Uses {
        allow_return: op.produces(Role::Fragment),
        ..Uses::default()
    };
    uses.linear.insert(formal);
    // A direct tail call can pass the same fragment on. No intermediate
    // binding, projection, second use or call to another function is erased.
    if uses.allow_return {
        uses.tail = Some((op.function, i));
    }
    uses.visit_block(&body.root);
    !uses.illegal
}
#[derive(Default)]
struct Uses {
    allow_return: bool,
    tail: Option<(HirFunctionId, usize)>,
    linear: BTreeSet<HirLocalId>,
    consumed: BTreeSet<HirLocalId>,
    allowed: BTreeSet<HirNodeId>,
    calls: BTreeSet<HirNodeId>,
    illegal: bool,
}
impl Uses {
    fn valid(&self) -> bool {
        !self.illegal && self.consumed == self.linear && self.allowed.is_empty()
    }
}
impl<'a> HirVisitor<'a> for Uses {
    fn visit_statement(&mut self, s: &'a HirStatement) {
        if self.allow_return
            && let HirStatementKind::Return {
                value:
                    Some(HirExpression {
                        kind: HirExpressionKind::Read { place, .. },
                        ..
                    }),
            } = &s.kind
            && place.projections.is_empty()
        {
            self.allowed.insert(place.id);
        }
        if let Some((function, i)) = self.tail
            && let HirStatementKind::Return {
                value:
                    Some(HirExpression {
                        kind: HirExpressionKind::Call(call),
                        ..
                    }),
            } = &s.kind
            && call.callee == function
            && let Some(HirExpression {
                kind: HirExpressionKind::Read { place, .. },
                ..
            }) = call.arguments.get(i)
            && place.projections.is_empty()
        {
            self.allowed.insert(place.id);
        }
        visit::walk_statement(self, s);
    }
    fn visit_place(&mut self, p: &'a HirPlace) {
        let HirPlaceBase::Local(id) = p.base;
        if self.linear.contains(&id) && !self.allowed.remove(&p.id) {
            self.illegal = true
        }
        walk_place(self, p)
    }
    fn visit_expression(&mut self, e: &'a HirExpression) {
        if matches!(e.kind, HirExpressionKind::Call(_)) {
            self.calls.insert(e.id);
        }
        walk_expression(self, e)
    }
}

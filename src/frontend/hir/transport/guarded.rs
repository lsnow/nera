//! A complete, guarded change of parent. Infer both ends or neither.
//! The saved address remains raw; only the two backlink destinations use
//! the temporary recovered owner. VIR must still prove all four paths.
use super::*;
use AstStatementKind as S;
use HirExpressionKind as H;

pub(in crate::frontend::hir) enum Demand {
    Recursive(Tail),
    CheckDestination(Transfer),
    MoveBranch(Transfer),
}

pub(in crate::frontend::hir) struct Transfer {
    source: HirLocalId,
    target: HirLocalId,
    child: HirLocalId,
}

impl Elaborator {
    pub(in crate::frontend::hir) fn demand(
        &self,
        prefix: &[HirStatement],
        next: &AstStatement,
    ) -> Option<Demand> {
        self.tail_candidate(prefix, next)
            .map(Demand::Recursive)
            .or_else(|| {
                self.transfer_candidate(prefix, next)
                    .map(Demand::CheckDestination)
            })
    }

    // This is a filter for proposals and diagnostics, not an ABI proof.
    pub(in crate::frontend::hir) fn transfer_pointee(&self) -> Option<HirTypeId> {
        let signature = &self.function_declarations[self.current_function?.index()].signature;
        let [a, b] = signature.parameters.as_slice() else {
            return None;
        };
        let HirTypeKind::Own { pointee } = self.types[a.index()].kind else {
            return None;
        };
        let HirTypeKind::Struct { fields } = &self.types[self.return_type.index()].kind else {
            return None;
        };
        let [decl] = self.predicates.as_slice() else {
            return None;
        };
        let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
            return None;
        };
        (a == b
            && fields.len() == 2
            && fields.iter().all(|id| self.fields[id.index()].ty == *a)
            && body.step.children.len() > 1)
            .then_some(pointee)
    }

    fn transfer_candidate(&self, prefix: &[HirStatement], next: &AstStatement) -> Option<Transfer> {
        // Never complete a partial hand-written operation. The four immutable
        // inputs (null, target address and two reads) must form the full prefix.
        let S::If {
            condition: outer,
            then_block,
            else_block: None,
        } = &next.kind
        else {
            return None;
        };
        let [inner] = then_block.statements.as_slice() else {
            return None;
        };
        let S::If {
            condition: inner,
            then_block,
            else_block: None,
        } = &inner.kind
        else {
            return None;
        };
        let [disconnect, clear, set, link] = then_block.statements.as_slice() else {
            return None;
        };
        if self.scopes.len() != 1 || prefix.len() != 4 {
            return None;
        }
        let pointee = self.transfer_pointee()?;
        let [decl] = self.predicates.as_slice() else {
            return None;
        };
        let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
            return None;
        };
        let positions = body
            .validate_positions(&SourceSchema(self), &mut Default::default(), false)
            .ok()?;
        if positions.len() < 2 || positions[0].pointee != pointee {
            return None;
        }
        let HirTypeKind::Struct { fields } = &self.types[pointee.index()].kind else {
            return None;
        };
        let named = |v: &AstExpression| {
            let AstExpressionKind::Name(name) = &v.kind else {
                return None;
            };
            Some(self.lookup(name, v.span).ok()?.local)
        };
        let guard = |v: &AstExpression, expected| {
            let AstExpressionKind::Compare {
                predicate,
                left,
                right,
                ..
            } = &v.kind
            else {
                return None;
            };
            if *predicate != expected {
                return None;
            }
            Some((named(left)?, named(right)?))
        };
        let (child, nil) = guard(outer, AstIntegerPredicate::NotEqual)?;
        let (slot, end) = guard(inner, AstIntegerPredicate::Equal)?;
        let definition = |id: HirLocalId| {
            if self.locals[id.index()].mutable {
                return None;
            }
            prefix.iter().find_map(|s| match &s.kind {
                HirStatementKind::Let { local, value } if *local == id => Some(&value.kind),
                _ => None,
            })
        };
        if nil != end || !matches!(definition(nil)?, H::NullPointer) {
            return None;
        }
        let descent = |id| {
            let H::Read { place, .. } = definition(id)? else {
                return None;
            };
            let (owner, member) = field(place)?;
            positions
                .iter()
                .any(|p| fields.get(p.child_field as usize) == Some(&member))
                .then_some((owner, member))
        };
        let (source, from) = descent(child)?;
        let (target, to) = descent(slot)?;
        if source.index() != 0 || target.index() != 1 {
            return None;
        }
        let store = |s: &AstStatement| {
            let S::Assign { destination, value } = &s.kind else {
                return None;
            };
            let [AstPlaceProjection::Field { name, .. }] = destination.projections.as_slice()
            else {
                return None;
            };
            let member = *fields
                .iter()
                .find(|id| self.fields[id.index()].name == *name)?;
            Some((
                self.lookup(&destination.base, destination.span).ok()?.local,
                member,
                named(value)?,
            ))
        };
        let (base, back, address) = store(set)?;
        let H::RawAddress { place, .. } = definition(address)? else {
            return None;
        };
        if place.base != HirPlaceBase::Local(target)
            || !matches!(place.projections.as_slice(), [p] if p.kind==HirProjectionKind::Dereference)
            || store(disconnect)? != (source, from, nil)
            || base != child
            || store(clear)? != (child, back, nil)
            || store(link)? != (target, to, child)
        {
            return None;
        }
        use InductiveTerm::{Field, Parameter};
        let [relation] = body.step.relations.as_slice() else {
            return None;
        };
        let ((Field { root: 0, field }, Parameter(2)) | (Parameter(2), Field { root: 0, field })) =
            (&relation.left, &relation.right)
        else {
            return None;
        };
        (relation.equal && fields.get(*field as usize) == Some(&back)).then_some(Transfer {
            source,
            target,
            child,
        })
    }

    pub(in crate::frontend::hir) fn elaborate_demand(
        &mut self,
        demand: Demand,
        statements: &[AstStatement],
    ) -> Result<Vec<HirStatement>, FrontendFailure> {
        let branch = match demand {
            Demand::Recursive(tail) => return self.elaborate_tail(tail, statements),
            Demand::CheckDestination(transfer) => {
                return Ok(vec![self.elaborate_statement(
                    &statements[0],
                    Some(Demand::MoveBranch(transfer)),
                )?]);
            }
            Demand::MoveBranch(transfer) => transfer,
        };
        let [disconnect, clear, set, link] = statements else {
            unreachable!("validated transfer arm")
        };
        let hidden = "$recovered";
        let local = self.declare_local(
            hidden,
            false,
            SemanticValue {
                ty: self.locals[branch.source.index()].ty,
                allocation: None,
            },
            disconnect.span,
        )?;
        let mut result = vec![
            HirStatement {
                id: node_identity::UNASSIGNED_NODE_ID,
                span: disconnect.span,
                kind: HirStatementKind::DetachOwner {
                    inferred: true,
                    parent: branch.source,
                    pointer: branch.child,
                    local,
                },
            },
            self.elaborate_statement(disconnect, None)?,
        ];
        for write in [clear, set] {
            let mut write = write.clone();
            let S::Assign { destination, .. } = &mut write.kind else {
                unreachable!("validated direct store")
            };
            destination.base = hidden.into();
            result.push(self.elaborate_statement(&write, None)?);
        }
        result.push(self.elaborate_statement(link, None)?);
        result.push(HirStatement {
            id: node_identity::UNASSIGNED_NODE_ID,
            span: link.span,
            kind: HirStatementKind::AttachOwner {
                inferred: true,
                parent: branch.target,
                child: local,
            },
        });
        Ok(result)
    }
}

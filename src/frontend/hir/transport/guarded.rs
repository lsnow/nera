//! A complete, guarded change of parent. Infer both ends or neither.
//! The saved address remains raw; only the two backlink destinations use
//! the temporary recovered owner. VIR must still prove all four paths.
use super::*;
use AstStatementKind as S;
use HirExpressionKind as H;

pub(in crate::frontend::hir) enum Demand {
    Recursive(Tail),
    CheckInner(Transfer),
    MoveBranch(Transfer),
}

pub(in crate::frontend::hir) struct Transfer {
    source: HirLocalId,
    target: HirLocalId,
    child: HirLocalId,
    inner: usize,
    writes: [usize; 4],
}

impl Elaborator {
    pub(in crate::frontend::hir) fn demand(
        &self,
        prefix: &[HirStatement],
        next: &AstStatement,
        suffix: &[AstStatement],
    ) -> Option<Demand> {
        self.tail_candidate(prefix, next)
            .map(Demand::Recursive)
            .or_else(|| {
                self.transfer_candidate(prefix, next, suffix)
                    .map(Demand::CheckInner)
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

    fn transfer_candidate(
        &self,
        prefix: &[HirStatement],
        next: &AstStatement,
        suffix: &[AstStatement],
    ) -> Option<Transfer> {
        let S::If {
            condition: outer,
            then_block,
            else_block: None,
        } = &next.kind
        else {
            return None;
        };
        if self.scopes.len() != 1 {
            return None;
        }
        let pointee = self.transfer_pointee()?;
        // Do not complete an explicit operation on either side of the arm.
        let [exit] = self.anchors(suffix)?;
        if exit + 1 != suffix.len() || !matches!(suffix[exit].kind, S::Return { .. }) {
            return None;
        }
        let [inner_index] = self.anchors(&then_block.statements)?;
        let inner = &then_block.statements[inner_index];
        let S::If {
            condition: inner,
            then_block,
            else_block: None,
        } = &inner.kind
        else {
            return None;
        };
        let writes = self.anchors(&then_block.statements)?;
        let [disconnect, clear, set, link] = writes.map(|i| &then_block.statements[i]);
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
        // Classify by the true-edge facts rather than nesting or operand order.
        let a = self.transport_test(prefix, outer)?;
        let b = self.transport_test(prefix, inner)?;
        let (present, vacant) = match (a.equal, b.equal) {
            (false, true) => (a, b),
            (true, false) => (b, a),
            _ => return None,
        };
        let definition = |id| self.definition(prefix, id);
        let nil = [present.left, present.right]
            .into_iter()
            .find(|id| matches!(definition(*id), Some(H::NullPointer)))?;
        let child = present.other(nil)?;
        let slot = vacant.other(nil)?;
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
        // Both must be distinct owner parameters. Public delivery order is
        // checked at issuance, not inferred from which parameter was read.
        if source == target || source.index() >= 2 || target.index() >= 2 {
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
                self.named_operand(value)?,
            ))
        };
        let (base, back, address) = store(set)?;
        // The entire prefix must be accounted for. Never skip calls, aliases,
        // writes, or user transports merely because their results look unused.
        let inputs = [nil, child, slot, address];
        if !prefix.iter().all(|s| {
            s.transport_literal(&self.locals)
                || a.defines(s)
                || b.defines(s)
                || matches!(s.kind,HirStatementKind::Let{local,..} if inputs.contains(&local))
        }) {
            return None;
        }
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
            inner: inner_index,
            writes,
        })
    }

    pub(in crate::frontend::hir) fn elaborate_demand(
        &mut self,
        demand: Demand,
        statements: &[AstStatement],
    ) -> Result<Vec<HirStatement>, FrontendFailure> {
        let branch = match demand {
            Demand::Recursive(tail) => return self.elaborate_tail(tail, statements),
            Demand::CheckInner(transfer) => {
                let (before, rest) = statements.split_at(transfer.inner);
                let mut out = Vec::with_capacity(statements.len());
                for s in before {
                    out.push(self.elaborate_statement(s, None)?);
                }
                out.push(self.elaborate_statement(&rest[0], Some(Demand::MoveBranch(transfer)))?);
                for s in &rest[1..] {
                    out.push(self.elaborate_statement(s, None)?);
                }
                return Ok(out);
            }
            Demand::MoveBranch(transfer) => transfer,
        };
        let [take, clear, set, put] = branch.writes;
        let disconnect = &statements[take];
        let mut result = Vec::with_capacity(statements.len() + 2);
        for s in &statements[..take] {
            result.push(self.elaborate_statement(s, None)?);
        }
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
        result.push(HirStatement {
            id: node_identity::UNASSIGNED_NODE_ID,
            span: disconnect.span,
            kind: HirStatementKind::DetachOwner {
                inferred: true,
                parent: branch.source,
                pointer: branch.child,
                local,
            },
        });
        for (offset, s) in statements[take..=put].iter().enumerate() {
            let i = take + offset;
            if i == clear || i == set {
                let mut write = s.clone();
                let S::Assign { destination, .. } = &mut write.kind else {
                    unreachable!("validated direct store")
                };
                destination.base = hidden.into();
                result.push(self.elaborate_statement(&write, None)?);
            } else {
                result.push(self.elaborate_statement(s, None)?);
            }
        }
        result.push(HirStatement {
            id: node_identity::UNASSIGNED_NODE_ID,
            span: statements[put].span,
            kind: HirStatementKind::AttachOwner {
                inferred: true,
                parent: branch.target,
                child: local,
            },
        });
        for s in &statements[put + 1..] {
            result.push(self.elaborate_statement(s, None)?);
        }
        Ok(result)
    }
}

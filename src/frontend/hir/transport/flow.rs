//! Local provenance for transport candidates. The only transparent bindings
//! are fresh scalar literals. They stay in the tree and execute in order.
use super::*;

impl HirStatement {
    pub(in crate::frontend) fn transport_literal(&self, locals: &[HirLocal]) -> bool {
        let HirStatementKind::Let { local, value } = &self.kind else {
            return false;
        };
        !locals[local.index()].mutable
            && matches!(
                value.kind,
                HirExpressionKind::Bool(_) | HirExpressionKind::Integer(_)
            )
    }
}

/// Actual operand identities, including when a comparison was named first.
#[derive(Clone, Copy)]
pub(super) struct Test {
    pub equal: bool,
    pub left: HirLocalId,
    pub right: HirLocalId,
    label: Option<HirLocalId>,
}
impl Test {
    pub fn other(self, id: HirLocalId) -> Option<HirLocalId> {
        match (self.left == id, self.right == id) {
            (true, false) => Some(self.right),
            (false, true) => Some(self.left),
            _ => None,
        }
    }
    pub fn defines(self, s: &HirStatement) -> bool {
        matches!(s.kind, HirStatementKind::Let { local, .. } if Some(local) == self.label)
    }
}
fn operand(e: &HirExpression) -> Option<HirLocalId> {
    let HirExpressionKind::Read {
        place,
        mode: HirUseMode::Copy,
    } = &e.kind
    else {
        return None;
    };
    let HirPlaceBase::Local(id) = place.base;
    place.projections.is_empty().then_some(id)
}
impl Elaborator {
    pub(super) fn definition<'a>(
        &self,
        prefix: &'a [HirStatement],
        id: HirLocalId,
    ) -> Option<&'a HirExpressionKind> {
        if self.locals[id.index()].mutable {
            return None;
        }
        prefix.iter().rev().find_map(|s| match &s.kind {
            HirStatementKind::Let { local, value } if *local == id => Some(&value.kind),
            _ => None,
        })
    }
    pub(super) fn named_operand(&self, e: &AstExpression) -> Option<HirLocalId> {
        let AstExpressionKind::Name(name) = &e.kind else {
            return None;
        };
        Some(self.lookup(name, e.span).ok()?.local)
    }
    pub(super) fn transport_test(
        &self,
        prefix: &[HirStatement],
        e: &AstExpression,
    ) -> Option<Test> {
        let test = match &e.kind {
            AstExpressionKind::Compare {
                predicate,
                left,
                right,
                ..
            } => Test {
                equal: match predicate {
                    AstIntegerPredicate::Equal => true,
                    AstIntegerPredicate::NotEqual => false,
                    _ => return None,
                },
                left: self.named_operand(left)?,
                right: self.named_operand(right)?,
                label: None,
            },
            AstExpressionKind::Name(_) => {
                let id = self.named_operand(e)?;
                let HirExpressionKind::Compare {
                    predicate,
                    left,
                    right,
                    ..
                } = self.definition(prefix, id)?
                else {
                    return None;
                };
                Test {
                    equal: match predicate {
                        HirIntegerPredicate::Equal => true,
                        HirIntegerPredicate::NotEqual => false,
                        _ => return None,
                    },
                    left: operand(left)?,
                    right: operand(right)?,
                    label: Some(id),
                }
            }
            _ => return None,
        };
        (!self.locals[test.left.index()].mutable && !self.locals[test.right.index()].mutable)
            .then_some(test)
    }

    // An inner binding must not shadow any operand resolved in the enclosing
    // scope. Ordinary elaboration still checks types and duplicate locals.
    pub(super) fn anchors<const N: usize>(
        &self,
        statements: &[AstStatement],
    ) -> Option<[usize; N]> {
        let mut indices = [0; N];
        let mut used = 0;
        for (i, s) in statements.iter().enumerate() {
            if let AstStatementKind::Let {
                name,
                mutable: false,
                value,
                ..
            } = &s.kind
                && matches!(
                    value.kind,
                    AstExpressionKind::Bool(_) | AstExpressionKind::Integer { .. }
                )
                && !self
                    .scopes
                    .iter()
                    .any(|scope| scope.bindings.contains_key(name))
            {
                continue;
            }
            *indices.get_mut(used)? = i;
            used += 1;
        }
        (used == N).then_some(indices)
    }
}

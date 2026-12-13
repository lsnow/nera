//! Bind the bounded spatial helper grammar; ordinary expressions are unchanged.
use super::*;
use crate::frontend::AstExpression;
use crate::predicate_logic::auxiliary::induction::{Decomposition, Outside, Segment, SpatialClaim};

impl Elaborator {
    pub(super) fn induction_claim(&self, names: &[&str], e: &L) -> Result<Claim, FrontendFailure> {
        let bad = || {
            FrontendFailure::unsupported(
                e.span,
                "inductive auxiliary claims require separated segments and an explicit outside or decomposes premise",
            )
        };
        let parameter = |e: &AstExpression| match &e.kind {
            AstExpressionKind::Name(n) => names.iter().position(|p| *p == n).map(|i| i as u32),
            _ => None,
        };
        let segment = |e: &AstExpression| {
            let AstExpressionKind::Call { callee, arguments } = &e.kind else {
                return None;
            };
            Some(Segment {
                predicate: self.predicate_names.get(&self.key(callee))?.get(),
                arguments: arguments.iter().map(&parameter).collect::<Option<_>>()?,
            })
        };
        let (resources, outside, decomposition) = match &e.kind {
            K::Binary {
                operator: crate::Punctuation::LogicalAnd,
                left,
                right,
            } => {
                let K::Value(v) = &right.kind else {
                    return Err(bad());
                };
                let AstExpressionKind::Call { callee, arguments } = &v.kind else {
                    return Err(bad());
                };
                match (callee.as_str(), arguments.as_slice()) {
                    ("outside", [resource, address]) => (
                        left.as_ref(),
                        Some(Outside {
                            segment: segment(resource).ok_or_else(bad)?,
                            address: parameter(address).ok_or_else(bad)?,
                        }),
                        None,
                    ),
                    ("decomposes", [whole, cut]) | ("decomposes", [whole, cut, _]) => (
                        left.as_ref(),
                        None,
                        Some(Decomposition {
                            whole: segment(whole).ok_or_else(bad)?,
                            cut: parameter(cut).ok_or_else(bad)?,
                            predecessor: arguments
                                .get(2)
                                .map(|p| parameter(p).ok_or_else(bad))
                                .transpose()?,
                        }),
                    ),
                    _ => return Err(bad()),
                }
            }
            _ => (e, None, None),
        };
        let expressions = match &resources.kind {
            K::Binary {
                operator: crate::Punctuation::Star,
                left,
                right,
            } => vec![left.as_ref(), right.as_ref()],
            _ => vec![resources],
        };
        let segments = expressions
            .into_iter()
            .map(|e| {
                let K::Value(v) = &e.kind else {
                    return Err(bad());
                };
                segment(v).ok_or_else(bad)
            })
            .collect::<Result<_, _>>()?;
        Ok(Claim::Spatial(SpatialClaim {
            segments,
            outside,
            decomposition,
        }))
    }
}

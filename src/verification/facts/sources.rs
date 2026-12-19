use super::*;
use crate::{
    ResourceObligationKind as K, VirPredicateAction, VirPredicateInterface, VirSpecClause,
    VirSpecClauseId,
};

/// Do not flatten sites or assume that case ordinals match between instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactSourceScope {
    Query { edge: Option<u8>, query: usize },
    Provenance { outcome: usize },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactSourceGroup<'a> {
    pub site: VerifierFinding,
    pub case: usize,
    pub scope: FactSourceScope,
    /// Structural dependencies, not a set of sufficient proof premises.
    pub candidates: &'a [VerifierFinding],
    pub truncated: bool,
}
impl VerifierDiagnostic {
    pub fn fact_sources(&self) -> impl Iterator<Item = FactSourceGroup<'_>> {
        self.relation_queries()
            .iter()
            .map(|q| FactSourceGroup {
                site: q.finding,
                case: q.case_ordinal,
                scope: FactSourceScope::Query {
                    edge: q.edge_ordinal,
                    query: q.query_ordinal,
                },
                candidates: &q.sources,
                truncated: q.sources_truncated,
            })
            .chain(self.provenance_notes().iter().map(|p| FactSourceGroup {
                site: self.finding(),
                case: p.case_ordinal,
                scope: FactSourceScope::Provenance {
                    outcome: p.outcome_ordinal,
                },
                candidates: &p.sources,
                truncated: p.sources_truncated,
            }))
    }
    /// Direct declaration reference, scoped to the unit that produced this
    /// diagnostic. Unlike a candidate source, this ID comes from the check.
    pub fn checked_clause(&self) -> Option<VirSpecClauseId> {
        match self.check() {
            DiagnosticCheck::Resource(o) => match o.kind() {
                K::CallContractPrecondition { clause, .. } => Some(clause),
                _ => None,
            },
            DiagnosticCheck::EntryRequirement(id)
            | DiagnosticCheck::Postcondition(id)
            | DiagnosticCheck::Frame { clause: id, .. } => Some(*id),
            DiagnosticCheck::Proof { .. } => None,
        }
    }
}

/// Written and inferred declarations, not evidence that a clause was proved.
/// `VirSpecClauseOwner` separates requirements, results, loop checks, proofs
/// and explicit trust; `origin` distinguishes written and inferred clauses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactDeclaration<'a> {
    Clause(&'a VirSpecClause),
    Interface(&'a VirPredicateInterface),
    Action(&'a VirPredicateAction),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClauseSource<'a> {
    pub declaration: FactDeclaration<'a>,
    pub origin: VirOriginId,
    pub position: Option<VirSourceSpan>,
}
impl VerificationPreview {
    pub fn fact_declarations(&self) -> Option<impl Iterator<Item = ClauseSource<'_>>> {
        let unit = self.validated_unit()?.as_unit();
        let specs = &unit.specs;
        Some(
            specs
                .clauses()
                .iter()
                .map(FactDeclaration::Clause)
                .chain(
                    specs
                        .predicate_interfaces()
                        .iter()
                        .map(FactDeclaration::Interface),
                )
                .chain(
                    specs
                        .predicate_actions()
                        .iter()
                        .map(FactDeclaration::Action),
                )
                .map(|declaration| {
                    let origin = match declaration {
                        FactDeclaration::Clause(c) => c.origin.origin(),
                        FactDeclaration::Interface(i) => i.origin,
                        FactDeclaration::Action(a) => a.origin,
                    };
                    ClauseSource {
                        declaration,
                        origin,
                        position: unit.source_map.source_span_for_origin(origin),
                    }
                }),
        )
    }
}

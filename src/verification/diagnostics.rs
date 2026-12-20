//! Read-only projections of original errors. Verdict, failed check and
//! neighbouring observations are distinct; none can substitute for a proof.
use super::*;
use crate::{
    ByteSpan, ObligationStatus, VerifierDiagnostic, VirLocation, VirSourceId,
    verifier::{
        provenance::ProvenanceIssue,
        relation::{audit::QueryOutcome, state::RelationPrecisionLoss},
        summary::{SummaryLoss, SummaryState},
    },
};
mod advice;
mod comparison;
mod reason;
pub use advice::{Advice, AdviceTarget, BoundConflict, CheckedInsertion};
pub use comparison::AssertionBounds;
#[cfg(test)]
mod tests;
pub use reason::DiagnosticReason;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticEvidence<'a> {
    Frontend(&'a FrontendIssue),
    Pipeline(&'a PreviewFailure),
    Check(&'a VerifierDiagnostic),
}

/// Context, not an explanation of why a particular check failed. Queries
/// are associated by site, which may cover multiple different obligations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticSignal {
    Query(QueryOutcome),
    PrecisionLoss(RelationPrecisionLoss),
    Provenance(ProvenanceIssue),
    SourcesTruncated,
    Guarded {
        block: crate::VirBlockId,
        loss: crate::GuardedStatePrecisionLoss,
    },
    Summary(SummaryLoss),
}

impl DiagnosticSignal {
    /// Classification of this observation only. A successful query or a
    /// truncated trace has no failure classification of its own.
    pub fn related_reason(self) -> Option<DiagnosticReason> {
        use DiagnosticReason as R;
        use QueryOutcome as Q;
        match self {
            Self::Query(Q::BudgetExhausted) => Some(R::BudgetExhausted),
            Self::Query(Q::UnsupportedTheory) => Some(R::UnsupportedTheory),
            Self::Query(Q::MissingRelation) => Some(R::MissingFact),
            Self::Query(Q::RefutedCondition) => Some(R::RefutedCondition),
            Self::Summary(SummaryLoss::SafetyObligation) => None,
            Self::PrecisionLoss(_)
            | Self::Guarded { .. }
            | Self::Summary(_)
            | Self::Provenance(ProvenanceIssue::PrecisionLimit) => Some(R::PrecisionLoss),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiagnosticRecord<'a> {
    pub outcome: PreviewOutcome,
    pub stage: PreviewStage,
    pub severity: crate::Severity,
    pub reason: DiagnosticReason,
    /// Only a real verification check has an obligation status.
    pub status: Option<ObligationStatus>,
    /// A raw VIR error can have a byte span without a reliable source ID.
    pub source: Option<VirSourceId>,
    pub span: Option<ByteSpan>,
    pub evidence: DiagnosticEvidence<'a>,
}

impl VerifierDiagnostic {
    pub fn signals(&self) -> impl Iterator<Item = DiagnosticSignal> + '_ {
        use DiagnosticSignal as S;
        self.relation_queries()
            .iter()
            .flat_map(|q| {
                std::iter::once(S::Query(q.query.outcome))
                    .chain(
                        q.query
                            .precision_losses
                            .iter()
                            .copied()
                            .map(S::PrecisionLoss),
                    )
                    .chain(q.sources_truncated.then_some(S::SourcesTruncated))
            })
            .chain(self.provenance_notes().iter().flat_map(|note| {
                std::iter::once(S::Provenance(note.issue))
                    .chain(note.sources_truncated.then_some(S::SourcesTruncated))
            }))
    }
}

impl PreviewFailure {
    pub const fn stage(&self) -> PreviewStage {
        match self {
            Self::Validation(_) | Self::MissingValidatedUnit => PreviewStage::Validation,
            Self::Resolution(_) => PreviewStage::Resolution,
            Self::Verification(_) => PreviewStage::Verification,
        }
    }
}

impl VerificationPreview {
    /// Non-local context is separate from failed checks. In particular an
    /// unknown summary can coexist with a checked program.
    pub fn precision_signals(
        &self,
    ) -> Option<impl Iterator<Item = (crate::VirFunctionId, DiagnosticSignal)> + '_> {
        Some(
            self.verification()?
                .functions()
                .iter()
                .flat_map(|(&id, f)| {
                    let losses = match &f.summary().state {
                        SummaryState::Unknown(losses) => losses.as_slice(),
                        _ => &[],
                    };
                    let guarded =
                        f.cfg()
                            .guarded_precision_losses()
                            .iter()
                            .flat_map(|(&block, losses)| {
                                losses
                                    .iter()
                                    .map(move |&loss| DiagnosticSignal::Guarded { block, loss })
                            });
                    guarded
                        .chain(losses.iter().copied().map(DiagnosticSignal::Summary))
                        .map(move |s| (id, s))
                }),
        )
    }

    /// Stable pipeline order, then the original order within each stage.
    /// No summary construction, CFG scan, parsing of messages or replay.
    pub fn diagnostic_records(&self) -> impl Iterator<Item = DiagnosticRecord<'_>> {
        let outcome = self.outcome();
        let frontend = self
            .frontend_issues()
            .iter()
            .map(move |issue| DiagnosticRecord {
                outcome,
                stage: PreviewStage::Frontend,
                severity: issue.diagnostic().severity(),
                status: None,
                reason: issue.reason(),
                source: issue.source_id().or_else(|| {
                    self.source_input()
                        .filter(|input| input.sources().entries().len() == 1)
                        .map(CompilationInput::source_id)
                }),
                span: issue.diagnostic().primary_span(),
                evidence: DiagnosticEvidence::Frontend(issue),
            });
        let pipeline = self.failure().map(|failure| {
            let (source, span) = match failure {
                PreviewFailure::Validation(e) => (None, e.source_span()),
                PreviewFailure::Resolution(e) => {
                    let id = self
                        .validated_unit()
                        .and_then(|u| {
                            u.as_unit()
                                .source_map
                                .source_span(VirLocation::FunctionEntry {
                                    function: e.function(),
                                })
                        })
                        .map(|p| p.source);
                    (id, Some(e.source_span()))
                }
                // A function entry is useful context but is not the primary
                // site of an aborted analysis. Do not invent a span there.
                PreviewFailure::Verification(_) | PreviewFailure::MissingValidatedUnit => {
                    (None, None)
                }
            };
            DiagnosticRecord {
                outcome,
                stage: failure.stage(),
                severity: crate::Severity::Error,
                reason: failure.reason(),
                status: None,
                source,
                span,
                evidence: DiagnosticEvidence::Pipeline(failure),
            }
        });
        let checks = self
            .diagnostics()
            .unwrap_or_default()
            .iter()
            .map(move |d| DiagnosticRecord {
                outcome,
                stage: PreviewStage::Verification,
                severity: d.severity(),
                reason: d.reason(),
                status: Some(d.status()),
                source: Some(d.finding().source()),
                span: Some(d.source_span()),
                evidence: DiagnosticEvidence::Check(d),
            });
        frontend.chain(pipeline).chain(checks)
    }
}

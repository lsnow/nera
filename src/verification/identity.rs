//! In-process comparisons only. None of these borrowed views can populate the
//! summary registry, validate a serialized report, or serve as a link token.
use super::{CfgAnalysisConfig, ProgramVerification, TrustedComponent, VerificationPreview};
use crate::session::SourceAnalysis;
use crate::{CapabilityProfile, InterfaceArtifact, VirUnit};
use std::fmt;

/// Closed implementation, including private declarations and dependencies.
/// Analysis budgets belong to evidence, not to this view.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ImplementationIdentity<'a> {
    sources: &'a crate::source::SourceDatabase,
    selected: &'a str,
    entry: Option<&'a str>,
    profile: &'static CapabilityProfile,
    unit: &'a VirUnit,
}

impl fmt::Debug for ImplementationIdentity<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ImplementationIdentity")
            .field("version", &self.unit.version)
            .finish_non_exhaustive()
    }
}

impl SourceAnalysis {
    /// A successfully lowered implementation need not be proved.
    pub fn implementation_identity(&self) -> Option<ImplementationIdentity<'_>> {
        if self.frontend().status() != crate::FrontendStatus::AcceptedProposal {
            return None;
        }
        let input = self.input();
        Some(ImplementationIdentity {
            sources: input.sources(),
            selected: input.logical_name(),
            entry: input.entry(),
            profile: input.effective().profile(),
            unit: self.frontend().vir()?.as_unit(),
        })
    }
}

/// Exact comparison of an existing checked source report and its context.
/// The report includes actual trust entries, obligations and summary audits.
/// There is no constructor taking a detached summary or a caller-supplied verdict.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EvidenceIdentity<'a> {
    implementation: ImplementationIdentity<'a>,
    config: CfgAnalysisConfig,
    compiler: &'static str,
    summary_schema: u32,
    summary_profile: &'static str,
    relation_kernel: u32,
    relation_theory: &'static str,
    external_solver: bool,
    boundary: &'static [TrustedComponent],
    report: &'a ProgramVerification,
}

impl fmt::Debug for EvidenceIdentity<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EvidenceIdentity")
            .field("summary_schema", &self.summary_schema)
            .field("relation_kernel", &self.relation_kernel)
            .finish_non_exhaustive()
    }
}

impl VerificationPreview {
    /// Correlate V1 with local evidence, never with an imported result.
    /// Full reprojection is mandatory even when the public shapes match.
    pub fn checked_interface_evidence<'a>(
        &'a self,
        analysis: &'a SourceAnalysis,
        artifact: &InterfaceArtifact,
    ) -> Option<EvidenceIdentity<'a>> {
        let evidence = self.checked_evidence_identity(analysis)?;
        artifact.matches_analysis(analysis).then_some(evidence)
    }

    /// Check the source closure and actual lowered unit independently of
    /// interface representability. Raw VIR cannot establish source provenance.
    pub fn checked_evidence_identity<'a>(
        &'a self,
        analysis: &'a SourceAnalysis,
    ) -> Option<EvidenceIdentity<'a>> {
        let implementation = analysis.implementation_identity()?;
        let config = analysis.input().effective().analysis();
        if !self.source_input()?.same_analysis_input(analysis.input())
            || !self.matches_unit(implementation.unit, config)
            || !self.is_checked()
        {
            return None;
        }
        let versions = self.versions();
        Some(EvidenceIdentity {
            implementation,
            config,
            compiler: versions.compiler,
            summary_schema: versions.summary_schema,
            summary_profile: versions.summary_profile,
            relation_kernel: versions.relation_kernel,
            relation_theory: versions.relation_theory,
            external_solver: versions.external_solver,
            boundary: self.implementation_trust_boundary(),
            report: self.verification()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::{SourceFile, session::CompilerSession};

    #[test]
    fn evidence_comparison_includes_rules_and_trust_boundary() {
        let session = CompilerSession::single(
            SourceFile::from_text("input.nera", "fn main()->u64{return 42;}"),
            Default::default(),
        );
        let analysis = session.analyze("input.nera").unwrap();
        let preview = session.verify("input.nera").unwrap();
        let current = preview.checked_evidence_identity(&analysis).unwrap();
        for stale in [
            super::EvidenceIdentity {
                summary_schema: current.summary_schema + 1,
                ..current
            },
            super::EvidenceIdentity {
                summary_profile: "other",
                ..current
            },
            super::EvidenceIdentity {
                relation_kernel: current.relation_kernel + 1,
                ..current
            },
            super::EvidenceIdentity {
                relation_theory: "other",
                ..current
            },
            super::EvidenceIdentity {
                external_solver: !current.external_solver,
                ..current
            },
            super::EvidenceIdentity {
                boundary: super::super::ANALYSIS_TCB,
                ..current
            },
        ] {
            assert_ne!(current, stale);
        }
    }
}

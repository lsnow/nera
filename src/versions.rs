//! Read-only inventory of this compiler's supported identities. The component
//! tags remain authoritative. This is neither a proof nor an import token.
use crate::verifier::{relation, summary};
use crate::{HirVersion, InterfaceArtifactVersion, VirRuntimeSemanticProfile, VirUnitVersion};

/// Schema, semantics, and evidence versions advance independently. In particular,
/// the erased dump version is not the runtime semantics or the VIR unit schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompilerVersions {
    pub hir: HirVersion,
    pub vir: VirUnitVersion,
    pub runtime: VirRuntimeSemanticProfile,
    pub runtime_dump: u32,
    pub interface: InterfaceArtifactVersion,
    pub public_summary: InterfaceArtifactVersion,
    pub summary_schema: u32,
    pub summary_profile: &'static str,
    pub relation_kernel: u32,
    pub relation_theory: &'static str,
}

impl CompilerVersions {
    pub const CURRENT: Self = Self {
        hir: HirVersion::CURRENT,
        vir: VirUnitVersion::CURRENT,
        runtime: VirRuntimeSemanticProfile::CURRENT,
        runtime_dump: crate::vir::RUNTIME_DUMP_VERSION,
        interface: InterfaceArtifactVersion::CURRENT,
        public_summary: InterfaceArtifactVersion::PUBLIC_SUMMARY,
        summary_schema: summary::SUMMARY_SCHEMA_VERSION,
        summary_profile: summary::SUMMARY_VERIFIER_PROFILE,
        relation_kernel: relation::RELATION_KERNEL_VERSION,
        relation_theory: relation::audit::RELATION_THEORY,
    };
}

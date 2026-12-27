//! Read-only interprocedural observations. Replay uses the canonical verifier,
//! including SCC final rechecks; this is not a proof importer or a second kernel.
use super::*;
use crate::verifier::{AbstractAllocationId, AbstractValue, PathCondition};
use crate::{ProgramVerification, VerifierFinding, VirValueId};

/// Reconstruct the argument snapshot at the same boundary as call transfer.
/// In particular, a finite predicate can still own a *consumed* SSA token
/// on entry to the instruction. Its export must actually succeed before
/// comparing the available token in the observation. Never commit this copy.
pub(crate) struct CallBoundary(crate::verifier::contract::InstantiatedContracts);
impl CallBoundary {
    pub(crate) fn new(program: &crate::ResolvedVirUnit<'_>) -> Option<Self> {
        crate::verifier::contract::instantiate_contracts(program)
            .ok()
            .map(Self)
    }
    pub(crate) fn matches(
        &self,
        target: &crate::VirCallTarget,
        before: &crate::ResourceState,
        args: &[VirValueId],
        obs: &CallObservation,
    ) -> bool {
        let Some(contract) = self.0.get(target.contract) else {
            return false;
        };
        let mut export;
        let state = if contract.inductive.is_none()
            && contract.predicates.iter().any(|p| !p.metadata.ensures)
        {
            export = before.clone();
            for interface in contract.predicates.iter().filter(|p| !p.metadata.ensures) {
                if interface.export_call(&mut export, args).is_err() {
                    return false;
                }
            }
            &export
        } else {
            before
        };
        args.iter()
            .map(|&id| (id, state.value(id).copied()))
            .eq(obs.arguments.iter().copied())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MappingLoss {
    Guard,
    AliasFrame,
    LinkRequirement,
    AbiOrResource,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceSubstitution {
    pub formal: ResourceName,
    pub allocation: AbstractAllocationId,
    pub base: u64,
    pub size: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldInstantiation {
    /// Checked in the pre-consumption and post-installation states respectively.
    /// Coordinates refer to this world's resource substitution, not SSA IDs.
    pub entry_links: Vec<RawLink>,
    pub exit_links: Vec<RawLink>,
    pub alternative: usize,
    pub return_evidence: usize,
    pub guard: Vec<SummaryGuard>,
    pub resources: Vec<ResourceSubstitution>,
    /// May-write/free invalidation footprint in this world's formal namespace.
    /// `resources` translates it into actual caller allocations and byte bases.
    pub effects: SummaryEffects,
    pub results: Vec<AbstractValue>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallObservation {
    pub finding: Option<VerifierFinding>,
    pub case_ordinal: usize,
    pub instance_site: u64,
    pub guard: PathCondition,
    pub dependency: Option<SummaryBinding>,
    pub arguments: Vec<(VirValueId, Option<AbstractValue>)>,
    pub concatenation: Option<crate::verifier::inductive::boundary::ConcatenationWitness>,
    pub mapping_loss: Option<MappingLoss>,
    pub worlds: Vec<WorldInstantiation>,
}
impl CallObservation {
    pub fn weight(&self) -> usize {
        1 + self.arguments.len()
            + self
                .concatenation
                .as_ref()
                .map_or(0, |w| 6 + w.arguments.len())
            + self.guard.facts().map_or(0, |f| f.len())
            + self
                .worlds
                .iter()
                .map(|w| {
                    1 + w.guard.len()
                        + w.resources.len()
                        + w.entry_links.len()
                        + w.exit_links.len()
                        + w.results.len()
                        + effect_weight(&w.effects)
                })
                .sum::<usize>()
    }
}
fn effect_weight(e: &SummaryEffects) -> usize {
    let count = |e: &Knowledge<Vec<SummaryFootprint>>| match e {
        Knowledge::Known(v) => v.len(),
        Knowledge::Unknown => 1,
    };
    count(&e.may_read)
        + count(&e.may_write)
        + match &e.may_free {
            Knowledge::Known(v) => v.len(),
            Knowledge::Unknown => 1,
        }
}

/// Explanations of precision loss, not new resource obligations or permissions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SummaryIssue {
    BodyObligation,
    Projection,
    Guard,
    AliasFrame,
    AbiOrResourceMapping,
    DependencyNotClosed,
    RecursiveNotClosed,
    CallPrecondition,
    FreshInstance,
    EvidenceBudget,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SummaryMetrics {
    pub cfg_visits: u64,
    pub refinement_visits: u64,
    pub alternatives: usize,
    pub worlds: usize,
    pub resources: usize,
    pub footprint_entries: usize,
    pub call_observations: usize,
    pub instantiations: usize,
    pub summary_evidence_weight: usize,
    pub relation_queries: usize,
    pub provenance_events: usize,
    /// Deterministic diagnostic bytes, NOT process memory consumption.
    pub summary_bytes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSummaryAudit {
    pub function: VirFunctionId,
    pub summary: FunctionSummary,
    /// Positional indices in SummaryFaults resolve to canonical source findings.
    pub requirements: Vec<(SummaryFinding, VerifierFinding)>,
    /// Published body worlds index this list. Inductive calls instead index
    /// SccAnalysis.final_candidates, which retains the exact final hypothesis.
    pub returns: Vec<VerifierFinding>,
    pub queries: Vec<crate::verifier::relation::audit::QueryEvidence>,
    pub relations: Vec<crate::verifier::relation::RelationEvidence>,
    pub provenance: Vec<crate::verifier::provenance::ProvenanceEvidence>,
    pub guarded_precision_losses: std::collections::BTreeMap<
        crate::VirBlockId,
        std::collections::BTreeSet<crate::GuardedStatePrecisionLoss>,
    >,
    pub metrics: SummaryMetrics,
    pub issues: Vec<SummaryIssue>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryAudit {
    pub version: u32,
    pub functions: Vec<FunctionSummaryAudit>,
    pub diagnostics: Vec<crate::VerifierDiagnostic>,
    pub trust: crate::VerifierTrustReport,
    pub memory_checked: bool,
}
impl SummaryAudit {
    /// Projection only. An audit, even one reconstructed from a diagnostic DTO,
    /// cannot enter the private publication registry.
    pub fn from_report(report: &ProgramVerification) -> Self {
        let functions = Self::project_functions(report)
            .map(|mut function| {
                function.metrics.summary_bytes = function.summary.diagnostic_bytes();
                function
            })
            .collect();
        Self {
            version: SUMMARY_SCHEMA_VERSION,
            functions,
            diagnostics: report.diagnostics().to_vec(),
            trust: report.trust_report().clone(),
            memory_checked: report.is_memory_checked_core0(),
        }
    }

    /// Compare the entire DTO with a fresh replay, one function at a time.
    /// Only byte lengths are memoized, in the immutable replay's function order.
    /// Never format a proposed summary or take any measurement on trust.
    pub(in crate::verifier) fn matches_replay(
        &self,
        report: &ProgramVerification,
        lengths: &[std::sync::OnceLock<usize>],
    ) -> bool {
        let Self {
            version,
            functions,
            diagnostics,
            trust,
            memory_checked,
        } = self;
        *version == SUMMARY_SCHEMA_VERSION
            && diagnostics == report.diagnostics()
            && trust == report.trust_report()
            && *memory_checked == report.is_memory_checked_core0()
            && functions.len() == report.functions().len()
            && lengths.len() == functions.len()
            && Self::project_functions(report)
                .zip(functions)
                .zip(lengths)
                .all(|((mut expected, proposed), length)| {
                    expected.metrics.summary_bytes =
                        *length.get_or_init(|| expected.summary.diagnostic_bytes());
                    expected == *proposed
                })
    }

    /// Structural projection has no formatting side effects. Keep the unmeasured
    /// intermediate private: public audits and replay both require exact bytes.
    fn project_functions(
        report: &ProgramVerification,
    ) -> impl Iterator<Item = FunctionSummaryAudit> {
        #[cfg(test)]
        crate::verification::scale_tests::assert_not_rendering();
        report.functions().iter().map(|(&id, f)| {
            let s = f.summary();
            let cfg = f.cfg();
            let requirements = s
                .faults
                .requirements
                .iter()
                .map(|r| {
                    let finding = match r.kind {
                        EvidenceKind::Cfg => cfg.obligations()[r.index].finding(),
                        EvidenceKind::Historical => cfg.summary_pending()[r.index].finding(),
                        EvidenceKind::Postcondition => f.postconditions()[r.index].finding(),
                        EvidenceKind::Proof => f.proofs()[r.index].finding(),
                    };
                    (r.clone(), finding)
                })
                .collect();
            let mut metrics = SummaryMetrics {
                cfg_visits: cfg.block_visits(),
                refinement_visits: cfg.refinement_block_visits(),
                call_observations: s.call_uses.len(),
                instantiations: s.call_uses.iter().map(|c| c.observation.worlds.len()).sum(),
                summary_evidence_weight: s.call_uses.iter().map(|c| c.observation.weight()).sum(),
                relation_queries: cfg.relation_queries().len(),
                provenance_events: cfg.provenance_evidence().len(),
                ..Default::default()
            };
            if let Knowledge::Known(alternatives) = &s.normal_returns {
                metrics.alternatives = alternatives.len();
                for world in alternatives.iter().flat_map(|a| &a.worlds) {
                    metrics.worlds += 1;
                    metrics.resources += world.resources.len();
                    metrics.footprint_entries += effect_weight(&world.effects);
                }
            }
            let mut issues = std::collections::BTreeSet::new();
            if cfg
                .guarded_precision_losses()
                .values()
                .flatten()
                .any(|loss| {
                    matches!(
                        loss,
                        crate::GuardedStatePrecisionLoss::CaseBudget
                            | crate::GuardedStatePrecisionLoss::GuardAtomBudget
                            | crate::GuardedStatePrecisionLoss::GuardProjection
                    )
                })
            {
                issues.insert(SummaryIssue::Guard);
            }
            if s.faults.requirements.iter().any(|r| !r.status.is_proven()) {
                issues.insert(SummaryIssue::BodyObligation);
            }
            if matches!(s.state, SummaryState::Unknown(_)) {
                issues.insert(SummaryIssue::Projection);
            }
            if !s.audit_complete {
                issues.insert(SummaryIssue::EvidenceBudget);
            }
            if s.recursion
                .as_ref()
                .is_some_and(|r| r.outcome != SccOutcome::Closed)
            {
                issues.insert(SummaryIssue::RecursiveNotClosed);
            }
            for call in &s.call_uses {
                let issue = match call.outcome {
                    CallSummaryOutcome::Applied | CallSummaryOutcome::Inductive => None,
                    CallSummaryOutcome::NotClosed => Some(SummaryIssue::DependencyNotClosed),
                    CallSummaryOutcome::Preconditions => Some(SummaryIssue::CallPrecondition),
                    CallSummaryOutcome::FreshInstanceFailure => Some(SummaryIssue::FreshInstance),
                    CallSummaryOutcome::UnsupportedMapping => {
                        Some(match call.observation.mapping_loss {
                            Some(MappingLoss::Guard) => SummaryIssue::Guard,
                            Some(MappingLoss::AliasFrame) => SummaryIssue::AliasFrame,
                            _ => SummaryIssue::AbiOrResourceMapping,
                        })
                    }
                };
                issues.extend(issue);
            }
            FunctionSummaryAudit {
                function: id,
                summary: s.clone(),
                requirements,
                returns: cfg.returns().iter().map(|r| r.finding()).collect(),
                queries: cfg.relation_queries().to_vec(),
                relations: cfg.relation_evidence().to_vec(),
                provenance: cfg.provenance_evidence().to_vec(),
                guarded_precision_losses: cfg.guarded_precision_losses().clone(),
                metrics,
                issues: issues.into_iter().collect(),
            }
        })
    }
    pub fn stable_dump(&self) -> String {
        format!("nera-summary-audit-v{}\n{self:#?}\n", self.version)
    }
}

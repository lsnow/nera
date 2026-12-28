//! Source-only provider verification. The private result retains the complete
//! implementation; consumers can borrow only separately allocated public data.
use super::*;
mod computation;
mod segment;
mod sequence;
#[cfg(test)]
mod tests;
use crate::{
    CompilerVersions, InterfaceArtifactError, InterfaceDeclarationIdentity, ProgramVerification,
    PublicModuleSummary,
    interface_contract::{ObservedEffects, module_effects},
    verifier::summary::{CallSummaryOutcome, SummaryState, components},
};
use std::collections::BTreeMap;

#[derive(Debug)]
pub enum ProviderError {
    Session(SessionError),
    Frontend(Vec<FrontendIssue>),
    Interface(InterfaceArtifactError),
    Resolution(crate::VirResolutionError),
    Verification(crate::VerificationError),
    Unproved(Vec<crate::VerifierDiagnostic>),
    Unclosed(String),
    Indexed(crate::verifier::owner_sets::buckets::Failure),
    Shared(crate::verifier::owner_sets::shared::Failure),
    Unsupported(&'static str),
}
impl fmt::Display for ProviderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "provider verification: {self:?}")
    }
}
impl Error for ProviderError {}

/// Issued by the session after verification of the provider closure, or
/// exact delegation to an already authorized interface (conditional on
/// those imports, which must be checked again at link time).
/// Not serializable, executable or constructible from a detached projection.
/// ```compile_fail
/// fn forge(summary: nera::PublicModuleSummary) -> nera::session::AuthorizedModule {
///     nera::session::AuthorizedModule { summary, effects: Default::default(), exits: Default::default() }
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct AuthorizedModule {
    pub(super) relations: BTreeMap<InterfaceDeclarationIdentity, protocol::Relation>,
    pub(super) computations: BTreeMap<InterfaceDeclarationIdentity, protocol::Computation>,
    pub(super) summary: PublicModuleSummary,
    pub(super) effects: BTreeMap<InterfaceDeclarationIdentity, ObservedEffects>,
    pub(super) exits: BTreeMap<InterfaceDeclarationIdentity, crate::interface_contract::SealedExit>,
}
impl AuthorizedModule {
    pub fn relations(&self) -> &BTreeMap<InterfaceDeclarationIdentity, protocol::Relation> {
        &self.relations
    }
    pub fn computations(&self) -> &BTreeMap<InterfaceDeclarationIdentity, protocol::Computation> {
        &self.computations
    }
    pub fn summary(&self) -> &PublicModuleSummary {
        &self.summary
    }
    pub fn effects(&self) -> &BTreeMap<InterfaceDeclarationIdentity, ObservedEffects> {
        &self.effects
    }
}

/// An in-process implementation binding, not an application verification.
/// ```compile_fail
/// fn run(provider: &nera::session::VerifiedProvider) {
///     provider.validated_unit();
/// }
/// ```
#[derive(PartialEq, Eq)]
pub struct VerifiedProvider {
    request: Option<(String, protocol::Demand, usize)>,
    projection_steps: usize,
    analysis: SourceAnalysis,
    report: ProgramVerification,
    versions: CompilerVersions,
    root: String,
    modules: BTreeMap<String, AuthorizedModule>,
}
impl fmt::Debug for VerifiedProvider {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedProvider")
            .field("root", &self.root)
            .field("versions", &self.versions)
            .finish_non_exhaustive()
    }
}
impl VerifiedProvider {
    #[cfg(test)]
    pub(super) fn corrupt_view_for_link_test(&mut self) {
        self.modules.get_mut(&self.root).unwrap().exits.clear();
    }
    pub(super) fn root_path(&self) -> &str {
        &self.root
    }
    pub fn root(&self) -> &AuthorizedModule {
        &self.modules[&self.root]
    }
    pub fn modules(&self) -> &BTreeMap<String, AuthorizedModule> {
        &self.modules
    }
    /// Object membership for this live, immutable issuance only. This is not
    /// an implementation comparison or a substitute for link-time replay.
    pub fn issued(&self, module: &AuthorizedModule) -> bool {
        self.modules.values().any(|m| std::ptr::eq(m, module))
    }
    /// Aggregate over this private closure. Not exported by AuthorizedModule.
    pub fn verification_cost(&self) -> crate::verification::costs::FinalCost {
        crate::verification::costs::FinalCost::report(&self.report)
    }
    pub fn verified_function_count(&self) -> usize {
        self.report.functions().len()
    }
    /// Exact private input equality, not interface compatibility. All files,
    /// paths and budgets matter, even when the public declarations are equal.
    pub fn matches_session(&self, session: &CompilerSession, path: &str) -> bool {
        let input = self.analysis.input();
        session.entry.is_none()
            && path == self.root
            && self.versions == CompilerVersions::CURRENT
            && input.sources() == session.sources()
            && input.requested() == session.requested()
            && input.effective() == session.effective()
    }
}

// Keep this check before verification: an application entry assumption is
// never an admissible premise for issuing a provider, even if unused.
fn provider_program(
    unit: &crate::ValidatedVirUnit,
) -> Result<crate::ResolvedVirUnit<'_>, ProviderError> {
    let program = unit
        .resolve()
        .map_err(ProviderError::Resolution)?
        .for_provider();
    if !unit.as_unit().specs.trust_entries().is_empty() {
        return Err(ProviderError::Unsupported(
            "provider cannot rely on application trust",
        ));
    }
    Ok(program)
}

impl CompilerSession {
    /// Use `CompilerSession::new` with exactly the explicit source closure.
    /// `path` names the providing module, not a function or an application.
    pub fn verify_provider(&self, path: &str) -> Result<VerifiedProvider, ProviderError> {
        use ProviderError as E;
        if self.entry.is_some() || !path.split("::").all(valid_module_segment) {
            return Err(E::Session(SessionError::InvalidModuleInput(path.into())));
        }
        validate_mapping(self.sources()).map_err(E::Session)?;
        let analysis = self
            .analyze_input(&path.replace("::", "/"), true)
            .map_err(E::Session)?;
        let frontend = analysis.frontend();
        let unit = frontend
            .vir()
            .ok_or_else(|| E::Frontend(frontend.issues().to_vec()))?;
        let program = provider_program(unit)?;
        if components(&program).iter().any(|c| {
            c.recursive
                && !segment::private_component(&program, frontend.hir(), &c.members)
                && !segment::keyed_component(&program, frontend.hir(), &c.members)
                && !segment::branching_component(&program, frontend.hir(), &c.members)
        }) {
            return Err(E::Unsupported(
                "provider recursion requires a private segment computation",
            ));
        }
        let config = self.effective().analysis();
        let report = crate::verify_program(&program, config).map_err(E::Verification)?;
        if !report.is_memory_checked_core0() {
            return Err(E::Unproved(report.diagnostics().to_vec()));
        }
        check_closure(&program, &report, config)?;
        let mut modules = BTreeMap::new();
        let mut budget = crate::predicate_logic::LogicBudget::default();
        let start = budget.remaining();
        for source in self.sources().entries() {
            let name = source.logical_name().replace('/', "::");
            let summary = analysis
                .public_module_summary(&name)
                .map_err(E::Interface)?;
            let (effects, exits) =
                module_effects(&analysis, &summary, report.functions(), &mut budget)
                    .map_err(E::Interface)?;
            let relations = protocol::relation::project_relations(
                unit.as_unit(),
                &summary,
                report.functions(),
                &mut budget,
            )
            .map_err(|_| E::Unsupported("unproved public resource product"))?;
            modules.insert(
                name,
                AuthorizedModule {
                    relations,
                    computations: BTreeMap::new(),
                    summary,
                    effects,
                    exits,
                },
            );
        }
        Ok(VerifiedProvider {
            request: None,
            projection_steps: start - budget.remaining(),
            analysis,
            report,
            versions: CompilerVersions::CURRENT,
            root: path.into(),
            modules,
        })
    }
}

fn check_closure(
    program: &crate::ResolvedVirUnit<'_>,
    report: &ProgramVerification,
    config: crate::CfgAnalysisConfig,
) -> Result<(), ProviderError> {
    let runtime = program.runtime();
    let functions = report.functions();
    if !report.trust_report().entries().is_empty() || functions.len() != runtime.functions.len() {
        return Err(ProviderError::Unsupported(
            "incomplete or trusted provider report",
        ));
    }
    let targets: BTreeMap<_, _> = runtime
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f.id))
        .collect();
    for f in runtime.functions {
        let failure = || ProviderError::Unclosed(f.name.clone());
        let verified = functions.get(&f.id).ok_or_else(failure)?;
        let summary = verified.summary();
        let extraction = crate::verifier::summary::authorized_extraction(summary);
        let drain = summary.tree_exit() == Some(crate::verifier::summary::TreeExit::Released);
        let induction = extraction || drain;
        if summary.state != SummaryState::Closed
            || !summary.audit_complete
            || !summary.link_requirements.is_empty()
            || summary.recursion.is_some() != induction
            || summary.extraction.is_some() != extraction
            || summary.drain.is_some() != drain
            || (crate::vir::inductive_interface::segment_computation(program.as_unit(), f)
                && !segment::discharged(f, verified))
            || summary.validate_structure(program, f.id, config).is_err()
            || summary
                .dependencies
                .iter()
                .any(|d| d.state != SummaryState::Closed)
        {
            return Err(failure());
        }
        for call in &summary.call_uses {
            let target = targets.get(call.symbol.as_str()).ok_or_else(failure)?;
            let binding = &functions.get(target).ok_or_else(failure)?.summary().binding;
            let expected = if induction && *target == f.id {
                CallSummaryOutcome::Inductive
            } else {
                CallSummaryOutcome::Applied
            };
            if call.outcome != expected
                || call.observation.dependency.as_ref() != Some(binding)
                || !summary.dependencies.iter().any(|d| &d.binding == binding)
            {
                return Err(failure());
            }
        }
    }
    Ok(())
}

//! Independent, non-executable caller proofs. No provider reference survives
//! construction; a detached description cannot enter the authorization input.
mod reuse;
use super::diagnostics::{ModuleDiagnostic, ModuleFailure, ModuleReason};
use super::*;
use crate::{
    InterfaceDeclarationIdentity as Key, PublicModuleSummary, PublicSummaryProfile,
    interface_contract::{ObservedEffects, SealedExit},
};
pub use reuse::{Incompatibility, ReuseError, ReuseKind};
use std::collections::BTreeMap;

#[derive(Debug)]
pub enum CallerError {
    Session(SessionError),
    Import(String),
    ExpiredView(ByteSpan),
    ProtocolBudget,
    OutstandingOwner(ByteSpan),
    Unsupported(&'static str),
    Frontend(ByteSpan, &'static str),
    Verification(crate::VerificationError),
    Unproved(Vec<crate::VerifierDiagnostic>),
}
impl fmt::Display for CallerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "caller verification: {self:?}")
    }
}
impl Error for CallerError {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportAssumption {
    pub relations: BTreeMap<Key, protocol::Relation>,
    pub computations: BTreeMap<Key, protocol::Computation>,
    pub summary: PublicModuleSummary,
    pub effects: BTreeMap<Key, ObservedEffects>,
    pub exits: BTreeMap<Key, SealedExit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportedCall {
    pub target: Key,
    pub span: ByteSpan,
}

#[derive(PartialEq, Eq)]
enum Evidence {
    Products,
    Delegate(Box<AuthorizedModule>),
    Application(Box<crate::ProgramVerification>),
}

/// Contains only the caller's proof and public assumptions. No runtime
/// view or conversion to a checked application exists.
/// ```compile_fail
/// fn execute(proof:&nera::session::VerifiedCaller) { proof.validated_unit(); }
/// ```
pub struct VerifiedCaller {
    input: CompilationInput,
    assumptions: BTreeMap<String, ImportAssumption>,
    calls: Vec<ImportedCall>,
    // Source positions only; not part of proof comparison or authorization.
    pub(super) declarations: Vec<(String, ByteSpan)>,
    evidence: Evidence,
    plan: Option<protocol::Report>,
}
impl fmt::Debug for VerifiedCaller {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedCaller")
            .field("source", &self.input.logical_name())
            .field("calls", &self.calls)
            .finish_non_exhaustive()
    }
}
impl VerifiedCaller {
    #[cfg(test)]
    pub(super) fn corrupt_call_for_link_test(&mut self) {
        self.calls.pop().unwrap();
    }
    pub(super) fn logical_name(&self) -> &str {
        self.input.logical_name()
    }
    // Replay the exact proof obligations, not a potentially stronger replacement
    // contract. The linker separately discharges every recorded assumption.
    pub(super) fn replay_matches(&self, path: &str) -> bool {
        Self::prove(
            self.input.clone(),
            path,
            self.assumptions.clone(),
            &mut ModuleDiagnostic::new(ModuleReason::Unsupported),
        )
        .is_ok_and(|fresh| {
            fresh.calls == self.calls && fresh.evidence == self.evidence && fresh.plan == self.plan
        })
    }
    /// Installed public relations. This observation cannot authorize a call.
    pub fn protocols(&self) -> Option<&protocol::Report> {
        self.plan.as_ref()
    }
    /// Retain the original admitted recipes instead, then recheck the real
    /// caller with the original scalar contracts and configuration. No source
    /// of the provider, replacement body or caller-supplied relation is used.
    pub fn replay_protocols(
        &self,
        budget: &mut crate::predicate_logic::LogicBudget,
    ) -> Result<super::protocol::Report, super::protocol::Failure> {
        use super::protocol::Failure;
        use crate::frontend::caller::Proof;
        if matches!(self.evidence, Evidence::Products) {
            let path = self.input.logical_name().replace('/', "::");
            let ((mut calls, _, imports), report) = crate::frontend::caller::products::verify(
                &self.input,
                &path,
                &self.assumptions,
                budget,
            )
            .map_err(|e| {
                if matches!(e, CallerError::ProtocolBudget) {
                    Failure::Budget
                } else {
                    Failure::Caller
                }
            })?;
            calls.sort_by_key(|call| call.span.start());
            if self.plan.as_ref() != Some(&report)
                || calls != self.calls
                || imports != self.declarations
            {
                return Err(Failure::Caller);
            }
            return Ok(report);
        }
        let Evidence::Application(expected) = &self.evidence else {
            return Err(Failure::Unsupported);
        };
        let ((mut calls, proof, declarations), report) =
            crate::frontend::caller::replay(&self.input, &self.assumptions, budget)?;
        calls.sort_by_key(|call| call.span.start());
        if self.plan.as_ref() != Some(&report)
            || calls != self.calls
            || declarations != self.declarations
            || !matches!(proof,Proof::Application(actual) if &actual==expected)
        {
            return Err(Failure::Caller);
        }
        Ok(report)
    }
    pub fn assumptions(&self) -> &BTreeMap<String, ImportAssumption> {
        &self.assumptions
    }
    pub fn calls(&self) -> &[ImportedCall] {
        &self.calls
    }
    pub fn relay(&self) -> Option<&AuthorizedModule> {
        match &self.evidence {
            Evidence::Delegate(module) => Some(module),
            Evidence::Products | Evidence::Application(_) => None,
        }
    }
    /// Delegates and direct product proofs are structural, not zero-cost CFGs.
    /// The latter record their work in `protocols().logic_steps`.
    pub fn verification_cost(&self) -> Option<crate::verification::costs::FinalCost> {
        match &self.evidence {
            Evidence::Products | Evidence::Delegate(_) => None,
            Evidence::Application(report) => {
                Some(crate::verification::costs::FinalCost::report(report))
            }
        }
    }
    pub fn verified_function_count(&self) -> usize {
        match &self.evidence {
            Evidence::Delegate(module) => module.summary().module().functions.len(),
            Evidence::Products => 1,
            Evidence::Application(report) => report.functions().len(),
        }
    }
    /// Caller input only. Use `check_reuse` to also check import obligations.
    pub fn matches_session(&self, session: &CompilerSession) -> bool {
        session
            .input(self.input.logical_name())
            .is_ok_and(|input| self.input.same_analysis_input(&input))
    }
}
impl CompilerSession {
    /// Exactly one source module. `modules` selects a concrete application
    /// entry; `new` checks a module of exact forwarding exports instead.
    pub fn verify_caller(
        &self,
        path: &str,
        imports: &[&AuthorizedModule],
    ) -> Result<VerifiedCaller, CallerError> {
        self.verify_caller_detailed(path, imports)
            .map_err(|failure| failure.error)
    }
    pub fn verify_caller_detailed(
        &self,
        path: &str,
        imports: &[&AuthorizedModule],
    ) -> Result<VerifiedCaller, ModuleFailure<CallerError>> {
        let mut d = ModuleDiagnostic::new(ModuleReason::Unsupported);
        self.caller_with_context(path, imports, &mut d)
            .map_err(|error| ModuleFailure {
                diagnostic: Box::new(d.caller_failure(path, &error)),
                error,
            })
    }
    fn caller_with_context(
        &self,
        path: &str,
        imports: &[&AuthorizedModule],
        d: &mut ModuleDiagnostic,
    ) -> Result<VerifiedCaller, CallerError> {
        use CallerError as E;
        if self.sources().entries().len() != 1 || !path.split("::").all(valid_module_segment) {
            return Err(E::Unsupported("expected one caller module"));
        }
        let input = self.input(&path.replace("::", "/")).map_err(E::Session)?;
        let profile = PublicSummaryProfile::from_input(&input);
        let mut assumptions = BTreeMap::new();
        for m in imports {
            let name = m.summary().module().identity.path.join("::");
            if name == path || m.summary().profile() != &profile || assumptions.contains_key(&name)
            {
                return Err(E::Import(name));
            }
            assumptions.insert(
                name,
                ImportAssumption {
                    relations: m.relations().clone(),
                    computations: m.computations().clone(),
                    summary: m.summary().clone(),
                    effects: m.effects().clone(),
                    exits: m.exits.clone(),
                },
            );
        }
        VerifiedCaller::prove(input, path, assumptions, d)
    }
}
impl VerifiedCaller {
    fn prove(
        input: CompilationInput,
        path: &str,
        assumptions: BTreeMap<String, ImportAssumption>,
        d: &mut ModuleDiagnostic,
    ) -> Result<Self, CallerError> {
        use crate::frontend::caller::Proof;
        let ((mut calls, proof, declarations), plan) =
            crate::frontend::caller::verify(&input, path, &assumptions, d)?;
        calls.sort_by_key(|call| call.span.start());
        let evidence = match proof {
            Proof::Delegate(module) => Evidence::Delegate(Box::new(AuthorizedModule {
                relations: module.relations,
                computations: module.computations,
                summary: module.summary,
                effects: module.effects,
                exits: module.exits,
            })),
            Proof::Products => Evidence::Products,
            Proof::Application(report) => Evidence::Application(report),
        };
        Ok(VerifiedCaller {
            input,
            assumptions,
            calls,
            declarations,
            plan,
            evidence,
        })
    }
}

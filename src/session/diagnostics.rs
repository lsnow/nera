//! Session boundary diagnostics. Positions always refer to the named caller,
//! never an imported implementation. No verifier report or source is embedded.
use super::*;
use crate::{InterfaceDeclarationIdentity as Key, verification::DiagnosticReason};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleReason {
    Import,
    ExpiredView,
    OutstandingOwner,
    PredicateResponsibility,
    DelegateMismatch,
    CallerCheck(DiagnosticReason),
    CallerInput,
    Unsupported,
    Frontend,
    Verification,
    Interface,
    Resolution,
    ProviderUnproved,
    ProviderUnclosed,
    Missing,
    Duplicate,
    Unexpected,
    Incompatible(Incompatibility),
    Entry,
    MissingSource,
    MissingProof,
    Cycle,
    Unused,
    ImplementationInput,
    Replay,
    ClosedVerification,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteRole {
    Import,
    Call,
    OwnerCreated,
    ViewCreated,
    SourceReused,
    Contract,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelatedSite {
    pub role: SiteRole,
    pub span: ByteSpan,
    pub target: Option<Key>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDiagnostic {
    pub reason: ModuleReason,
    /// Source module for all positions. None for graph-wide failures.
    pub module: Option<String>,
    pub dependency: Option<String>,
    pub declaration: Option<Key>,
    pub primary: Option<ByteSpan>,
    pub related: Vec<RelatedSite>,
    pub truncated: bool,
}
impl ModuleDiagnostic {
    /// A public, unchecked hint. Never format a provider error or consult its source.
    pub fn advice(&self) -> crate::verification::Advice {
        use crate::verification::{Advice, AdviceTarget as T};
        use ModuleReason as M;
        let (target, text) = match self.reason {
            M::ExpiredView => (
                T::Caller,
                "finish using the view and its aliases before reusing or releasing the source; acquire a fresh view afterwards if the owner remains live",
            ),
            M::OutstandingOwner => (
                T::Caller,
                "return or release the outstanding owner through the verified interface on every exit",
            ),
            M::PredicateResponsibility => (
                T::Interface,
                "obtain the public predicate through a verified constructor and preserve its responsibility across calls",
            ),
            M::CallerCheck(reason) => return reason.advice(),
            M::DelegateMismatch => (
                T::Interface,
                "compare the delegate's public promises and argument order with the imported operation",
            ),
            M::Incompatible(Incompatibility::Ensures) => (
                T::Interface,
                "restore the public guarantee used by the caller or verify the caller anew against the changed guarantee",
            ),
            M::Incompatible(Incompatibility::Requires) => (
                T::Caller,
                "check actual arguments against the new public requirement and verify the caller anew",
            ),
            M::Incompatible(_) => (
                T::Interface,
                "review the changed public obligation and verify affected callers against the current interface",
            ),
            M::ProviderUnproved | M::ProviderUnclosed | M::ImplementationInput => (
                T::Implementation,
                "verify the exact provider implementation and its dependencies before linking",
            ),
            M::CallerInput | M::Frontend | M::Entry | M::MissingSource => (
                T::Input,
                "check the selected source, entry and effective configuration before verifying again",
            ),
            M::Unsupported => return DiagnosticReason::UnsupportedCapability.advice(),
            M::Replay | M::ClosedVerification | M::Verification => (
                T::Analysis,
                "verify the complete current inputs and inspect the failed proof before execution",
            ),
            M::Import
            | M::Interface
            | M::Resolution
            | M::Missing
            | M::Duplicate
            | M::Unexpected
            | M::MissingProof
            | M::Cycle
            | M::Unused => (
                T::Interface,
                "check the explicit dependency graph and supply exactly one current proof for each required module",
            ),
        };
        Advice::new(target, text)
    }
    pub(crate) fn new(reason: ModuleReason) -> Self {
        Self {
            reason,
            module: None,
            dependency: None,
            declaration: None,
            primary: None,
            related: vec![],
            truncated: false,
        }
    }
    pub(crate) fn site(&mut self, role: SiteRole, span: ByteSpan, target: Option<Key>) {
        if self.related.len() >= 16 {
            self.truncated = true;
            return;
        }
        self.related.push(RelatedSite { role, span, target });
    }
    pub(crate) fn target(&mut self, key: &Key) {
        if let Key::Named { module, .. } = key {
            self.dependency = Some(module.path.join("::"));
        }
        self.declaration = Some(key.clone());
    }
    pub(crate) fn import_sites(&mut self, decls: &[(String, ByteSpan)]) {
        for (path, span) in decls {
            if let Some((parent, item)) = path.rsplit_once("::")
                && self.dependency.as_deref() == Some(parent)
                && self
                    .declaration
                    .as_ref()
                    .is_none_or(|k| matches!(k,Key::Named{name,..} if name==item))
            {
                self.site(SiteRole::Import, *span, self.declaration.clone());
            }
        }
    }
    pub(crate) fn caller_failure(mut self, path: &str, error: &CallerError) -> Self {
        use CallerError as E;
        self.module = Some(path.into());
        self.reason = match error {
            E::Import(name) => {
                if self.dependency.is_none() {
                    self.dependency = Some(name.clone());
                }
                ModuleReason::Import
            }
            E::ExpiredView(span) => {
                self.primary = Some(*span);
                ModuleReason::ExpiredView
            }
            E::OutstandingOwner(span) => {
                self.primary = Some(*span);
                ModuleReason::OutstandingOwner
            }
            E::Frontend(span, _) => {
                self.primary = Some(*span);
                ModuleReason::Frontend
            }
            E::Session(_) => ModuleReason::CallerInput,
            E::Unproved(ds) if !ds.is_empty() => {
                self.primary = Some(ds[0].source_span());
                ModuleReason::CallerCheck(ds[0].reason())
            }
            E::Verification(_) | E::Unproved(_) => ModuleReason::Verification,
            E::ProtocolBudget | E::Unsupported(_) => self.reason,
        };
        self
    }
}

/// Keep the original typed error available, but never format its internal
/// verifier details as public module context.
pub struct ModuleFailure<E> {
    pub error: E,
    pub diagnostic: Box<ModuleDiagnostic>,
}
impl<E> fmt::Debug for ModuleFailure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.diagnostic.fmt(f)
    }
}
impl<E> fmt::Display for ModuleFailure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.diagnostic)
    }
}
impl<E: Error + 'static> Error for ModuleFailure<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(&self.error)
    }
}

impl ProviderError {
    /// Safe to forward in place of the private provider error. Even the
    /// failing function name and the number of private findings stay local.
    pub fn public_diagnostic(&self) -> ModuleDiagnostic {
        use ProviderError as E;
        ModuleDiagnostic::new(match self {
            E::Session(_) => ModuleReason::ImplementationInput,
            E::Frontend(_) => ModuleReason::Frontend,
            E::Interface(_) => ModuleReason::Interface,
            E::Resolution(_) => ModuleReason::Resolution,
            E::Verification(_) => ModuleReason::Verification,
            E::Unproved(_) | E::Indexed(_) | E::Shared(_) => ModuleReason::ProviderUnproved,
            E::Unclosed(_) => ModuleReason::ProviderUnclosed,
            E::Unsupported(_) => ModuleReason::Unsupported,
        })
    }
}

impl VerifiedCaller {
    fn import_diagnostic(&self, error: &ReuseError) -> ModuleDiagnostic {
        use ReuseError as E;
        let (reason, dep, target) = match error {
            E::CallerInput => (ModuleReason::CallerInput, None, None),
            E::Missing(name) => (ModuleReason::Missing, Some(name), None),
            E::Unexpected(name) => (ModuleReason::Unexpected, Some(name), None),
            E::Duplicate(name) => (ModuleReason::Duplicate, Some(name), None),
            E::Incompatible {
                module,
                function,
                reason,
            } => (
                ModuleReason::Incompatible(*reason),
                Some(module),
                function.as_deref(),
            ),
        };
        let mut d = ModuleDiagnostic::new(reason);
        d.module = Some(self.logical_name().replace('/', "::"));
        d.dependency = dep.cloned();
        d.declaration = target.cloned();
        if let Some(dep) = dep {
            d.import_sites(&self.declarations);
            for call in self.calls() {
                let Key::Named { module, .. } = &call.target else {
                    continue;
                };
                if module.path.join("::") == *dep && target.is_none_or(|k| k == &call.target) {
                    d.site(SiteRole::Call, call.span, Some(call.target.clone()));
                }
            }
        }
        d
    }
    pub fn check_reuse_detailed(
        &self,
        session: &CompilerSession,
        imports: &[&AuthorizedModule],
    ) -> Result<ReuseKind, ModuleFailure<ReuseError>> {
        self.check_reuse(session, imports)
            .map_err(|error| ModuleFailure {
                diagnostic: Box::new(self.import_diagnostic(&error)),
                error,
            })
    }
}

impl CompilerSession {
    /// No extra proof pass. Only a matching caller whose inputs passed the
    /// linker's checks can supply related call sites for an incompatible edge.
    pub fn link_application_detailed<'a>(
        &self,
        app: &'a VerifiedCaller,
        relays: &[&'a VerifiedCaller],
        providers: &[&'a VerifiedProvider],
    ) -> Result<LinkedApplication<'a>, ModuleFailure<LinkError>> {
        self.link_application(app, relays, providers)
            .map_err(|error| {
                use LinkError as E;
                let (reason, module) = match &error {
                    E::Entry => (ModuleReason::Entry, None),
                    E::MissingSource(n) => (ModuleReason::MissingSource, Some(n)),
                    E::MissingProof(n) => (ModuleReason::MissingProof, Some(n)),
                    E::Cycle(n) => (ModuleReason::Cycle, Some(n)),
                    E::Duplicate(n) => (ModuleReason::Duplicate, Some(n)),
                    E::Unused(n) => (ModuleReason::Unused, Some(n)),
                    E::Input(n) => (ModuleReason::ImplementationInput, Some(n)),
                    E::Replay(n) => (ModuleReason::Replay, Some(n)),
                    E::ClosedVerification => (ModuleReason::ClosedVerification, None),
                    E::Protocol(_) => (ModuleReason::Verification, None),
                    E::Import { caller, .. } => (ModuleReason::Import, Some(caller)),
                };
                let mut diagnostic = ModuleDiagnostic::new(reason);
                diagnostic.module = module.cloned();
                if let E::Import {
                    caller,
                    error: edge,
                } = &error
                    && let Some(proof) = std::iter::once(app)
                        .chain(relays.iter().copied())
                        .find(|p| p.logical_name().replace('/', "::") == *caller)
                {
                    diagnostic = proof.import_diagnostic(edge);
                }
                ModuleFailure {
                    error,
                    diagnostic: Box::new(diagnostic),
                }
            })
    }
}

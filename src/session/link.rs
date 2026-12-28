//! In-process linking. Reconstruct every proof input from the *selected*
//! sources. Public projections, checksums and audit DTOs are not link inputs.
use super::*;
mod protocol;
#[cfg(test)]
mod tests;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq)]
pub enum LinkError {
    Entry,
    MissingSource(String),
    MissingProof(String),
    Duplicate(String),
    Cycle(String),
    Unused(String),
    Input(String),
    Replay(String),
    Import { caller: String, error: ReuseError },
    ClosedVerification,
    Protocol(Box<super::protocol::Failure>),
}
impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "application link: {self:?}")
    }
}
impl Error for LinkError {}

/// Descriptive only. A source-closed provider is checked as one atomic unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkStep {
    Provider {
        root: String,
        modules: Vec<String>,
    },
    Caller {
        module: String,
        imports: Vec<String>,
        reuse: ReuseKind,
    },
}

/// The executable unit is always the closed application. Keep the immutable
/// issuances alive for replay; no proof-only model is passed to the runtime.
pub struct LinkedApplication<'a> {
    preview: VerificationPreview,
    checked_protocols: Option<super::protocol::LinkedReport>,
    delivery_steps: usize,
    steps: Vec<LinkStep>,
    app: &'a VerifiedCaller,
    relays: Vec<&'a VerifiedCaller>,
    providers: Vec<&'a VerifiedProvider>,
}
impl fmt::Debug for LinkedApplication<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LinkedApplication")
            .field("steps", &self.steps)
            .finish_non_exhaustive()
    }
}
impl LinkedApplication<'_> {
    /// Recheck this exact set of issuances against the selected source snapshot,
    /// including the final closed VIR and report. Not a certificate checker.
    pub fn replay(&self, session: &CompilerSession) -> Result<(), LinkError> {
        let fresh = session.link_application(self.app, &self.relays, &self.providers)?;
        if self.steps != fresh.steps
            || self.preview != fresh.preview
            || self.delivery_steps != fresh.delivery_steps
            || self.checked_protocols != fresh.checked_protocols
        {
            return Err(LinkError::Replay(
                self.app.logical_name().replace('/', "::"),
            ));
        }
        Ok(())
    }
    /// Private delivery reprojection, charged before the application routes
    /// from the same budget. Excludes the ordinary closed verification.
    pub fn delivery_steps(&self) -> usize {
        self.delivery_steps
    }
    /// Mandatory direct-link checks for migrated operations, if selected.
    pub fn checked_protocols(&self) -> Option<&super::protocol::LinkedReport> {
        self.checked_protocols.as_ref()
    }
    pub fn steps(&self) -> &[LinkStep] {
        &self.steps
    }
    pub fn preview(&self) -> &VerificationPreview {
        &self.preview
    }
    pub fn validated_unit(&self) -> &crate::ValidatedVirUnit {
        self.preview
            .validated_unit()
            .expect("checked closed application")
    }
}

// A checked preview alone is not sufficient for the final link gate.
pub(super) fn check_closed_application(preview: &VerificationPreview) -> Result<(), LinkError> {
    if !preview.is_checked()
        || !preview
            .verification()
            .is_some_and(|report| report.trust_report().entries().is_empty())
    {
        return Err(LinkError::ClosedVerification);
    }
    Ok(())
}

struct Plan<'a> {
    callers: BTreeMap<String, &'a VerifiedCaller>,
    // A provider's private source dependencies cannot be replaced separately.
    providers: BTreeMap<String, &'a VerifiedProvider>,
    views: BTreeMap<String, &'a AuthorizedModule>,
}
impl<'a> Plan<'a> {
    fn new(
        app: &'a VerifiedCaller,
        relays: &[&'a VerifiedCaller],
        providers: &[&'a VerifiedProvider],
    ) -> Result<Self, LinkError> {
        let mut plan = Self {
            callers: BTreeMap::new(),
            providers: BTreeMap::new(),
            views: BTreeMap::new(),
        };
        for &p in providers {
            for (name, view) in p.modules() {
                if plan.providers.insert(name.clone(), p).is_some() {
                    return Err(LinkError::Duplicate(name.clone()));
                }
                plan.views.insert(name.clone(), view);
            }
        }
        for caller in std::iter::once(app).chain(relays.iter().copied()) {
            let name = caller.logical_name().replace('/', "::");
            if plan.providers.contains_key(&name)
                || plan.callers.insert(name.clone(), caller).is_some()
            {
                return Err(LinkError::Duplicate(name));
            }
            if let Some(view) = caller.relay() {
                plan.views.insert(name, view);
            } else if !std::ptr::eq(caller, app) {
                return Err(LinkError::Entry);
            }
        }
        Ok(plan)
    }

    // Stable iterative postorder, independent of the order of supplied proofs.
    fn order(&self, root: &str) -> Result<Vec<String>, LinkError> {
        let mut stack = vec![(root, false)];
        let mut referenced = BTreeSet::new();
        let mut active = BTreeSet::new();
        let mut done = BTreeSet::new();
        let mut order = Vec::new();
        while let Some((name, finish)) = stack.pop() {
            referenced.insert(name);
            if done.contains(name) {
                continue;
            }
            if finish {
                active.remove(name);
                done.insert(name);
                order.push(name.to_owned());
            } else if let Some(p) = self.providers.get(name) {
                if !done.contains(p.root_path()) {
                    order.push(p.root_path().to_owned());
                    done.extend(p.modules().keys().map(String::as_str));
                }
            } else {
                let caller = self
                    .callers
                    .get(name)
                    .ok_or_else(|| LinkError::MissingProof(name.into()))?;
                if !active.insert(name) {
                    return Err(LinkError::Cycle(name.into()));
                }
                stack.push((name, true));
                stack.extend(
                    caller
                        .assumptions()
                        .keys()
                        .rev()
                        .map(|k| (k.as_str(), false)),
                );
            }
        }
        // Reaching a dependency of a bundle alone cannot justify selecting
        // an unrelated root (or its other private dependencies).
        for provider in self.providers.values() {
            if !referenced.contains(provider.root_path()) {
                return Err(LinkError::Unused(provider.root_path().into()));
            }
        }
        for name in self.callers.keys() {
            if !done.contains(name.as_str()) {
                return Err(LinkError::Unused(name.clone()));
            }
        }
        Ok(order)
    }
}

impl CompilerSession {
    fn link_subset<'a>(
        &self,
        paths: impl Iterator<Item = &'a str>,
        entry: Option<&str>,
    ) -> Result<Self, LinkError> {
        let mut sources = Vec::new();
        for path in paths {
            let db = self.sources();
            let file = db
                .id(&path.replace("::", "/"))
                .and_then(|id| db.entry(id))
                .ok_or_else(|| LinkError::MissingSource(path.into()))?;
            sources.push(file.clone());
        }
        let db = SourceDatabase::new(sources).map_err(|_| LinkError::Entry)?;
        match entry {
            Some(name) => Self::modules(db, self.requested().clone(), name),
            None => Self::new(db, self.requested().clone()),
        }
        .map_err(|_| LinkError::Entry)
    }

    /// Replay independent evidence in dependency order against this complete
    /// application snapshot. Then check the real resolved ABI and bodies with
    /// the ordinary closed verifier. Repeating this operation repeats replay.
    /// ```compile_fail
    /// use nera::session::{CompilerSession, VerifiedCaller};
    /// use nera::verifier::summary::audit::SummaryAudit;
    /// fn substitute(s:&CompilerSession, app:&VerifiedCaller, audit:&SummaryAudit) {
    ///     s.link_application(app, &[], &[audit]);
    /// }
    /// ```
    pub fn link_application<'a>(
        &self,
        app: &'a VerifiedCaller,
        relays: &[&'a VerifiedCaller],
        providers: &[&'a VerifiedProvider],
    ) -> Result<LinkedApplication<'a>, LinkError> {
        let logical = self.entry_source().ok_or(LinkError::Entry)?;
        if app.logical_name() != logical || app.relay().is_some() {
            return Err(LinkError::Entry);
        }
        let root = logical.replace('/', "::");
        let plan = Plan::new(app, relays, providers)?;
        let order = plan.order(&root)?;
        for file in self.sources().entries() {
            let path = file.logical_name().replace('/', "::");
            if !plan.callers.contains_key(&path) && !plan.providers.contains_key(&path) {
                return Err(LinkError::MissingProof(path));
            }
        }
        let mut steps = Vec::new();
        for name in order {
            if let Some(&provider) = plan.providers.get(&name) {
                let session =
                    self.link_subset(provider.modules().keys().map(String::as_str), None)?;
                if !provider.matches_session(&session, &name) {
                    return Err(LinkError::Input(name));
                }
                if !provider
                    .reissue(&session)
                    .is_ok_and(|fresh| fresh == *provider)
                {
                    return Err(LinkError::Replay(name));
                }
                steps.push(LinkStep::Provider {
                    root: name,
                    modules: provider.modules().keys().cloned().collect(),
                });
                continue;
            }
            let caller = plan.callers[&name];
            let entry = if name == root {
                self.entry.as_deref()
            } else {
                None
            };
            let session = self.link_subset(std::iter::once(name.as_str()), entry)?;
            let imports = caller
                .assumptions()
                .keys()
                .map(|k| {
                    plan.views
                        .get(k)
                        .copied()
                        .ok_or_else(|| LinkError::MissingProof(k.clone()))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let reuse =
                caller
                    .check_reuse(&session, &imports)
                    .map_err(|error| LinkError::Import {
                        caller: name.clone(),
                        error,
                    })?;
            if !caller.replay_matches(&name) {
                return Err(LinkError::Replay(name));
            }
            steps.push(LinkStep::Caller {
                module: name,
                imports: caller.assumptions().keys().cloned().collect(),
                reuse,
            });
        }
        let preview = self
            .verify(&logical)
            .map_err(|_| LinkError::ClosedVerification)?;
        check_closed_application(&preview)?;
        let mut linked = LinkedApplication {
            preview,
            delivery_steps: 0,
            checked_protocols: None,
            steps,
            app,
            relays: relays.to_vec(),
            providers: providers.to_vec(),
        };
        let mut budget = crate::predicate_logic::LogicBudget::default();
        linked.delivery_steps = linked
            .check_deliveries(self, &mut budget)
            .map_err(|e| LinkError::Protocol(Box::new(e)))?;
        linked.checked_protocols = linked
            .check_migrated(&mut budget)
            .map_err(|e| LinkError::Protocol(Box::new(e)))?;
        Ok(linked)
    }
}

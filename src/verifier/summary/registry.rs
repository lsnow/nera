//! Private publication boundary. Mutable diagnostic DTOs never enter call transfer.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(crate) struct SummaryRegistry {
    binding: SummaryBinding,
    // SCC trials share sealed interfaces instead of cloning every earlier
    // function's evidence/resources on each iteration.
    entries: BTreeMap<String, std::sync::Arc<FunctionSummary>>,
    assumptions: BTreeSet<String>,
    pub(crate) proposing: Option<SummaryBinding>,
    pub(crate) links: links::Plan,
}
impl SummaryRegistry {
    pub fn new(binding: SummaryBinding) -> Self {
        Self {
            binding,
            entries: BTreeMap::new(),
            assumptions: BTreeSet::new(),
            proposing: None,
            links: Default::default(),
        }
    }
    /// Local instruction replay only. Re-close a dependency-free leaf from
    /// this checked implementation, never a caller-provided summary DTO.
    pub(in crate::verifier) fn replay_leaf(
        preview: &crate::verification::VerificationPreview,
        caller: VirFunctionId,
        callee: VirFunctionId,
        target: &crate::VirCallTarget,
    ) -> Option<Self> {
        let report = preview.verification()?;
        let leaf = report.functions().get(&callee)?;
        let s = leaf.summary();
        if !preview.is_checked()
            || !report.trust_report().entries().is_empty()
            || !leaf.is_verified()
            || !s.closed
            || s.state != SummaryState::Closed
            || !s.dependencies.is_empty()
            || !s.call_uses.is_empty()
            || s.recursion.is_some()
            || preview
                .validated_unit()?
                .resolve()
                .ok()?
                .runtime()
                .call_target_id(target)
                != Some(callee)
        {
            return None;
        }
        let mut registry = Self::new(report.functions().get(&caller)?.summary().binding.clone());
        registry.links.insert(callee, s.link_requirements.clone());
        let mut candidate = s.clone();
        candidate.state = SummaryState::Candidate;
        candidate.closed = false;
        registry.close(&target.symbol, &mut candidate, leaf.cfg());
        (registry.get(target) == Some(s)).then_some(registry)
    }
    pub fn get(&self, target: &crate::VirCallTarget) -> Option<&FunctionSummary> {
        self.entries
            .get(&target.symbol)
            .filter(|s| {
                s.parameters == target.signature.parameters && s.results == target.signature.results
            })
            .map(|s| s.as_ref())
    }
    pub(in crate::verifier) fn structural_goal(
        &self,
        id: VirFunctionId,
    ) -> Option<structural::Goal> {
        self.binding.unit.structural.get(&id).copied()
    }
    pub(in crate::verifier) fn structural_body(
        &self,
        program: &ResolvedVirUnit<'_>,
        config: CfgAnalysisConfig,
        target: &crate::VirCallTarget,
        id: VirFunctionId,
    ) -> Option<&FunctionSummary> {
        let s = self.get(target)?;
        (!self.is_inductive(&target.symbol)
            && program.runtime().call_target_id(target) == Some(id)
            && s.binding.function == id
            && s.binding.config == config
            && s.binding.unit.application_entry == program.application_entry()
            && &s.binding.unit.implementation == program.validated()
            && s.structural_authorized())
        .then_some(s)
    }
    pub fn is_inductive(&self, name: &str) -> bool {
        self.assumptions.contains(name)
    }

    /// An actual closed effect summary, never a user frame declaration or an
    /// SCC hypothesis. Call transfer still checks preconditions and records its
    /// normal dependency/audit evidence even when loop content havoc is skipped.
    pub fn preserves_loop_contents(&self, target: &crate::VirCallTarget) -> bool {
        !self.is_inductive(&target.symbol)
            && self.get(target).is_some_and(|s| {
                s.closed
                    && s.audit_complete
                    && s.state == SummaryState::Closed
                    && matches!(&s.effects.may_write, Knowledge::Known(writes) if writes.is_empty())
                    && matches!(&s.effects.may_free, Knowledge::Known(frees) if frees.is_empty())
            })
    }

    /// Scoped trial registry. This clone is discarded, never promoted in place.
    pub fn trial(&self, candidates: &BTreeMap<String, FunctionSummary>) -> Self {
        let mut trial = self.clone();
        trial.assumptions = candidates.keys().cloned().collect();
        trial.entries.extend(
            candidates
                .iter()
                .map(|(name, s)| (name.clone(), std::sync::Arc::new(s.clone()))),
        );
        trial
    }

    /// Atomic publication boundary: complete membership, final replay, external
    /// dependencies, safety and post-fixed-point coverage are all required.
    pub fn publish_component<'a>(
        &mut self,
        summaries: &mut BTreeMap<String, FunctionSummary>,
        candidates: &BTreeMap<String, FunctionSummary>,
        final_cfg: impl Fn(VirFunctionId) -> Option<&'a crate::verifier::FunctionCfgAnalysis>,
    ) -> bool {
        let mut members = summaries
            .values()
            .map(|s| s.binding.function)
            .collect::<Vec<_>>();
        members.sort();
        if !self.assumptions.is_empty()
            || summaries.is_empty()
            || summaries.keys().ne(candidates.keys())
            || summaries.iter().any(|(name, s)| {
                !self.ready(name, s)
                    || (s.extraction.is_some()
                        && final_cfg(s.binding.function)
                            .and_then(|cfg| projection::segment_returns(s, cfg))
                            .is_none())
                    || !s.recursion.as_ref().is_some_and(|r| {
                        r.outcome == SccOutcome::Closed
                            && r.final_recheck
                            && r.members == members
                            && r.final_candidates
                                .iter()
                                .map(|c| c.function)
                                .eq(members.iter().copied())
                            && r.final_candidates.iter().all(|c| {
                                candidates.values().any(|s| {
                                    s.binding.function == c.function
                                        && s.extraction == c.extraction
                                        && s.drain == c.drain
                                        && s.normal_returns == c.normal_returns
                                })
                            })
                            && r.iterations > 0
                            && r.iterations <= self.binding.config.summary_limits.max_iterations
                            && r.body_analyses >= members.len().saturating_mul(2)
                            && r.body_analyses
                                <= self.binding.config.summary_limits.max_body_analyses
                    })
                    || !recursive::covers(&candidates[name], s)
                    || s.call_uses.iter().any(|c| match c.outcome {
                        CallSummaryOutcome::Inductive => !candidates.contains_key(&c.symbol),
                        CallSummaryOutcome::Applied => !self.entries.contains_key(&c.symbol),
                        _ => true,
                    })
            })
        {
            return false;
        }
        let closed = self
            .entries
            .values()
            .map(|s| s.as_ref())
            .chain(summaries.values())
            .map(|s| s.binding.clone())
            .collect::<Vec<_>>();
        for summary in summaries.values_mut() {
            summary.closed = true;
            summary.state = SummaryState::Closed;
            summary.projected_state = SummaryState::Closed;
            for dependency in &mut summary.dependencies {
                if closed.contains(&dependency.binding) {
                    dependency.state = SummaryState::Closed;
                }
            }
            summary.dependency_states = summary
                .dependencies
                .iter()
                .map(|d| d.state.clone())
                .collect();
        }
        self.entries.extend(
            summaries
                .iter()
                .map(|(name, s)| (name.clone(), std::sync::Arc::new(s.clone()))),
        );
        true
    }
    pub fn close(
        &mut self,
        name: &str,
        summary: &mut FunctionSummary,
        cfg: &crate::verifier::FunctionCfgAnalysis,
    ) {
        for dependency in &mut summary.dependencies {
            if self
                .entries
                .values()
                .any(|s| s.binding == dependency.binding)
            {
                dependency.state = SummaryState::Closed;
            }
        }
        summary.dependency_states = summary
            .dependencies
            .iter()
            .map(|d| d.state.clone())
            .collect();
        if cfg.function() != summary.binding.function
            || !self.ready(name, summary)
            || (summary.insertion.is_some() && projection::segment_returns(summary, cfg).is_none())
            || (summary.graft.is_some() && projection::position_returns(summary, cfg).is_none())
        {
            return;
        }
        let unit = &self.binding.unit.implementation;
        // A removed summary annotation must not suppress rechecking. The
        // verified entry and the implementation determine the obligation.
        let retires = cfg
            .function_entry_state()
            .inductive_predicate_holders()
            .next()
            .is_some()
            && crate::vir::inductive_interface::consumes_segment(unit.as_unit(), cfg.function());
        if retires
            != summary
                .inductive
                .as_ref()
                .is_some_and(|p| p.consumes_segment)
            || (retires
                && projection::retirement_returns(summary, unit, cfg.function(), cfg).is_none())
        {
            return;
        }
        // Publication requires all body-call dependencies to have been applied.
        if summary
            .call_uses
            .iter()
            .any(|c| c.outcome != CallSummaryOutcome::Applied)
        {
            return;
        }
        summary.closed = true;
        summary.state = SummaryState::Closed;
        summary.projected_state = SummaryState::Closed;
        self.entries
            .insert(name.into(), std::sync::Arc::new(summary.clone()));
    }
    // A relay has exactly one real dependency. The declaration, observed
    // edge and registered body must agree before publishing its own summary.
    fn inductive_dependency_ready(&self, summary: &FunctionSummary) -> bool {
        match (
            summary.dependencies.as_slice(),
            summary.call_uses.as_slice(),
        ) {
            ([], []) => true,
            ([dep], [call]) => {
                dep.state == SummaryState::Closed
                    && call.outcome == CallSummaryOutcome::Applied
                    && call.observation.dependency.as_ref() == Some(&dep.binding)
                    && !self.is_inductive(&call.symbol)
                    && self.entries.get(&call.symbol).is_some_and(|body| {
                        body.binding == dep.binding
                            && super::inductive::relay_matches(summary, body, &call.observation)
                    })
            }
            _ => false,
        }
    }

    fn ready(&self, name: &str, summary: &FunctionSummary) -> bool {
        self.links
            .get(&summary.binding.function)
            .map_or(&[][..], Vec::as_slice)
            == summary.link_requirements
            && summary.link_requirements == summary.link_shape
            && self.proposing.is_none()
            && summary.pool_applications_match()
            && summary
                .factory
                .as_ref()
                .is_none_or(|proof| summary.factory_world(proof.allocations().count()))
            && summary.version == SUMMARY_SCHEMA_VERSION
            && summary.verifier_profile == SUMMARY_VERIFIER_PROFILE
            && summary.structural_bound()
            && self
                .binding
                .unit
                .implementation
                .runtime()
                .functions
                .iter()
                .any(|f| f.id == summary.binding.function && f.name == name)
            && (!summary.has_delivery() || summary.delivery_profile())
            && (summary.drain.is_none()
                || (super::drain::profile(summary) && summary.recursion.is_some()))
            && (summary.extraction.is_none() || summary.recursion.is_some())
            && (summary.inductive.is_none()
                || (super::inductive::callable_profile(summary)
                    && self.inductive_dependency_ready(summary)))
            && summary.audit_complete
            && summary.binding.unit == self.binding.unit
            && summary.binding.config == self.binding.config
            && summary.state == SummaryState::Candidate
            && summary
                .faults
                .requirements
                .iter()
                .all(|r| r.status.is_proven())
            && matches!(&summary.normal_returns, Knowledge::Known(alternatives)
                if alternatives.iter().any(|a| !a.worlds.is_empty())
                    && alternatives.iter().flat_map(|a| &a.worlds).all(|w|
                        w.effects.may_read != Knowledge::Unknown && w.effects.may_write != Knowledge::Unknown && w.effects.may_free != Knowledge::Unknown))
    }
}

/// Iterative Kosaraju plus a callee-first condensation worklist. Neither the
/// graph walk nor SCC processing uses the host call stack for source recursion.
#[derive(Debug)]
pub(crate) struct Component {
    pub members: Vec<VirFunctionId>,
    pub recursive: bool,
}
pub(crate) fn components(program: &ResolvedVirUnit<'_>) -> Vec<Component> {
    let graph: BTreeMap<_, BTreeSet<_>> = program
        .runtime()
        .functions
        .iter()
        .map(|f| {
            let edges = f
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter_map(|i| {
                    if let crate::VirInstruction::Call { target, .. } = &i.instruction {
                        program.runtime().call_target_id(target)
                    } else {
                        None
                    }
                })
                .collect();
            (f.id, edges)
        })
        .collect();
    let mut reverse: BTreeMap<_, BTreeSet<_>> =
        graph.keys().map(|id| (*id, BTreeSet::new())).collect();
    for (&id, edges) in &graph {
        for edge in edges {
            reverse.get_mut(edge).unwrap().insert(id);
        }
    }
    let mut visited = BTreeSet::new();
    let mut finish = Vec::new();
    for &root in graph.keys() {
        let mut stack = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                finish.push(id);
                continue;
            }
            if !visited.insert(id) {
                continue;
            }
            stack.push((id, true));
            stack.extend(graph[&id].iter().rev().map(|id| (*id, false)));
        }
    }
    visited.clear();
    let mut groups = BTreeMap::new();
    let mut owners = BTreeMap::new();
    for root in finish.into_iter().rev() {
        if visited.contains(&root) {
            continue;
        }
        let mut members = Vec::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            members.push(id);
            stack.extend(reverse[&id].iter().rev().copied());
        }
        members.sort();
        let key = members[0];
        for id in &members {
            owners.insert(*id, key);
        }
        groups.insert(
            key,
            Component {
                recursive: members.len() > 1 || graph[&key].contains(&key),
                members,
            },
        );
    }
    let mut deps: BTreeMap<_, BTreeSet<_>> = groups
        .iter()
        .map(|(&key, c)| {
            (
                key,
                c.members
                    .iter()
                    .flat_map(|id| &graph[id])
                    .map(|id| owners[id])
                    .filter(|id| *id != key)
                    .collect(),
            )
        })
        .collect();
    let mut ordered = Vec::new();
    while let Some(key) = deps
        .iter()
        .find_map(|(&key, deps)| deps.is_empty().then_some(key))
    {
        deps.remove(&key);
        ordered.push(groups.remove(&key).unwrap());
        for set in deps.values_mut() {
            set.remove(&key);
        }
    }
    debug_assert!(groups.is_empty(), "the SCC condensation is acyclic");
    ordered
}

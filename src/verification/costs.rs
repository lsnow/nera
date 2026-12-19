//! Separate written syntax, retained verification records and actual work.
//! None of these projections is a proof input. Durations are never retained.
use super::*;
use crate::{
    GuardedStatePrecisionLoss, VirFunctionId, VirLocation, VirSourceId,
    verifier::{
        FunctionVerification,
        relation::{
            audit::{QueryEvidence, QueryOutcome},
            state::RelationPrecisionLoss,
        },
        summary::{SummaryLoss, SummaryState},
    },
};
pub use crate::{
    frontend::cost::SourceCost,
    verifier::work::{Measurement, Work, measure},
};
use std::collections::BTreeMap;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct QueryCounts {
    pub proven: usize,
    pub refuted: usize,
    pub missing: usize,
    pub budget: usize,
    pub unsupported: usize,
    pub inconsistent: usize,
}
impl QueryCounts {
    pub fn total(self) -> usize {
        self.proven
            + self.refuted
            + self.missing
            + self.budget
            + self.unsupported
            + self.inconsistent
    }
    fn record(&mut self, q: QueryOutcome) {
        match q {
            QueryOutcome::Proven => self.proven += 1,
            QueryOutcome::RefutedCondition => self.refuted += 1,
            QueryOutcome::MissingRelation => self.missing += 1,
            QueryOutcome::BudgetExhausted => self.budget += 1,
            QueryOutcome::UnsupportedTheory => self.unsupported += 1,
            QueryOutcome::InconsistentPremises => self.inconsistent += 1,
        }
    }
}
/// Counts of retained records. Candidate charges, failed checks and queries
/// overlap with other categories; never add them to `total()`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FinalCost {
    pub functions: usize,
    pub cfg: ObligationCounts,
    pub post: ObligationCounts,
    pub proof: ObligationCounts,
    pub cfg_queries: QueryCounts,
    pub proof_queries: QueryCounts,
    pub block_visits: u64,
    pub refinement_visits: u64,
    pub refinement_passes: u64,
    pub attempts: usize,
    pub rejected_obligations: usize,
    pub attempt_errors: usize,
    pub charged_candidate_visits: u64,
    pub call_observations: usize,
    pub trust_entries: usize,
    pub relation_losses: BTreeMap<RelationPrecisionLoss, usize>,
    pub guarded_losses: BTreeMap<GuardedStatePrecisionLoss, usize>,
    pub summary_losses: BTreeMap<SummaryLoss, usize>,
}
impl FinalCost {
    pub fn total(&self) -> usize {
        self.cfg.total() + self.post.total() + self.proof.total()
    }
    fn query(&mut self, q: &QueryEvidence, proof: bool) {
        if proof {
            self.proof_queries.record(q.query.outcome);
        } else {
            self.cfg_queries.record(q.query.outcome);
        }
        for loss in &q.query.precision_losses {
            *self.relation_losses.entry(*loss).or_default() += 1;
        }
    }
    fn body(&mut self, f: &FunctionVerification) {
        self.functions += 1;
        let cfg = f.cfg();
        self.block_visits = self.block_visits.saturating_add(cfg.block_visits());
        self.refinement_visits = self
            .refinement_visits
            .saturating_add(cfg.refinement_block_visits());
        self.refinement_passes += u64::from(cfg.refinement_passes());
        for c in cfg.obligations() {
            self.cfg.observe(c.obligation().status());
        }
        for c in f.postconditions() {
            self.post.observe(c.check().status);
        }
        for c in f.proofs() {
            self.proof.observe(c.status());
            for q in c.relation_queries() {
                self.query(q, true);
            }
        }
        for q in cfg.relation_queries() {
            self.query(q, false);
        }
        for a in cfg.loop_candidate_attempts() {
            self.attempts += 1;
            self.rejected_obligations += a.rejected.len();
            self.attempt_errors += usize::from(a.error.is_some());
            self.charged_candidate_visits =
                self.charged_candidate_visits.saturating_add(a.block_visits);
        }
        for loss in cfg.guarded_precision_losses().values().flatten() {
            *self.guarded_losses.entry(*loss).or_default() += 1;
        }
        if let SummaryState::Unknown(losses) = &f.summary().state {
            for loss in losses {
                *self.summary_losses.entry(*loss).or_default() += 1;
            }
        }
        self.call_observations += f.summary().call_uses.len();
    }
    pub(crate) fn report(report: &ProgramVerification) -> Self {
        let mut costs = Self::default();
        for f in report.functions().values() {
            costs.body(f);
        }
        costs.trust_entries = report.trust_report().entries().len();
        costs
    }
}
/// Concrete typed declarations, after generic expansion. These are not
/// source counts. Inferred candidates are not necessarily selected.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypedCost {
    pub inferred_type: usize,
    pub inferred_loop: usize,
    pub explicit: usize,
    pub predicate_inputs: usize,
    pub predicate_outputs: usize,
    pub assertion_contracts: usize,
    pub frame_contracts: usize,
    pub pure_requires: usize,
    pub pure_ensures: usize,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LayerCost {
    pub retained: FinalCost,
    pub typed: TypedCost,
}
impl VerificationPreview {
    /// Partition by actual function-entry source mapping. No completion means
    /// no report; unlocated functions remain under None, never the root file.
    pub fn verification_costs(&self) -> Option<BTreeMap<Option<VirSourceId>, LayerCost>> {
        use crate::{
            VirContractPosition, VirSpecClauseKind as K, VirSpecClauseOrigin as O,
            VirSpecClauseOwner as Owner,
        };
        let report = self.verification()?;
        let unit = self.validated_unit()?.as_unit();
        let sources: BTreeMap<VirFunctionId, _> = report
            .functions()
            .keys()
            .map(|&function| {
                let source = unit
                    .source_map
                    .source_span(VirLocation::FunctionEntry { function })
                    .map(|s| s.source);
                (function, source)
            })
            .collect();
        let mut rows = BTreeMap::<_, LayerCost>::new();
        for (id, f) in report.functions() {
            rows.entry(sources[id]).or_default().retained.body(f);
        }
        for t in report.trust_report().entries() {
            rows.entry(sources[&t.finding().site().function()])
                .or_default()
                .retained
                .trust_entries += 1;
        }
        for i in unit.specs.predicate_interfaces() {
            let typed = &mut rows.entry(sources[&i.function]).or_default().typed;
            if i.ensures {
                typed.predicate_outputs += 1;
            } else {
                typed.predicate_inputs += 1;
            }
        }
        for c in unit.specs.clauses() {
            let typed = &mut rows
                .entry(sources[&c.location.function()])
                .or_default()
                .typed;
            match c.origin {
                O::InferredType { .. } => typed.inferred_type += 1,
                O::InferredLoop { .. } => typed.inferred_loop += 1,
                O::Explicit { .. } => {
                    typed.explicit += 1;
                    if let Owner::Contract { position, .. } = c.owner {
                        match c.kind {
                            K::Assertion { root } => {
                                typed.assertion_contracts += 1;
                                if matches!(
                                    unit.specs.assertions()[root.get() as usize].kind,
                                    crate::SpecAssertionKind::Footprint { .. }
                                ) {
                                    typed.frame_contracts += 1;
                                }
                            }
                            K::Resource(_) => typed.assertion_contracts += 1,
                            K::U64Range { .. } | K::BoolValue { .. } | K::Logic { .. } => {
                                match position {
                                    VirContractPosition::Requires => typed.pure_requires += 1,
                                    VirContractPosition::Ensures => typed.pure_ensures += 1,
                                }
                            }
                        }
                    }
                }
            }
        }
        Some(rows)
    }
}

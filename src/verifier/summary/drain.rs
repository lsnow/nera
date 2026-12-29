//! A sealed consuming induction. The constructor mask is indexed by
//! declaration position. It is not a bound on the size of any child.
use super::*;
use crate::{VirBlockId, VirLocation, VirPredicateId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DrainSummary {
    pub predicate: VirPredicateId,
    pub fields: Vec<u32>,
    pub exits: Vec<VirBlockId>,
    pub orders: Vec<Vec<u32>>,
    pub descents: std::collections::BTreeMap<VirLocation, u32>,
    pub effects: SummaryEffects,
}
impl DrainSummary {
    pub(in crate::verifier) fn new(
        predicate: VirPredicateId,
        fields: Vec<u32>,
        size: u64,
    ) -> Option<Self> {
        let resources = vec![
            ResourceName::Input {
                parameter: 0,
                payload_offsets: vec![],
            },
            ResourceName::InductiveChild { parameter: 0 },
        ];
        let range = SummaryRange::Exact(ByteRange::new(0, size).ok()?);
        let all = Knowledge::Known(
            resources
                .iter()
                .map(|name| SummaryFootprint {
                    resource: name.clone(),
                    range: range.clone(),
                })
                .collect(),
        );
        Some(Self {
            predicate,
            fields,
            exits: vec![],
            orders: vec![],
            descents: Default::default(),
            effects: SummaryEffects {
                may_read: all.clone(),
                may_write: all,
                may_free: Knowledge::Known(resources),
            },
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Shape {
    pub proof: DrainSummary,
    pub calls: Vec<CallSummaryUse>,
    pub inputs: Vec<ValueMapping>,
    pub resources: Vec<ResourcePostState>,
}

pub(super) fn profile(s: &FunctionSummary) -> bool {
    let (Some(p), Some(shape)) = (&s.drain, &s.drain_shape) else {
        return false;
    };
    let Knowledge::Known(alts) = &s.normal_returns else {
        return false;
    };
    let [a] = alts.as_slice() else { return false };
    let [input] = s.input_resources.as_slice() else {
        return false;
    };
    let [dep] = s.dependencies.as_slice() else {
        return false;
    };
    let count = p.exits.len();
    if !s.structural_bound()
        || p != &shape.proof
        || s.call_uses != shape.calls
        || s.inputs != shape.inputs
        || s.input_resources != shape.resources
        || dep.binding != s.binding
        || !s.audit_complete
        || s.inductive.is_some()
        || s.extraction.is_some()
        || s.factory.is_some()
        || s.insertion.is_some()
        || !s.link_requirements.is_empty()
        || s.effects != s.effects_shape
        || s.effects != p.effects
        || s.faults.requirements != s.evidence_shape
        || s.faults.requirements.iter().any(|r| !r.status.is_proven())
        || p.fields.len() < 2
        || 1usize.checked_shl(p.fields.len() as u32) != Some(count)
        || p.orders.len() != count
        || s.return_count != count
        || !a.guard.is_empty()
        || a.worlds.len() != count
        || a.worlds != s.world_shapes
        || s.call_uses.len() != p.descents.len()
        || input.name
            != (ResourceName::Input {
                parameter: 0,
                payload_offsets: vec![],
            })
        || input.liveness != LivenessState::Live
        || input.ownership != OwnershipState::Owned
    {
        return false;
    }
    let mut sites = std::collections::BTreeSet::new();
    for c in &s.call_uses {
        let o = &c.observation;
        let Some(crate::VerifierFindingSite::Runtime(site)) = o.finding.map(|f| f.site()) else {
            return false;
        };
        if !p.descents.contains_key(&site)
            || !sites.insert(site)
            || c.outcome != CallSummaryOutcome::Inductive
            || o.dependency.as_ref() != Some(&s.binding)
            || o.mapping_loss.is_some()
            || o.worlds.len() != count
            || !o.worlds.iter().enumerate().all(|(i, w)| {
                w.return_evidence == i
                    && w.alternative == 0
                    && w.effects == s.effects
                    && w.resources.len() == 1
                    && w.resources[0].formal == input.name
                    && w.results.len() == 1
                    && w.guard.is_empty()
            })
        {
            return false;
        }
    }
    p.fields.iter().all(|f| p.descents.values().any(|v| v == f))
        && a.worlds.iter().enumerate().all(|(mask, w)| {
            let [dead] = w.resources.as_slice() else {
                return false;
            };
            let order = &p.orders[mask];
            w.return_evidence == mask
                && w.effects == p.effects
                && w.links.is_empty()
                && w.values.len() == 1
                && dead.name == input.name
                && dead.size == input.size
                && dead.liveness == LivenessState::Dead
                && dead.ownership == OwnershipState::Unowned
                && order.len() == mask.count_ones() as usize
                && p.fields
                    .iter()
                    .enumerate()
                    .all(|(bit, field)| order.contains(field) == (mask & (1 << bit) != 0))
        })
}
pub(in crate::verifier) fn authorized(s: &FunctionSummary) -> bool {
    let Some(r) = &s.recursion else { return false };
    let [candidate] = r.final_candidates.as_ref() else {
        return false;
    };
    s.closed
        && s.state == SummaryState::Closed
        && s.state == s.projected_state
        && s.recursion == s.recursion_shape
        && r.outcome == SccOutcome::Closed
        && r.final_recheck
        && r.members == [s.binding.function]
        && candidate.function == s.binding.function
        && candidate.drain == s.drain
        && candidate.normal_returns == s.normal_returns
        && s.dependencies
            .iter()
            .all(|d| d.state == SummaryState::Closed)
        && profile(s)
}

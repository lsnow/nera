//! The verified, implementation-side interface for a conditional single-owner result.
//! Input 0/1 owns a nonempty null-terminated attached predicate; 2 is only a
//! selector. Hits return the original selected member with the shortened input
//! in its slot. Misses return the entire unchanged input. No fresh resources.
use super::*;
use crate::verifier::inductive::extraction::Case;
use crate::{VirBlockId, VirLocation, VirPredicateId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractionSummary {
    pub(in crate::verifier) plan: crate::verifier::inductive::extraction::Plan<Case>,
    pub predicate: VirPredicateId,
    pub descent: VirLocation,
    /// In return-evidence order; two exits use the strict-child IH.
    pub exits: Vec<(Case, VirBlockId)>,
    pub effects: SummaryEffects,
}

impl ExtractionSummary {
    pub(crate) fn equality_selector(&self) -> bool {
        self.plan.equality_selector()
    }
}

mod descent;

pub(super) fn descent(s: &FunctionSummary, e: &ExtractionSummary) -> bool {
    descent::check(s, e).is_some()
}

#[cfg(test)]
pub(super) fn legacy_descent(s: &FunctionSummary, e: &ExtractionSummary) -> bool {
    let ([call], [dep]) = (s.call_uses.as_slice(), s.dependencies.as_slice()) else {
        return false;
    };
    let o = &call.observation;
    Case::covers(e.exits.iter().map(|p| p.0))
        && dep.binding == s.binding
        && call.outcome == CallSummaryOutcome::Inductive
        && o.dependency.as_ref() == Some(&s.binding)
        && o.mapping_loss.is_none()
        && o.finding.map(|f| f.site()) == Some(crate::VerifierFindingSite::Runtime(e.descent))
        && o.worlds.iter().map(|w| w.return_evidence).eq(e
            .exits
            .iter()
            .enumerate()
            .filter_map(|(i, (c, _))| c.has_child().then_some(i)))
        && o.worlds.iter().all(|w| {
            w.effects == e.effects
                && w.alternative == 0
                && w.guard.is_empty()
                && w.results.len() == s.results.len()
                && w.resources.len() == 2
        })
}

#[cfg(test)]
pub(super) fn profile(s: &FunctionSummary) -> bool {
    let Some(e) = &s.extraction else { return false };
    let Knowledge::Known(alts) = &s.normal_returns else {
        return false;
    };
    let [a] = alts.as_slice() else { return false };
    let [call] = s.call_uses.as_slice() else {
        return false;
    };
    let [dep] = s.dependencies.as_slice() else {
        return false;
    };
    let [input] = s.input_resources.as_slice() else {
        return false;
    };
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let Some(shape) = s.extraction_shape.as_ref() else {
        return false;
    };
    if e != &shape.proof
        || s.call_uses != shape.calls
        || s.inputs != shape.inputs
        || s.input_resources != shape.resources
        || call
            .observation
            .worlds
            .iter()
            .map(|w| w.return_evidence)
            .ne(1..e.exits.len())
        || call.observation.worlds.iter().any(|w| {
            w.effects != e.effects
                || w.alternative != 0
                || !w.guard.is_empty()
                || w.results.len() != 2
                || w.resources.len() != 2
        })
        || s.inductive.is_some()
        || !s.link_requirements.is_empty()
        || !s.audit_complete
        || s.effects != s.effects_shape
        || s.effects != e.effects
        || !matches!(s.effects.may_free,Knowledge::Known(ref v) if v.is_empty())
        || !matches!(s.effects.may_read,Knowledge::Known(ref v) if !v.is_empty())
        || !matches!(s.effects.may_write,Knowledge::Known(ref v) if !v.is_empty())
        || dep.binding != s.binding
        || call.outcome != CallSummaryOutcome::Inductive
        || call.observation.dependency.as_ref() != Some(&s.binding)
        || call.observation.finding.map(|f| f.site())
            != Some(crate::VerifierFindingSite::Runtime(e.descent))
        || call.observation.mapping_loss.is_some()
        || input.name != root
        || !a.guard.is_empty()
        || a.worlds.len() != 5
        || a.worlds != s.world_shapes
        || s.return_count != 5
        || e.exits.iter().map(|p| p.0).ne([
            Case::Singleton,
            Case::LastChild,
            Case::Here,
            Case::ThereMiss,
            Case::ThereHit,
        ])
        || s.faults.requirements != s.evidence_shape
        || s.faults.requirements.iter().any(|r| !r.status.is_proven())
    {
        return false;
    }
    a.worlds.iter().enumerate().all(|(i, w)| {
        let [addr, token] = w.values.as_slice() else {
            return false;
        };
        let (SummaryValue::Pointer(p), SummaryValue::Permission(t)) = (&addr.value, &token.value)
        else {
            return false;
        };
        let hit = matches!(e.exits[i].0, Case::Here | Case::ThereHit);
        let name = if hit {
            ResourceName::InductiveChild { parameter: 0 }
        } else {
            root.clone()
        };
        w.return_evidence == i
            && w.effects == e.effects
            && w.links.is_empty()
            && p.resource == Knowledge::Known(name.clone())
            && p.offset == U64Interval::exact(0)
            && p.domain == SummaryDomain::Allocation
            && t.resource == p.resource
            && t.authority == SummaryAuthority::Owner
            && t.availability == PermissionAvailability::Available
            && t.free == FreeCapability::Yes
            && t.access == AccessPermission::Write
            && matches!(t.range, SummaryRange::Exact(r) if r.start()==0 && r.end()==input.size)
            && w.resources.len() == 1 + usize::from(hit)
            && w.resources.iter().any(|r| r.name == root)
            && w.resources.iter().any(|r| r.name == name)
            && w.resources.iter().all(|r| {
                r.liveness == LivenessState::Live
                    && r.ownership == OwnershipState::Owned
                    && r.storage == ResourceStorage::Input
                    && r.size == input.size
                    && r.alignment == input.alignment
                    && r.region == input.region
            })
    })
}

pub(crate) fn authorized(s: &FunctionSummary) -> bool {
    let Some(r) = s.recursion.as_ref() else {
        return false;
    };
    let [c] = r.final_candidates.as_ref() else {
        return false;
    };
    s.closed
        && s.state == SummaryState::Closed
        && s.state == s.projected_state
        && s.recursion == s.recursion_shape
        && r.outcome == SccOutcome::Closed
        && r.final_recheck
        && r.members == [s.binding.function]
        && c.function == s.binding.function
        && c.normal_returns == s.normal_returns
        && c.extraction == s.extraction
        && s.dependencies
            .iter()
            .all(|d| d.state == SummaryState::Closed)
        && s.extraction.is_some()
        && s.delivery_profile()
}

#[cfg(test)]
#[test]
fn extraction_authorization_requires_each_disposition_and_the_exact_recursive_evidence() {
    let input = crate::SourceFile::from_text(
        "sealed.nera",
        include_str!("../../../tests/support/intrusive-extract-sealed.nera"),
    );
    let code = crate::analyze(&input);
    let unit = code.vir().unwrap().resolve().unwrap();
    let cfg = CfgAnalysisConfig::default();
    let verified = crate::verify_program(&unit, cfg).unwrap();
    let f = unit.runtime().functions[1].id;
    let summary = verified.functions()[&f].summary();
    assert!(authorized(summary));
    let reject = |s: FunctionSummary| {
        assert!(!authorized(&s));
        assert!(s.validate_structure(&unit, f, cfg).is_err());
        assert!(!recursive::covers(summary, &s));
    };
    for i in 0..5 {
        let mut t = summary.clone();
        t.extraction.as_mut().unwrap().exits.remove(i);
        reject(t);
        for j in 0..5 {
            let mut t = summary.clone();
            let Knowledge::Known(alts) = &mut t.normal_returns else {
                panic!()
            };
            let w = &mut alts[0].worlds[i];
            match j {
                0 => w.effects.may_write = Knowledge::Known(vec![]),
                1 => w.effects.may_read = Knowledge::Unknown,
                2 => {
                    w.resources.remove(0);
                }
                3 => {
                    let SummaryValue::Permission(p) = &mut w.values[1].value else {
                        panic!()
                    };
                    p.resource = Knowledge::Known(ResourceName::Fresh(0));
                }
                _ => w.return_evidence = (i + 1) % 5,
            }
            reject(t);
        }
    }
    for i in 0..4 {
        let mut t = summary.clone();
        t.call_uses[0].observation.worlds.remove(i);
        reject(t);
    }
    let mut t = summary.clone();
    t.input_resources[0].liveness = LivenessState::Dead;
    reject(t);
    let mut t = summary.clone();
    t.extraction = None;
    reject(t);
    let mut t = summary.clone();
    t.recursion.as_mut().unwrap().final_recheck = false;
    assert!(!authorized(&t));
    assert!(t.validate_structure(&unit, f, cfg).is_err());
}

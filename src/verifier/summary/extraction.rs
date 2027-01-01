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
    let exits = summary.extraction.as_ref().unwrap().exits.len();
    assert_eq!(exits, 5);
    for i in 0..exits {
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
                _ => w.return_evidence = (i + 1) % exits,
            }
            reject(t);
        }
    }
    let worlds = summary.call_uses[0].observation.worlds.len();
    assert_eq!(worlds, 4);
    for i in 0..worlds {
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

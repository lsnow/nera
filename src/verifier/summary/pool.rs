//! The private CFG witness is not reconstructed from the public observations.
//! Check the latter against it before publication and during DTO validation.
use super::*;
use crate::verifier::{VerifierFindingSite, owner_sets::symbolic::PoolEvent};

impl FunctionSummary {
    pub(super) fn pool_applications_match(&self) -> bool {
        let Some(proof) = self.pool_proof() else {
            return true;
        };
        let mut calls = self.call_uses.iter();
        for record in &proof.events {
            let PoolEvent::Consume {
                callee,
                root,
                prefix,
                tail,
                frame,
            } = &record.event
            else {
                continue;
            };
            let Some(call) = calls.next() else {
                return false;
            };
            let obs = &call.observation;
            let Some(binding) = &obs.dependency else {
                return false;
            };
            let [(p, _), (t, _), _] = obs.arguments.as_slice() else {
                return false;
            };
            if call.outcome != CallSummaryOutcome::Applied
                || binding.function != *callee
                || binding.config != self.binding.config
                || binding.unit != self.binding.unit
                || obs.finding.map(|f| f.site())
                    != Some(VerifierFindingSite::Runtime(record.location))
                || obs.case_ordinal != record.case
                || obs.mapping_loss.is_some()
                || (*p, *t) != (root.pointer, root.permission)
                || obs.worlds.is_empty()
                || obs.worlds.iter().any(|w| {
                    !w.resources
                        .iter()
                        .map(|r| &r.allocation)
                        .eq(prefix.iter().chain([tail]))
                        || w.resources.iter().enumerate().any(|(index, r)| {
                            let expected = if index == 0 {
                                ResourceName::Input {
                                    parameter: 0,
                                    payload_offsets: vec![],
                                }
                            } else {
                                ResourceName::InductiveChild { parameter: 0 }
                            };
                            r.formal != expected
                                || r.base != 0
                                || frame.binary_search(&r.allocation).is_ok()
                        })
                })
            {
                return false;
            }
        }
        calls.next().is_none() && !self.call_uses.is_empty()
    }
}

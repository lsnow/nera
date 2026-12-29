//! Structural proof obligations belong to the checked implementation, not to
//! a possibly empty set of projected proofs. The index is not a call recipe:
//! it can require a proof, never supply a result, permission or disposition.
use super::*;
use crate::{
    VirFunction,
    VirInterfaceStorage::{Direct, Indirect},
    VirInterfaceTransfer::{self, Copy, Move},
    VirPredicateId, VirUnit,
};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Interface {
    parameters: &'static [VirInterfaceTransfer],
    result: crate::VirInterfaceEffect,
    pub recursive: bool,
}

// Shapes of the existing proof adapters. A matching ABI alone does not
// even request one: the declaration and VIR admission must match as well.
const OWNER: crate::VirInterfaceEffect = crate::VirInterfaceEffect {
    transfer: Move,
    storage: Direct,
};
pub(in crate::verifier) const STEP: Interface = Interface {
    parameters: &[Move, Copy],
    result: OWNER,
    recursive: true,
};
pub(in crate::verifier) const PAIR: Interface = Interface {
    parameters: &[Move, Move],
    result: OWNER,
    recursive: false,
};
pub(in crate::verifier) const PRODUCT: Interface = Interface {
    parameters: &[Move, Move],
    result: crate::VirInterfaceEffect {
        transfer: Move,
        storage: Indirect,
    },
    recursive: false,
};
pub(in crate::verifier) const CONSUMER: Interface = Interface {
    parameters: &[Move],
    result: crate::VirInterfaceEffect {
        transfer: Copy,
        storage: Direct,
    },
    recursive: true,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Goal {
    pub interface: Interface,
    // An ambiguous declaration is still reserved, never an ordinary call.
    pub predicate: Option<VirPredicateId>,
}
impl Goal {
    pub(in crate::verifier) fn derive(unit: &VirUnit, f: &VirFunction) -> Option<Self> {
        use crate::vir::inductive_interface as admission;
        if unit.specs.predicates().is_empty() {
            return None;
        }
        let (interface, predicate) = if admission::extraction_candidate(unit, f) {
            (
                STEP,
                match unit.specs.predicates() {
                    [p] => Some(p.id),
                    _ => None,
                },
            )
        } else if let Some(p) = admission::insertion_predicate(unit, f) {
            (PAIR, Some(p))
        } else if let Some(p) = admission::position_transfer(unit, f) {
            (PRODUCT, Some(p))
        } else {
            (CONSUMER, Some(admission::position_drain(unit, f)?))
        };
        Some(Self {
            interface,
            predicate,
        })
    }
    pub(super) fn index(unit: &VirUnit) -> BTreeMap<VirFunctionId, Self> {
        unit.runtime
            .functions
            .iter()
            .filter_map(|f| Some((f.id, Self::derive(unit, f)?)))
            .collect()
    }
    fn accepts(self, s: &FunctionSummary) -> bool {
        let Some(predicate) = self.predicate else {
            return false;
        };
        let (interface, actual) = match (&s.extraction, &s.insertion, &s.graft, &s.drain) {
            (Some(p), None, None, None) => (STEP, p.predicate),
            (None, Some(p), None, None) => (PAIR, p.predicate),
            (None, None, Some(p), None) => (PRODUCT, p.predicate),
            (None, None, None, Some(p)) => (CONSUMER, p.predicate),
            _ => return false,
        };
        let Some(entry) = s
            .binding
            .unit
            .implementation
            .runtime()
            .abis
            .function(s.binding.function)
        else {
            return false;
        };
        let abi = &entry.signature;
        interface == self.interface
            && predicate == actual
            && abi.physical().parameters == s.parameters
            && abi.physical().results == s.results
            && abi
                .parameters()
                .iter()
                .map(|b| b.interface().transfer)
                .eq(interface.parameters.iter().copied())
            && matches!(abi.results(),[out] if out.interface()==interface.result)
    }
}
impl FunctionSummary {
    pub(super) fn structural_bound(&self) -> bool {
        self.delivery_bound()
            && self.drain.is_some() == self.drain_shape.is_some()
            && match self.binding.unit.structural.get(&self.binding.function) {
                Some(goal) => goal.accepts(self),
                None => !self.has_delivery() && self.drain.is_none(),
            }
    }
    pub(in crate::verifier) fn structural_authorized(&self) -> bool {
        self.structural_bound()
            && self.closed
            && self.state == SummaryState::Closed
            && self.projected_state == self.state
            && self.audit_complete
            && self.effects == self.effects_shape
            && self.link_requirements.is_empty()
            && if self.extraction.is_some() {
                extraction::authorized(self)
            } else if self.drain.is_some() {
                drain::authorized(self)
            } else {
                self.has_delivery() && self.delivery_profile()
            }
    }
}

//! Read-only facts from one completed preview. No transfer, replay, alias
//! inference or path enumeration. IDs are local to this unit and function.
use super::*;
use crate::{
    AbstractAllocationId, AbstractBool, AbstractValue, ConditionalResourceState, LivenessState,
    LoanActivity, OwnershipState, PermissionAuthority, PermissionAvailability, ResourceState,
    U64Interval, VerifierDiagnostic, VerifierFinding, VirBlockId, VirFunctionId, VirLoanId,
    VirLocation, VirOriginId, VirSourceSpan, VirValueId,
};
mod resource;
pub use resource::{ResourceContext, ResourceRelation, ResourceSite};
mod sources;
#[cfg(test)]
mod tests;
mod trace;
pub use sources::{ClauseSource, FactDeclaration, FactSourceGroup, FactSourceScope};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FactKey {
    Value(VirValueId),
    Loan(VirLoanId),
    Allocation(AbstractAllocationId),
    Guard(crate::PathFact),
}

/// A projection of one component, not a whole abstract state. Pointer bits
/// and provenance never serve as loan or permission identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactState {
    Unobserved,
    Divergent,
    Integer(U64Interval),
    Boolean(AbstractBool),
    PointerPresent,
    GuardPresent,
    Permission(PermissionAvailability, PermissionAuthority),
    Loan(LoanActivity),
    Allocation(LivenessState, OwnershipState),
}
impl FactKey {
    fn read(self, case: &ResourceState) -> FactState {
        use FactState as S;
        match self {
            Self::Guard(fact) => {
                if case
                    .path_condition()
                    .facts()
                    .is_some_and(|facts| facts.contains(&fact))
                {
                    S::GuardPresent
                } else {
                    S::Unobserved
                }
            }
            Self::Value(id) => match case.value(id) {
                Some(AbstractValue::Permission(p)) => {
                    S::Permission(p.availability(), p.authority())
                }
                Some(AbstractValue::Pointer(_)) => S::PointerPresent,
                Some(AbstractValue::U64(v)) => S::Integer(*v),
                Some(AbstractValue::EnumDiscriminant(d)) => S::Integer(d.interval()),
                Some(AbstractValue::Bool(b)) => S::Boolean(*b),
                None => S::Unobserved,
            },
            Self::Loan(id) => case
                .loan(id)
                .map_or(S::Unobserved, |loan| S::Loan(loan.activity())),
            Self::Allocation(id) => case.allocation(id).map_or(S::Unobserved, |a| {
                S::Allocation(a.liveness(), a.ownership())
            }),
        }
    }
    fn snapshot(self, state: &ConditionalResourceState) -> FactState {
        let mut cases = state.cases().iter().map(|c| self.read(c));
        let Some(first) = cases.next() else {
            return FactState::Unobserved;
        };
        if cases.all(|v| v == first) {
            first
        } else {
            FactState::Divergent
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactChange {
    /// An entry snapshot is not attributed to any particular predecessor.
    Entry,
    Established,
    Used,
    Changed,
    Suspended,
    Restored,
    Consumed,
    LoanEnded,
    Released,
    /// Lost from the observation; not evidence of consumption or release.
    Lost,
    Uncertain,
    /// Operand of the instruction defining this value, not proof that the
    /// result depends on it (especially for calls with multiple results).
    InputCandidate(VirValueId),
    /// Index into this function's original summary.call_uses. Retain whether
    /// a result used a summary or fell back; never upgrade a failed mapping.
    CallResult {
        observation: usize,
        case: usize,
        outcome: crate::verifier::summary::CallSummaryOutcome,
        mapping_loss: Option<crate::verifier::summary::audit::MappingLoss>,
    },
    /// Static SSA mapping. Both branch edges can be present, even at a join.
    ForwardCandidate {
        edge: u8,
        condition: Option<(VirValueId, bool)>,
        target: VirBlockId,
        argument: VirValueId,
        parameter: VirValueId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactEvent {
    pub location: VirLocation,
    pub origin: Option<VirOriginId>,
    pub position: Option<VirSourceSpan>,
    pub change: FactChange,
    pub before: FactState,
    pub after: FactState,
    pub loop_block: bool,
    pub operand: bool,
    /// Last structural operand in this block only, never dynamic lifetime end.
    pub last_operand_in_block: bool,
}

/// Ordered by VIR block and instruction, NOT an execution trace. Each block
/// starts from its own recorded entry. Never line up case ordinals across sites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactTrace {
    pub function: VirFunctionId,
    pub key: FactKey,
    pub events: Vec<FactEvent>,
    pub truncated: bool,
}

impl VerifierDiagnostic {
    /// Select the directly named subject only. No attempt to infer which other
    /// loan conflicts with an owner or to recover authority from a pointer.
    pub fn fact_key(&self) -> Option<FactKey> {
        use crate::ResourceObligationKind as K;
        let DiagnosticCheck::Resource(o) = self.check() else {
            return None;
        };
        Some(match o.kind() {
            K::PermissionAvailable { permission }
            | K::PermissionWritable { permission }
            | K::PermissionCanFree { permission }
            | K::PermissionCoversAccess { permission, .. }
            | K::PermissionCoversAllocation { permission, .. }
            | K::PermissionMatchesAllocation { permission, .. }
            | K::PredicateCarrierMovable { permission }
            | K::LoanCompatible {
                loan: None,
                permission,
                ..
            } => FactKey::Value(permission),
            K::LoanCompatible {
                loan: Some(loan), ..
            }
            | K::LoanEndedExactlyOnce { loan }
            | K::LoanRangeContained { loan, .. }
            | K::LoanParentActive { parent: loan, .. } => FactKey::Loan(loan),
            K::AllocationLive { allocation }
            | K::AllocationOwned { allocation }
            | K::OwnershipConserved { allocation } => FactKey::Allocation(allocation),
            K::IndexWithinBounds { index, .. }
            | K::SliceIndexWithinBounds { index, .. }
            | K::CheckTrue { condition: index } => FactKey::Value(index),
            _ => return None,
        })
    }
}

use super::*;
use crate::{
    ResourceFailure, ResourceObligation, ResourceObligationKind as K, SpecFailure,
    verifier::{PredicateError, PredicateFailureClass},
};

/// What failed, not a replacement for the canonical status. For example,
/// `Precondition` may be either refuted or not established on every path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticReason {
    InvalidInput,
    ContractInstantiation,
    SummaryValidation,
    UnsupportedCapability,
    UnsupportedTheory,
    BudgetExhausted,
    Precondition,
    EntryRequirement,
    Postcondition,
    Frame,
    SummaryUnavailable,
    Invariant,
    Predicate,
    ResourceConsumed,
    ResourceAuthority,
    Borrow,
    Cleanup,
    Bounds,
    Initialization,
    InvalidWitness,
    PrecisionLoss,
    MissingFact,
    RefutedCondition,
    Unknown,
}
use DiagnosticReason as R;

impl FrontendIssue {
    pub fn reason(&self) -> R {
        if self.capability_failure_kind().is_some() {
            R::UnsupportedCapability
        } else {
            R::InvalidInput
        }
    }
}

impl PreviewFailure {
    pub fn reason(&self) -> R {
        use crate::{CfgAnalysisError as C, VerificationError as V};
        match self {
            Self::Verification(V::ContractInstantiation) => R::ContractInstantiation,
            Self::Verification(V::Summary { .. }) => R::SummaryValidation,
            Self::Verification(V::Cfg { error, .. }) => match error {
                C::ContractInstantiation => R::ContractInstantiation,
                C::ClosureAuditBudgetExceeded { .. } | C::LoopInvariantBudgetExceeded(_) => {
                    R::BudgetExhausted
                }
                C::LoopInvariantResourceStateUnsupported => R::UnsupportedCapability,
                C::PredicateEntry { error, .. } => predicate(*error),
                _ => pipeline_reason(failure_outcome(self)),
            },
            _ => pipeline_reason(failure_outcome(self)),
        }
    }
}
fn pipeline_reason(outcome: PreviewOutcome) -> R {
    match outcome {
        PreviewOutcome::BudgetAborted => R::BudgetExhausted,
        PreviewOutcome::Unsupported { .. } => R::UnsupportedCapability,
        PreviewOutcome::Rejected(_) => R::InvalidInput,
        _ => R::Unknown,
    }
}

impl VerifierDiagnostic {
    pub fn reason(&self) -> R {
        match self.check() {
            DiagnosticCheck::Resource(obligation) => resource(obligation),
            DiagnosticCheck::Frame { .. } => R::Frame,
            DiagnosticCheck::EntryRequirement(_) => R::EntryRequirement,
            DiagnosticCheck::Postcondition(_) => R::Postcondition,
            DiagnosticCheck::Proof { failure, .. } => match failure {
                Some(SpecFailure::InsufficientFacts) => R::MissingFact,
                Some(SpecFailure::FalsePredicate) => R::RefutedCondition,
                Some(SpecFailure::ResourceConflict) => R::ResourceAuthority,
                Some(SpecFailure::InvalidWitness) => R::InvalidWitness,
                Some(SpecFailure::UnsupportedTheory) => R::UnsupportedTheory,
                Some(SpecFailure::BudgetExceeded) => R::BudgetExhausted,
                None => R::Unknown,
            },
        }
    }
}

fn predicate(error: PredicateError) -> R {
    use PredicateFailureClass as P;
    match error {
        PredicateError::Borrowed => R::Borrow,
        PredicateError::PreconditionsNotEstablished => R::Precondition,
        PredicateError::CallNotClosed => R::SummaryUnavailable,
        _ => match error.class() {
            P::Budget => R::BudgetExhausted,
            P::Unsupported => R::UnsupportedCapability,
            P::Authority => R::ResourceAuthority,
            P::Cleanup => R::Cleanup,
            P::InsufficientFacts => R::MissingFact,
            _ => R::Predicate,
        },
    }
}

pub(super) fn specific(failure: ResourceFailure) -> Option<R> {
    use ResourceFailure as F;
    Some(match failure {
        F::Predicate(error) => predicate(error),
        F::PayloadMoved => R::ResourceConsumed,
        F::PayloadUnknown => R::MissingFact,
        F::PayloadInitialization => R::Initialization,
        F::PayloadOwnership | F::PayloadAccess => R::ResourceAuthority,
        _ => return None,
    })
}

fn resource(o: &ResourceObligation) -> R {
    // The concrete failure is more specific than the check family. A missing
    // permission alone does not establish a prior move or a conflicting loan.
    if let Some(reason) = o.failure().and_then(specific) {
        return reason;
    }
    match o.kind() {
        K::CallContractPrecondition { .. } => R::Precondition,
        K::CallContractAvailable { .. } => R::SummaryUnavailable,
        K::LoanPairQueriesWithinBudget { .. }
        | K::LoanWithinBudget { .. }
        | K::LoanAliasWithinBudget { .. }
        | K::LoanReborrowDepthWithinBudget { .. }
        | K::ObjectStateWithinBudget { .. }
        | K::AllocationInstanceFresh { allocation: None } => R::BudgetExhausted,
        K::LoopInvariantEstablished { .. }
        | K::LoopResourcesPreserved { .. }
        | K::PredicateInvariantPreserved { .. } => R::Invariant,
        K::LoanCompatible { .. }
        | K::LoanParentActive { .. }
        | K::LoanRangeContained { .. }
        | K::LoanRegionIncluded { .. }
        | K::LoanEndedExactlyOnce { .. }
        | K::BorrowProjectionRangeOrdered { .. }
        | K::BorrowProjectionRangeWithinSource { .. } => R::Borrow,
        K::PermissionAvailable { .. }
        | K::PermissionWritable { .. }
        | K::PermissionCanFree { .. }
        | K::PermissionMatchesAllocation { .. }
        | K::PermissionCoversAllocation { .. }
        | K::PermissionCoversAccess { .. }
        | K::AllocationOwned { .. }
        | K::PredicateCarrierMovable { .. } => R::ResourceAuthority,
        K::PredicateActionValid { .. }
        | K::PredicateInterfaceValid { .. }
        | K::PredicateBoundaryRestored { .. } => R::Predicate,
        K::PredicateCleanupPreserved { .. } | K::OwnershipConserved { .. } => R::Cleanup,
        K::MemoryInitialized { .. }
        | K::MemoryUninitialized { .. }
        | K::ObjectValueBytesInitialized { .. }
        | K::ObjectValueBytesUninitialized { .. } => R::Initialization,
        K::IndexWithinBounds { .. }
        | K::SliceIndexWithinBounds { .. }
        | K::SliceRangeOrdered { .. }
        | K::SliceRangeWithinBounds { .. }
        | K::AccessWithinBounds { .. }
        | K::ObjectWithinBounds { .. }
        | K::PointerOffsetWithinBounds { .. }
        | K::AddressObjectWithinBounds { .. } => R::Bounds,
        _ => match o.status() {
            ObligationStatus::Unknown => R::MissingFact,
            ObligationStatus::Refuted => R::RefutedCondition,
            ObligationStatus::Proven => R::Unknown,
        },
    }
}

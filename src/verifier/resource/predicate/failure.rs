//! Diagnostic categories are not authorization. Keep the concrete error on
//! the obligation; consumers must not infer a refutation from a category.
use super::PredicateError;
use crate::predicate_logic::{
    LogicError,
    inductive::{DefinitionError, evaluation::BranchError},
};
use crate::verifier::resource::inductive::InductiveCheckError;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PredicateFailureClass {
    Budget,
    InsufficientFacts,
    Unsupported,
    Authority,
    Binding,
    Cleanup,
    InvalidEvidence,
    Dependency,
    Contradiction,
}

impl From<InductiveCheckError> for PredicateError {
    fn from(error: InductiveCheckError) -> Self {
        match error {
            InductiveCheckError::Resource(e) => e,
            InductiveCheckError::Definition(DefinitionError::Budget)
            | InductiveCheckError::Branch(
                BranchError::Definition(DefinitionError::Budget)
                | BranchError::Logic(LogicError::Budget),
            ) => Self::Budget,
            InductiveCheckError::Definition(e) => Self::InductiveDefinition(e),
            InductiveCheckError::Branch(e) => Self::InductiveBranch(e),
            InductiveCheckError::Arguments => Self::InductiveArguments,
        }
    }
}

impl PredicateError {
    pub const fn class(self) -> PredicateFailureClass {
        use PredicateFailureClass as C;
        match self {
            Self::Budget
            | Self::InductiveDefinition(DefinitionError::Budget)
            | Self::InductiveBranch(
                BranchError::Definition(DefinitionError::Budget)
                | BranchError::Logic(LogicError::Budget),
            ) => C::Budget,
            Self::InductiveDefinition(_)
            | Self::InvalidDefinition
            | Self::InvalidEvidence
            | Self::InductiveBranch(BranchError::Definition(_)) => C::InvalidEvidence,
            Self::UnsupportedStorage => C::Unsupported,
            Self::MissingAuthority
            | Self::AliasedAuthority
            | Self::Borrowed
            | Self::PrivateRepresentation => C::Authority,
            Self::OpenBoundary | Self::OutstandingCleanup => C::Cleanup,
            Self::InductiveArguments
            | Self::InductiveBranch(BranchError::Arguments)
            | Self::InvalidBinding
            | Self::AlreadyFolded
            | Self::AlreadyUnfolded
            | Self::HolderOccupied
            | Self::MissingHolder
            | Self::WrongDeclaration => C::Binding,
            Self::InductiveBranch(_) | Self::UnprovedRepresentation => C::InsufficientFacts,
            Self::CallNotClosed | Self::PreconditionsNotEstablished => C::Dependency,
            Self::NoMatchingCarrier | Self::UnequalAddresses => C::Contradiction,
        }
    }
}

impl PredicateFailureClass {
    pub const fn description(self) -> &'static str {
        match self {
            Self::Budget => "predicate resource budget exhausted",
            Self::InsufficientFacts => "insufficient representation facts",
            Self::Unsupported => "unsupported predicate operation",
            Self::Authority => "predicate authority check failed",
            Self::Binding => "predicate binding mismatch",
            Self::Cleanup => "outstanding predicate responsibility",
            Self::InvalidEvidence => "invalid predicate definition or evidence",
            Self::Dependency => "predicate call dependency not established",
            Self::Contradiction => "predicate requirement contradicted by current facts",
        }
    }
}

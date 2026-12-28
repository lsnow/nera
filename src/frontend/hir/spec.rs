//! Typed, runtime-independent specification HIR arenas.

use super::HirSpecAssertionId;
use super::{
    HirContractId, HirFunctionId, HirLocalId, HirLoopId, HirPredicateId, HirSpecBinderId,
    HirSpecClauseId, HirSpecLoopInvariantId, HirSpecProveId, HirSpecTermId, HirTrustEntryId,
    HirTypeId,
};
use crate::ByteSpan;

pub type HirSpecAssertionKind = crate::SpecAssertionKind<
    HirSpecTermId,
    HirSpecAssertionId,
    HirSpecBinderId,
    HirSpecSnapshot,
    HirTypeId,
>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecAssertion {
    pub id: HirSpecAssertionId,
    pub clause: HirSpecClauseId,
    pub kind: HirSpecAssertionKind,
    pub span: ByteSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HirSpecRoot {
    Pure(HirSpecTermId),
    Assertion(HirSpecAssertionId),
}

impl From<HirSpecTermId> for HirSpecRoot {
    fn from(id: HirSpecTermId) -> Self {
        Self::Pure(id)
    }
}

/// Entry/exit side of one function contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirSpecContractPosition {
    Requires,
    Ensures,
}

/// Stable logical program point. Stage 6.4.5 lowers function entry/result;
/// loop heads are named now but non-trivial invariants remain gated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirSpecLocation {
    /// Identity of one lexical Prove statement, resolved after CFG planning.
    Statement {
        function: HirFunctionId,
        prove: HirSpecProveId,
    },
    FunctionEntry {
        function: HirFunctionId,
    },
    FunctionResult {
        function: HirFunctionId,
    },
    LoopHead {
        function: HirFunctionId,
        loop_id: HirLoopId,
    },
}

impl HirSpecLocation {
    #[must_use]
    pub const fn function(self) -> HirFunctionId {
        match self {
            Self::FunctionEntry { function }
            | Self::Statement { function, .. }
            | Self::FunctionResult { function }
            | Self::LoopHead { function, .. } => function,
        }
    }
}

/// Owner controlling visibility of a ghost binder.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirSpecBinderOwner {
    Clause(HirSpecClauseId),
    Predicate(HirPredicateId),
}

/// One typed ghost name. It is never a runtime local or ABI component.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecBinder {
    pub id: HirSpecBinderId,
    pub owner: HirSpecBinderOwner,
    pub name: String,
    pub ty: HirTypeId,
    pub span: ByteSpan,
}

/// One-way read from runtime HIR into pure Spec HIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HirSpecSnapshot {
    /// Immutable existential selected by a particular live opening. No runtime
    /// slot or memory authority is created by this observation.
    Opened {
        function: HirFunctionId,
        action: u32,
        holder: u32,
        binder: u32,
    },
    /// Immutable length component of a slice input, not a pointee read.
    Length {
        function: HirFunctionId,
        parameter: Option<u32>,
        entry: bool,
    },
    /// Scalar cell observation, not a runtime load or a source of authority.
    Memory {
        function: HirFunctionId,
        parameter: Option<u32>,
        old: bool,
        projection: crate::SpecMemoryProjection<super::HirFieldId>,
    },
    /// Immutable logical input value in ensures; never memory or permission state.
    EntryParameter {
        function: HirFunctionId,
        parameter: u32,
    },
    /// Scalar value at activation of this lexical loop, not its next iteration.
    LoopEntry {
        function: HirFunctionId,
        loop_id: HirLoopId,
        local: HirLocalId,
    },
    Local {
        function: HirFunctionId,
        local: HirLocalId,
    },
    Result {
        function: HirFunctionId,
    },
}

/// Flat pure-term node. Child IDs must name earlier terms owned by the same
/// clause, making cycles impossible and validation bounded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecTerm {
    pub id: HirSpecTermId,
    pub clause: HirSpecClauseId,
    pub ty: HirTypeId,
    pub kind: HirSpecTermKind,
    pub span: ByteSpan,
}

/// Bounded Bool/U64 logic with checked arithmetic. Memory assertions remain in
/// their separate arena. EntryParameter and Memory model bounded scalar
/// observations; general logical heaps, calls and arbitrary arithmetic remain absent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HirSpecTermKind {
    CheckedAdd {
        left: HirSpecTermId,
        right: HirSpecTermId,
    },
    CheckedSub {
        left: HirSpecTermId,
        right: HirSpecTermId,
    },
    CheckedScale {
        operand: HirSpecTermId,
        stride: u64,
    },
    /// Half-open byte endpoints in one caller-selected coordinate system.
    RangeContains {
        outer_start: HirSpecTermId,
        outer_end: HirSpecTermId,
        inner_start: HirSpecTermId,
        inner_end: HirSpecTermId,
    },
    RangeDisjoint {
        left_start: HirSpecTermId,
        left_end: HirSpecTermId,
        right_start: HirSpecTermId,
        right_end: HirSpecTermId,
    },
    Bool(bool),
    U64(u64),
    Binder(HirSpecBinderId),
    Snapshot(HirSpecSnapshot),
    Equal {
        left: HirSpecTermId,
        right: HirSpecTermId,
    },
    LessThan {
        left: HirSpecTermId,
        right: HirSpecTermId,
    },
    LessOrEqual {
        left: HirSpecTermId,
        right: HirSpecTermId,
    },
    Not(HirSpecTermId),
    And(Vec<HirSpecTermId>),
    Or(Vec<HirSpecTermId>),
}

impl HirSpecTermKind {
    pub(crate) fn is_checked_numeric(&self) -> bool {
        matches!(
            self,
            Self::CheckedAdd { .. }
                | Self::CheckedSub { .. }
                | Self::CheckedScale { .. }
                | Self::RangeContains { .. }
                | Self::RangeDisjoint { .. }
        )
    }
}

/// Entity that owns one clause in the shared clause arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirSpecClauseOwner {
    Contract {
        contract: HirContractId,
        position: HirSpecContractPosition,
    },
    Prove(HirSpecProveId),
    TrustEntry(HirTrustEntryId),
    LoopInvariant(HirSpecLoopInvariantId),
}

/// Typed clause root. Resource assertions are admitted in Prove and contracts;
/// trust entries and invariants retain their pure-boolean boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecClause {
    pub id: HirSpecClauseId,
    pub owner: HirSpecClauseOwner,
    pub location: HirSpecLocation,
    pub root: HirSpecRoot,
    pub span: ByteSpan,
}

/// A typed, runtime-independent `Prove` obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecProve {
    pub id: HirSpecProveId,
    pub function: HirFunctionId,
    pub location: HirSpecLocation,
    pub clause: HirSpecClauseId,
    pub span: ByteSpan,
}

/// Scope at which an explicitly trusted fact may enter verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirTrustScope {
    FunctionEntry { function: HirFunctionId },
    FunctionResult { function: HirFunctionId },
}

impl HirTrustScope {
    #[must_use]
    pub const fn function(self) -> HirFunctionId {
        match self {
            Self::FunctionEntry { function } | Self::FunctionResult { function } => function,
        }
    }

    #[must_use]
    pub const fn location(self) -> HirSpecLocation {
        match self {
            Self::FunctionEntry { function } => HirSpecLocation::FunctionEntry { function },
            Self::FunctionResult { function } => HirSpecLocation::FunctionResult { function },
        }
    }
}

/// Closed policy classification. Stage 6.4.6 admits only an explicit entry
/// point assumption; reserved variants fail closed until their boundary exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HirTrustPolicyKind {
    EntryPointAssumption,
    ForeignContract,
    ExternallyVerified,
}

/// One auditable assumption. There is deliberately no runtime/HIR `Assume`
/// statement: a trusted fact must own a typed clause in this table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirTrustEntry {
    pub id: HirTrustEntryId,
    pub scope: HirTrustScope,
    pub policy: HirTrustPolicyKind,
    pub clause: HirSpecClauseId,
    pub span: ByteSpan,
}

/// Typed loop-invariant identity. Scalar scopes are validated; induction is gated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HirSpecLoopInvariant {
    pub id: HirSpecLoopInvariantId,
    pub function: HirFunctionId,
    pub loop_id: HirLoopId,
    pub location: HirSpecLocation,
    pub clause: HirSpecClauseId,
    pub span: ByteSpan,
}

/// Separate pure-term and assertion arenas owned by one HIR program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HirSpecEnvironment {
    /// Private issuance obligations, never assumptions for a function body.
    pub deliveries:
        std::collections::BTreeMap<HirFunctionId, crate::predicate_logic::delivery::Equation>,
    pub protocol: Option<
        crate::predicate_logic::protocol::Protocol<
            super::HirTypeId,
            super::HirFieldId,
            super::HirFunctionId,
            crate::ByteSpan,
        >,
    >,
    pub helpers: Vec<crate::predicate_logic::auxiliary::CheckedDeclaration<super::HirTypeId>>,
    pub helper_applications: Vec<crate::predicate_logic::auxiliary::Application>,
    pub predicate_interfaces: Vec<super::HirPredicateInterface>,
    pub predicate_actions: Vec<super::HirPredicateAction>,
    pub assertions: Vec<HirSpecAssertion>,
    pub binders: Vec<HirSpecBinder>,
    pub terms: Vec<HirSpecTerm>,
    pub clauses: Vec<HirSpecClause>,
    pub proves: Vec<HirSpecProve>,
    pub trust_entries: Vec<HirTrustEntry>,
    pub loop_invariants: Vec<HirSpecLoopInvariant>,
}

impl HirSpecEnvironment {
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            deliveries: std::collections::BTreeMap::new(),
            protocol: None,
            helpers: Vec::new(),
            helper_applications: Vec::new(),
            predicate_actions: Vec::new(),
            predicate_interfaces: Vec::new(),
            assertions: Vec::new(),
            binders: Vec::new(),
            terms: Vec::new(),
            clauses: Vec::new(),
            proves: Vec::new(),
            trust_entries: Vec::new(),
            loop_invariants: Vec::new(),
        }
    }
}

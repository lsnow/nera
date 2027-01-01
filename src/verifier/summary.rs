//! Signature-relative observations of the canonical CFG. Only the private
//! closure registry authorizes transfer; a mutable diagnostic DTO never does.
//!
//! ```compile_fail
//! fn import(dto: nera::verifier::summary::FunctionSummary) {
//!     let registry = nera::verifier::summary::SummaryRegistry::new(dto.binding.clone());
//! }
//! ```
pub mod audit;
mod borrow;
pub(super) mod drain;
pub use drain::DrainSummary;
mod effects;
pub(super) mod extraction;
mod guards;
pub use extraction::ExtractionSummary;
pub(crate) use extraction::authorized as authorized_extraction;
pub(super) mod inductive;
mod instantiate;
pub(in crate::verifier) use instantiate::fresh_id;
pub(super) mod links;
pub use inductive::{InductiveInput, InductiveReturn, InductiveSummary};
pub(crate) use inductive::{SegmentExit, TreeExit};
pub use links::{LinkTarget, RawLink};
mod pool;
mod projection;
pub(crate) use projection::aliases as scalar_aliases;
pub(crate) mod recursive;
mod registry;
pub(super) mod structural;
pub mod transition;
mod validate;
pub use effects::{CallSummaryOutcome, CallSummaryUse};
pub(crate) use effects::{EffectEvent, EffectKind};
pub(crate) use effects::{EffectJournal, SummaryTransferContext};
pub(crate) use instantiate::{CallInstantiation, Instantiation, instantiate};
pub use recursive::{SccAnalysis, SccCandidate, SccLimits, SccOutcome};
pub(crate) use registry::{SummaryRegistry, components};

use super::{
    AbstractBool, AccessPermission, ByteRange, ByteSet, CfgAnalysisConfig, FreeCapability,
    InitializationState, LivenessState, LoanActivity, ObligationStatus, OwnershipState,
    PermissionAvailability, U64Interval,
};
use crate::{
    ResolvedVirUnit, VirFunctionId, VirIntegerPredicate, VirMemoryAccess, VirObjectPathSegment,
    VirType, VirVariantId,
};
use std::{fmt, sync::Arc};

pub(crate) use projection::{project, retirement_returns};
pub use validate::SummaryValidationError;

pub const SUMMARY_SCHEMA_VERSION: u32 = 264;
pub const SUMMARY_VERIFIER_PROFILE: &str = "nera-resource-summary-v264";

/// Private only. Four probes cover all occupancies of the two observed
/// positions. Untouched subpackages never enter the physical result ABI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct GraftSummary {
    pub body: std::sync::Arc<crate::VirFunction>,
    pub predicate: crate::VirPredicateId,
    pub positions: [u32; 2],
    pub branch: crate::predicate_logic::delivery::slots::Branch<VirMemoryAccess>,
    pub cells: [(ByteRange, VirMemoryAccess); 3],
    pub keys: [super::ResourcePayloadKey; 2],
    pub exits: Vec<([bool; 2], crate::VirBlockId)>,
    pub frontiers: Vec<super::inductive::composition::graft::Frontier>,
}

impl GraftSummary {
    pub(super) fn observed(&self, traces: &[super::inductive::composition::graft::Trace]) -> bool {
        let mut visits = std::collections::BTreeMap::new();
        traces.len() == self.frontiers.len()
            && self
                .frontiers
                .iter()
                .zip(traces)
                .all(|(frontier, trace)| trace.matches(self, frontier, &mut visits))
    }

    pub(super) fn covers_positions(&self) -> bool {
        let coordinates = std::array::from_fn(|i| (i, self.positions[i]));
        // Private branches may choose different sources. Each move must
        // separately admit its own separating substitution and write trace.
        self.frontiers.iter().any(|f| f.relocation().is_some())
            && self.frontiers.len() == self.exits.len()
            && self
                .frontiers
                .iter()
                .zip(&self.exits)
                .enumerate()
                .all(|(i, (f, e))| f.matches(self, i, e.0))
            && crate::predicate_logic::delivery::cover::product(
                coordinates,
                self.exits.iter().map(|e| e.0),
            )
    }
}

/// One typed implementation snapshot per report. Formatting is lazy and
/// diagnostic only: neither a Debug string nor its checksum defines identity.
pub(crate) struct BoundUnit {
    application_entry: Option<VirFunctionId>,
    implementation: crate::ValidatedVirUnit,
    structural: std::collections::BTreeMap<VirFunctionId, structural::Goal>,
    checksum: std::sync::OnceLock<u64>,
}
impl PartialEq for BoundUnit {
    fn eq(&self, other: &Self) -> bool {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::compare();
        self.application_entry == other.application_entry
            && self.structural == other.structural
            && self.implementation == other.implementation
    }
}
impl Eq for BoundUnit {}

/// Closed-unit binding, not a public interface or independent proof.
#[derive(Clone, PartialEq, Eq)]
pub struct SummaryBinding {
    unit: Arc<BoundUnit>,
    function: VirFunctionId,
    config: CfgAnalysisConfig,
}
impl SummaryBinding {
    pub(crate) fn unit(program: &ResolvedVirUnit<'_>) -> Arc<BoundUnit> {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::snapshot();
        Arc::new(BoundUnit {
            application_entry: program.application_entry(),
            implementation: program.validated().clone(),
            structural: structural::Goal::index(program.as_unit()),
            checksum: std::sync::OnceLock::new(),
        })
    }
    pub(crate) fn new(
        unit: Arc<BoundUnit>,
        function: VirFunctionId,
        config: CfgAnalysisConfig,
    ) -> Self {
        Self {
            unit,
            function,
            config,
        }
    }
}
impl fmt::Debug for SummaryBinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let checksum = self.unit.checksum.get_or_init(|| {
            format!("{:?}", self.unit.implementation)
                .bytes()
                .fold(0xcbf29ce484222325_u64, |hash, byte| {
                    (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3)
                })
        });
        f.debug_struct("SummaryBinding")
            .field("diagnostic_checksum", &checksum)
            .field("function", &self.function)
            .field("config", &self.config)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryState {
    Uncomputed,
    /// Private SCC trial only; not a well-formed exported diagnostic summary.
    Hypothesis,
    Candidate,
    /// Issued only by the private closure registry after canonical body checks.
    Closed,
    Unknown(Vec<SummaryLoss>),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SummaryLoss {
    SafetyObligation,
    GuardProjection,
    ResourceProjection,
    AnalysisPrecision,
}

/// Parameter is a VIR signature slot (including ghost permission slots), not a
/// source spelling or SSA ID. Payload paths name entry-owned nested resources.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResourceName {
    /// Read/write footprint of nodes reached through authenticated child
    /// reservations of this predicate input. Ranges are per node, not offsets
    /// into the owner. On an extraction hit the result names the selected
    /// member of this footprint, never a fresh allocation. Outside this
    /// disposition this is not an ordinary allocation/owner mapping;
    /// only the checked whole-segment disposition may release descendants.
    InductiveChild { parameter: usize },
    Input {
        parameter: usize,
        payload_offsets: Vec<u64>,
    },
    /// Existential binder, scoped to one complete return world. Never reusable
    /// as a concrete allocation identity at two caller instantiations.
    Fresh(usize),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Knowledge<T> {
    Known(T),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueEpoch {
    Pre,
    Post,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueCoordinate {
    Parameter(usize),
    Result(usize),
    Pointee {
        resource: ResourceName,
        offset: u64,
        access: VirMemoryAccess,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueReference {
    pub epoch: ValueEpoch,
    pub coordinate: ValueCoordinate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScalarTerm {
    Constant(u64),
    Input(usize),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryBound {
    pub terms: Vec<(usize, u64)>,
    /// Physical U64 result slots, scoped to one checked return world. Currently
    /// populated only for a checked array slice's actual returned length.
    pub result_terms: Vec<(usize, u64)>,
    /// Byte offsets of actual pointer result slots relative to the input
    /// resource. Fresh per call; never interchangeable with U64 word results.
    pub result_offset_terms: Vec<(usize, u64)>,
    pub addend: u64,
    pub interval: U64Interval,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryRange {
    Exact(ByteRange),
    Symbolic {
        start: SummaryBound,
        end: SummaryBound,
    },
    Unknown,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryDomain {
    Allocation,
    Restricted(SummaryRange),
    Unknown,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryPath {
    pub access: VirMemoryAccess,
    /// (signature pointer slot, role: object=0, incoming=1, selected=2)
    pub parameter: Option<(usize, u8)>,
    pub steps: Vec<VirObjectPathSegment>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryPointer {
    pub resource: Knowledge<ResourceName>,
    pub access: Option<VirMemoryAccess>,
    pub offset: U64Interval,
    pub offset_expression: Option<SummaryBound>,
    pub alignment: u64,
    pub domain: SummaryDomain,
    pub object_path: Option<SummaryPath>,
    pub domain_path: Option<SummaryPath>,
    pub slice_range: Option<SummaryRange>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryAuthority {
    Owner,
    InputLoan(usize),
    /// A real loan stored in an entry aggregate payload. The path names the
    /// payload, not a fresh allocation or a permission reconstructed from bits.
    InputPayloadLoan(ResourceName),
    Unknown,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryPermission {
    pub resource: Knowledge<ResourceName>,
    pub range: SummaryRange,
    pub access: AccessPermission,
    pub free: FreeCapability,
    pub availability: PermissionAvailability,
    pub authority: SummaryAuthority,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryValue {
    Word {
        interval: U64Interval,
        expression: Option<SummaryBound>,
    },
    Bool(AbstractBool),
    /// Exact null output of a checked empty constructor. No resource name,
    /// allocation, pointer domain or permission accompanies this address.
    Null,
    Pointer(Box<SummaryPointer>),
    Permission(Box<SummaryPermission>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueMapping {
    pub coordinate: ValueReference,
    pub value: SummaryValue,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryGuard {
    Boolean {
        parameter: usize,
        expected: bool,
    },
    Compare {
        predicate: VirIntegerPredicate,
        left: ScalarTerm,
        right: ScalarTerm,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryMovePath {
    Available {
        pointer: Box<SummaryPointer>,
        permission: Box<SummaryPermission>,
    },
    Moved,
    Unknown,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadState {
    pub offset: u64,
    pub access: VirMemoryAccess,
    pub state: SummaryMovePath,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantState {
    pub offset: u64,
    pub access: VirMemoryAccess,
    pub alternatives: Knowledge<Vec<VirVariantId>>,
}
/// A typed historical input, scoped to the callee's entry signature.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SummaryScalarRoot {
    Cell {
        resource: ResourceName,
        bytes: ByteRange,
        access: VirMemoryAccess,
    },
    Parameter(usize),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryScalarSource {
    pub root: SummaryScalarRoot,
    pub scale: u64,
}
/// Weighted sum of at most two distinct historical inputs and a constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryScalarOrigin {
    pub root: SummaryScalarRoot,
    pub addend: u64,
    pub second: Option<SummaryScalarSource>,
    pub scale: u64,
}
impl SummaryScalarOrigin {
    fn sources(&self) -> impl Iterator<Item = SummaryScalarSource> {
        std::iter::once(SummaryScalarSource {
            root: self.root.clone(),
            scale: self.scale,
        })
        .chain(self.second.clone())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourcePostState {
    pub name: ResourceName,
    pub storage: ResourceStorage,
    pub region: Option<crate::VirRegionId>,
    pub size: u64,
    pub alignment: u64,
    pub liveness: LivenessState,
    pub ownership: OwnershipState,
    pub initialization: InitializationState,
    pub validity: ByteSet,
    /// Actual initialized scalar contents, bounded per allocation and free of SSA identities.
    pub scalar_contents: Vec<(ByteRange, VirMemoryAccess, super::AbstractValue)>,
    pub scalar_origins: Vec<(ByteRange, VirMemoryAccess, SummaryScalarOrigin)>,
    pub bool_origins: Vec<(ByteRange, VirMemoryAccess, SummaryScalarRoot)>,
    pub variants: Vec<VariantState>,
    pub payloads: Vec<PayloadState>,
    pub object_precise: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceStorage {
    Input,
    Heap,
    ReturnedStorage,
    Unknown,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowRestoration {
    pub input_permission: usize,
    pub activity: LoanActivity,
    /// Actual exported endpoint, not the possibly dead entry SSA operand.
    pub permission: SummaryPermission,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredBorrowRestoration {
    pub input: ResourceName,
    /// Explicit exit in this return world's namespace, not inferred by callers.
    pub exit: crate::BoundaryExit<StoredBorrowLocation, usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct StoredBorrowLocation {
    pub resource: ResourceName,
    pub offset: u64,
    pub access: crate::VirMemoryAccess,
}

/// Every member is a complete possible state. A consumer must establish a
/// guarantee in ALL worlds. This disjunction is the conservative merge when
/// local guards are existentially hidden, NOT independently joined fact axes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnAlternative {
    pub guard: Vec<SummaryGuard>,
    pub worlds: Vec<ReturnWorld>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnWorld {
    /// May effects in this world's resource namespace. Input effects can be
    /// overapproximated across paths; fresh binders never cross world scopes.
    pub effects: SummaryEffects,
    /// Index into cfg.returns(), which retains the source finding and case ID.
    pub return_evidence: usize,
    pub values: Vec<ValueMapping>,
    /// Historical input-cell relations, aligned with physical return slots.
    pub value_origins: Vec<Option<SummaryScalarOrigin>>,
    pub bool_value_origins: Vec<Option<SummaryScalarRoot>>,
    /// Post-state of physical input slots, distinct from immutable pre snapshots.
    pub post_inputs: Knowledge<Vec<ValueMapping>>,
    pub resources: Vec<ResourcePostState>,
    /// Current address equalities, not additional payloads or capabilities.
    pub links: Vec<RawLink>,
    pub borrow_restoration: Vec<BorrowRestoration>,
    pub stored_borrow_restoration: Vec<StoredBorrowRestoration>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryFootprint {
    pub resource: ResourceName,
    pub range: SummaryRange,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryEffects {
    pub may_read: Knowledge<Vec<SummaryFootprint>>,
    pub may_write: Knowledge<Vec<SummaryFootprint>>,
    pub may_free: Knowledge<Vec<ResourceName>>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvidenceKind {
    Cfg,
    Historical,
    Postcondition,
    Proof,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryFinding {
    pub kind: EvidenceKind,
    pub index: usize,
    pub status: ObligationStatus,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryFaults {
    /// All safety findings remain requirements, including those on paths that
    /// transfer made unreachable. Not a permissive "may fault" escape hatch.
    pub requirements: Vec<SummaryFinding>,
    pub runtime_faults: Knowledge<Vec<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DeliveryShape<P> {
    proof: P,
    calls: Vec<CallSummaryUse>,
    inputs: Vec<ValueMapping>,
    resources: Vec<ResourcePostState>,
    // Frozen instruction observations, not copied from the route plan.
    segment_traces: Vec<super::inductive::extraction::Trace>,
    position_traces: Vec<super::inductive::composition::graft::Trace>,
    // Independent of the constructor proof's proposed list of exits.
    exits: Vec<(crate::VirBlockId, usize)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSummary {
    pool: Option<Box<super::owner_sets::symbolic::PoolProof>>,
    pub(super) factory: Option<super::inductive::boundary::caller::factory::Factory>,
    pub(super) insertion: Option<super::inductive::extraction::Insertion>,
    insertion_shape: Option<Box<DeliveryShape<super::inductive::extraction::Insertion>>>,
    pub drain: Option<DrainSummary>,
    pub(super) graft: Option<GraftSummary>,
    graft_shape: Option<Box<DeliveryShape<GraftSummary>>>,
    drain_shape: Option<Box<drain::Shape>>,
    pub extraction: Option<ExtractionSummary>,
    extraction_shape: Option<Box<DeliveryShape<ExtractionSummary>>>,
    pub inductive: Option<InductiveSummary>,
    inductive_shape: Option<InductiveSummary>,
    pub audit_complete: bool,
    pub recursion: Option<SccAnalysis>,
    recursion_shape: Option<SccAnalysis>,
    pub call_uses: Vec<CallSummaryUse>,
    pub local_effect_events: usize,
    pub version: u32,
    pub verifier_profile: String,
    pub binding: SummaryBinding,
    pub dependencies: Vec<SummaryDependency>,
    pub state: SummaryState,
    pub parameters: Vec<VirType>,
    pub results: Vec<VirType>,
    pub inputs: Vec<ValueMapping>,
    pub input_resources: Vec<ResourcePostState>,
    pub link_requirements: Vec<RawLink>,
    link_shape: Vec<RawLink>,
    pub effects: SummaryEffects,
    pub normal_returns: Knowledge<Vec<ReturnAlternative>>,
    pub faults: SummaryFaults,
    // No deserializer or externally constructible proof/seal. Only the projector
    // records expected evidence shapes for structural mutation checking.
    return_count: usize,
    evidence_shape: Vec<SummaryFinding>,
    input_shape: Vec<ResourceName>,
    projected_state: SummaryState,
    return_guards: Vec<Vec<SummaryGuard>>,
    effects_shape: SummaryEffects,
    closed: bool,
    dependency_states: Vec<SummaryState>,
    world_shapes: Vec<ReturnWorld>,
}

/// Exact dependency identity and publication state. CallSummaryUse separately
/// records whether this caller could instantiate that closed dependency.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryDependency {
    pub binding: SummaryBinding,
    pub state: SummaryState,
}

fn dependencies(
    program: &ResolvedVirUnit<'_>,
    function: &crate::VirFunction,
    binding: &SummaryBinding,
) -> Vec<SummaryDependency> {
    function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| {
            if let crate::VirInstruction::Call { target, .. } = &i.instruction {
                program.runtime().call_target_id(target)
            } else {
                None
            }
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .map(|id| SummaryDependency {
            binding: SummaryBinding::new(binding.unit.clone(), id, binding.config),
            state: SummaryState::Uncomputed,
        })
        .collect()
}
impl FunctionSummary {
    /// Inductive local evidence. Not an exported owner or a call capability.
    pub fn pool_proof(&self) -> Option<&super::owner_sets::symbolic::PoolProof> {
        self.pool.as_deref()
    }
    /// Deterministic diagnostic serialization, intentionally not an importable
    /// proof format. The binding checksum is only a display label; validation
    /// compares the private exact content, never this checksum.
    pub fn stable_dump(&self) -> String {
        let mut text = String::new();
        self.write_dump(&mut text).expect("writing to a String");
        text
    }

    fn write_dump(&self, out: &mut impl fmt::Write) -> fmt::Result {
        #[cfg(test)]
        let _cost = crate::verification::scale_tests::resource::Span::dump();
        write!(out, "nera-summary-v{}\n{self:#?}\n", self.version)
    }

    /// Same UTF-8 bytes as stable_dump, without retaining the diagnostic text.
    fn diagnostic_bytes(&self) -> usize {
        #[derive(Default)]
        struct Counter(usize);
        impl fmt::Write for Counter {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                self.0 = self.0.checked_add(s.len()).ok_or(fmt::Error)?;
                Ok(())
            }
        }
        let mut bytes = Counter::default();
        self.write_dump(&mut bytes)
            .expect("summary length overflow");
        bytes.0
    }

    pub fn validate_structure(
        &self,
        program: &ResolvedVirUnit<'_>,
        function: VirFunctionId,
        config: CfgAnalysisConfig,
    ) -> Result<(), SummaryValidationError> {
        validate::validate(self, program, function, config)
    }
}

pub(super) use borrow::field_return_slots;

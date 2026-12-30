//! Checked import plans and non-authorizing observations. The
//! public relation has no private offsets, allocation IDs, solver witnesses
//! or ABI permission slots. The original signatures, scalar contracts and
//! effect bounds are still needed in addition to this relation.
use crate::{InterfaceDeclarationIdentity as Key, predicate_logic::LogicBudget};
use std::collections::BTreeMap;
mod computation;
pub use computation::{Computation, Demand, Domain};
pub mod relation;
pub use relation::Relation;
mod project;
pub(crate) use project::project;

/// The nominal declaration and the predicate declaration are independent
/// identities. A detached segment member is not another closed segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Resource {
    Owner { nominal: Key, predicate: Key },
    Loan { nominal: Key, predicate: Key },
    MutableRecord(Key),
    Package(Key),
    Segment(Key),
    Detached(Key),
    Tree(Key),
}
/// Logical storage obligations, separate from the values transported in them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Buffer {
    Argument { parameter: usize, ty: Key },
    Result(Key),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Normal,
    Miss,
    Hit,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Slot {
    Result,
    Field {
        product: Key,
        ordinal: usize,
        name: String,
    },
    Remainder,
    Member,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    pub slot: Slot,
    pub resource: Resource,
    /// An original root that must survive, not just any member of the union.
    pub root: Option<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Flow {
    Release(usize),
    /// A view suspends immediate use of the returned receiver loan.
    Restore {
        parameter: usize,
        view: bool,
    },
    /// Empty inputs create fresh groups. Otherwise this is one joint
    /// delivery of all the listed resources, not one copy per output.
    Deliver {
        inputs: Vec<usize>,
        outputs: Vec<Output>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Branch {
    pub case: Case,
    pub flows: Vec<Flow>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation {
    pub computation: Option<Computation>,
    /// Indices are logical parameters. Non-resource arguments (including
    /// coordinates, endpoints and keys) are not linear inputs.
    pub inputs: BTreeMap<usize, Resource>,
    pub buffers: Vec<Buffer>,
    pub branches: Vec<Branch>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// Nominal products, disjoint from the legacy flow recipes.
    pub relations: BTreeMap<Key, Relation>,
    pub applications: Vec<relation::Instantiation>,
    pub operations: BTreeMap<Key, Operation>,
    pub calls: usize,
    /// Additional protocol work only, not the cost of checking the caller.
    pub logic_steps: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedReport {
    pub caller: Report,
    /// Per-operation (physical checks, charged units) in the mandatory link
    /// pass. Redistribution counts each incoming case / installed result pair,
    /// even when several results have the same formal exit;
    /// creation and retirement check all exits together per incoming case.
    /// Optional comparison does not repeat the physical ledger.
    pub conservation: BTreeMap<Key, (usize, usize)>,
    /// All static imported instructions, including unreachable branches.
    pub sites: usize,
    pub unreachable: usize,
    /// One Applied observation per reachable pre-call case.
    pub observations: usize,
    pub logic_steps: usize,
}
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Budget,
    Unsupported,
    Projection(Box<Key>),
    Disagreement(Box<Key>),
    Caller,
    Link(Box<super::LinkError>),
    Abi(Box<Key>),
    Route {
        site: crate::VirLocation,
        case: usize,
        instance: u64,
        world: Option<usize>,
    },
    Transport(Box<Key>, crate::verifier::algebra::Failure),
    Application,
}
pub(crate) fn spend(b: &mut LogicBudget, n: usize) -> Result<(), Failure> {
    b.charge(n).map_err(|_| Failure::Budget)
}

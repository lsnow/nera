//! Conservation checks at selected links and optional non-authorizing replay. Identities in a report are
//! local to one verified caller or one replayed block. No report is an input
//! to the verifier. In particular, a carrier is a *coordinate*, not a token.
use super::*;
use crate::predicate_logic::LogicBudget;
use crate::verifier::{resource_steps, summary::transition as boundary};
use crate::{
    VirFieldId, VirLoanId, VirLoanKind, VirLocation, VirMemoryAccess, VirPredicateId, VirValueId,
};
use AbstractAllocationId as Id;
use inductive::InductiveInstanceId;
use owner_sets::{access::Mode, chains::multi, fields::Stamp};

mod borrow;
mod calls;
mod fields;
mod ledger;
pub(in crate::verifier) mod physical;
#[cfg(test)]
mod tests;
pub use borrow::borrowed;
pub use calls::calls;
pub(in crate::verifier) use calls::capture;
pub(crate) use calls::{Lifetime, linked_calls};
pub use fields::hooks;
pub(super) use fields::replacement;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carrier {
    Direct(PredicateBinding),
    Stored(Id, ResourcePayloadKey),
    Attached {
        parent: Id,
        generation: InductiveInstanceId,
        field: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seal {
    Local,
    Finite {
        module: u32,
        holder: PredicateHolder,
        predicate: VirPredicateId,
        index: usize,
    },
    Recursive {
        module: u32,
        holder: PredicateHolder,
        predicate: VirPredicateId,
        generation: InductiveInstanceId,
    },
}

/// Members of one hook are linear obligations over these exact cells, not
/// independent owners. Gaps between cells are not included.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub stamp: Stamp,
    pub cells: Vec<(VirFieldId, ByteRange)>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Owner {
    pub element: VirMemoryAccess,
    pub bytes: ByteRange,
    pub carrier: Carrier,
    pub seal: Seal,
    pub groups: BTreeMap<u32, Group>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Borrow {
    pub allocation: Id,
    pub range: ByteRange,
    pub kind: VirLoanKind,
}
/// A reusable observation, not an input to separation or cleanup. Revisions
/// and content dependencies are both needed even for equal pointer values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkFact {
    pub stamp: Stamp,
    pub range: ByteRange,
    pub value: owner_sets::Address,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceFootprint {
    pub owners: BTreeMap<Id, Owner>,
    pub loans: BTreeMap<VirLoanId, Borrow>,
    pub facts: BTreeMap<(Id, VirFieldId), LinkFact>,
    /// ABI storage is not a third owner. These are actual permission SSA names.
    pub buffers: BTreeMap<Id, VirValueId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub allocation: Id,
    pub range: ByteRange,
    pub mode: Mode,
    /// None denotes an instantiated call effect bound, not an observed load.
    pub field: Option<(Stamp, VirFieldId, VirLocation)>,
}

/// Sources are original allocation identities, never keys or pointer values.
/// None requires an actual release, including all outstanding field duties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flow {
    pub source: Id,
    pub destination: Option<Owner>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceDelta {
    pub flows: Vec<Flow>,
    pub frame: BTreeSet<Id>,
    pub accesses: Vec<Access>,
    pub returned_buffers: BTreeMap<Id, VirValueId>,
    /// Observations that cannot be carried across this step. Any subsequent
    /// occurrence must come from a new check against the current heap.
    pub invalidated: BTreeSet<(Id, VirFieldId)>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    Application(VirLocation),
    /// A non-singleton call. `outcome` is the raw transfer ordinal for
    /// this incoming case, not a normalized state or return block number.
    ApplicationWorld {
        site: VirLocation,
        case: usize,
        outcome: usize,
    },
    /// A splice can have zero stores. The ordinal names the logical step.
    Local(usize),
    /// The actual Free, not the initial drop or the last unlink.
    Reclaimed {
        step: usize,
        site: VirLocation,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub at: Boundary,
    pub input: ResourceFootprint,
    pub delta: ResourceDelta,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub steps: Vec<Step>,
    pub logic_steps: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Budget,
    Unsupported,
    Boundary(boundary::Error),
    Local(multi::Failure),
    Unpaired,
    Source(Id),
    Duplicate(Id),
    Frame(Id),
    Destination(Id),
    Release(Id),
    Borrowed(Id),
    Range(Id),
    Storage,
    Generation,
    Effect,
}
use Failure as E;
type Check<T> = Result<T, E>;
pub(super) fn charge(b: &mut LogicBudget, n: usize) -> Check<()> {
    b.charge(n).map_err(|_| E::Budget)
}

impl ResourceFootprint {
    pub(super) fn insert(&mut self, id: Id, owner: Owner) -> Check<()> {
        let Entry::Vacant(slot) = self.owners.entry(id) else {
            return Err(E::Duplicate(id));
        };
        slot.insert(owner);
        Ok(())
    }
}

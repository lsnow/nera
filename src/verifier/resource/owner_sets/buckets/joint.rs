//! Optional joint representation of an indexed pool and an intrusive order.
//! Full owners are read from the actual CFG once per cut. Neither projection
//! is allowed to supply a missing node, an endpoint or an authority.
use super::{Spec as Input, model::Index, replay::Point, *};
use crate::verifier::resource::owner_sets::{cell::Cell as Link, chains::multi, fields};
mod audit;
mod policy;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Put(u64, u64),
    /// Read an existing payload and promote it. A miss leaves both orders alone.
    Get(u64),
    /// Same as Get, but use the query parameter and return its result.
    Query,
    Touch(u64),
    Evict,
    Remove(u64),
    Clear,
    Destroy,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub index: Columns,
    pub prev: VirFieldId,
    pub next: VirFieldId,
    pub buckets: u64,
    pub limit: u64,
    pub query: Range,
    /// Positive capacity starts with an empty cache and requires an explicit
    /// destroy. The disabled profile has no operations or allocations.
    pub operations: Vec<Operation>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivery {
    pub site: VirLocation,
    pub order: Vec<Id>,
    pub entries: BTreeMap<u64, (Id, u64)>,
    pub pool: BTreeSet<Id>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// Creation, then one actual owner handoff per non-destroy operation.
    pub closed: Vec<Delivery>,
    /// Individual direct link cells, not the interval spanning their union.
    pub links: BTreeMap<VirFieldId, ByteRange>,
    pub reclaimed: Vec<multi::Reclaimed>,
    pub answer: Option<(Id, u64)>,
    pub released: Vec<Id>,
    pub promotions: usize,
    pub logic_steps: usize,
}

// Local allocation ordinals of the two independent arrays. The nominal
// field groups below refer only to nodes, never to these array owners.
const HEADS: Pos = 0;
const ENDS: Pos = 1;
/// Field responsibility for a bucket successor.
pub const INDEX: u32 = 0;
/// Field responsibility for the two directions of the usage order.
pub const ORDER: u32 = 1;
struct Goal {
    entries: BTreeMap<u64, (Pos, u64)>,
    order: Vec<Pos>,
    retiring: Option<Pos>,
    promoted: Option<Pos>,
}

/// Verify a capacity specialization and an entire interval of queries.
/// The caller supplies goals only, never a proposed post-heap or a proof.
pub fn check(
    v: &VerificationPreview,
    function: VirFunctionId,
    s: &Spec,
    b: &mut LogicBudget,
) -> Result<Report> {
    verify(
        Implementation::preview(v).ok_or(F::Unsupported)?,
        function,
        s,
        b,
    )
}
pub(crate) fn verify(
    v: Implementation<'_>,
    function: VirFunctionId,
    s: &Spec,
    b: &mut LogicBudget,
) -> Result<Report> {
    let start = b.remaining();
    let input = Input {
        columns: s.index,
        capacity: Range {
            min: s.limit,
            max: s.limit,
        },
        query: s.query,
        actions: vec![],
    };
    let program = program(v, function, &input, Some([s.prev, s.next]))?;
    if !program.cfg.loop_blocks().is_empty() || s.query.min > s.query.max {
        return Err(F::Unsupported);
    }
    let (tape, answer, goals) = policy::derive(s, b)?;
    let (run, points) = program.verify(tape, answer, b)?;
    let mut result = Report {
        closed: vec![],
        links: BTreeMap::new(),
        reclaimed: vec![],
        answer: run.answer,
        released: run.released,
        promotions: 0,
        logic_steps: 0,
    };
    audit::compare(&program, s, &points, &goals, &mut result, b)?;
    b.charge(1)?;
    result.logic_steps = start - b.remaining();
    Ok(result)
}

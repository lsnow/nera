//! Optional proof of an indexed family of disjoint chains. An expected access
//! is a demand on the actual VIR, never an authority or a supplied heap. The
//! only cyclic part accepted here is proved at a symbolic cut (see induction).
use super::{AbstractAllocationId as Id, *};
use crate::{
    VirBasicBlock, VirBlockId, VirConstant, VirFieldId, VirFunction, VirIndexBounds,
    VirIntegerPredicate as Cmp, VirIntegerType, VirLoopBoundary, VirMemoryAccess, VirTerminator,
    VirValueId as Ssa,
    predicate_logic::{
        LogicError,
        models::{Nat, Operation, maps},
        sets::Arena,
    },
    verifier::FunctionCfgAnalysis,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use symbolic::{Direction, Law};
mod induction;
pub mod joint;
mod model;
mod replay;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Columns {
    pub key: VirFieldId,
    pub value: VirFieldId,
    pub link: VirFieldId,
}

/// Inclusive bounds. Successful replay covers the Cartesian product of the
/// two input intervals, not just selected points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub min: u64,
    pub max: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Create(u64),
    /// Fresh key only. A duplicate must update the existing allocation.
    Insert(u64, u64),
    Update(u64, u64),
    /// Return the selected payload, or zero for an exhaustive miss.
    Query,
    Miss(u64),
    /// Splice the selected original out of its bucket and release it.
    Remove(u64),
    /// Double the active length in a fresh slab of the given physical length.
    Grow(u64),
    Destroy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub columns: Columns,
    pub capacity: Range,
    pub query: Range,
    /// An empty list checks rejection before any allocation, returning zero.
    pub actions: Vec<Action>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Migration {
    pub header: VirBlockId,
    pub old: Id,
    pub new: Id,
    pub active: Range,
    pub physical: u64,
    /// Key to (original allocation, unchanged payload) on both sides.
    pub entries: BTreeMap<u64, (Id, u64)>,
    pub chains: BTreeMap<u64, Vec<Id>>,
    pub moved: Vec<Id>,
    pub backedge_cases: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub migrations: Vec<Migration>,
    pub answer: Option<(Id, u64)>,
    pub released: Vec<Id>,
    pub logic_steps: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Schema,
    Authority,
    Capacity,
    Overflow,
    Split,
    Prefix,
    Duplicate,
    Missing,
    Map,
    Link,
    Access,
    Release,
    Guard,
    Backedge,
    Boundary,
    Patch,
    Order,
    Membership,
    Return,
    Budget,
}
use Failure as F;
type Result<T> = std::result::Result<T, F>;
impl From<LogicError> for F {
    fn from(e: LogicError) -> Self {
        match e {
            LogicError::Overflow => F::Overflow,
            LogicError::Budget => F::Budget,
            _ => F::Map,
        }
    }
}

// Numerals, and positive multiples of a *single* initial length. Cursor,
// current key and the successor expression are universally bound at the cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Term {
    Lit(u64),
    Width(u64),
    Lookup(Range),
    Cursor,
    Successor,
    Key,
}
use Term::*;
impl Range {
    fn lookup(self) -> Term {
        if self.min == self.max {
            Lit(self.min)
        } else {
            Lookup(self)
        }
    }
    fn times(self, factor: u64) -> Result<Self> {
        let scale = |v: u64| v.checked_mul(factor).ok_or(F::Overflow);
        Ok(Self {
            min: scale(self.min)?,
            max: scale(self.max)?,
        })
    }
    fn bounds(self, t: Term) -> Result<Self> {
        match t {
            Lit(n) => Ok(Self { min: n, max: n }),
            Width(f) => self.times(f),
            Lookup(range) => Ok(range),
            _ => Err(F::Guard),
        }
    }
    fn compare(self, l: Term, r: Term, p: Cmp) -> Result<bool> {
        use Cmp::*;
        let a = self.bounds(l)?;
        let b = self.bounds(r)?;
        if l == r {
            return Ok(matches!(p, Equal | LessOrEqual | GreaterOrEqual));
        }
        let lt = |a: Range, b: Range| {
            if a.max < b.min {
                Ok(true)
            } else if a.min >= b.max {
                Ok(false)
            } else {
                Err(F::Split)
            }
        };
        match p {
            LessThan => lt(a, b),
            GreaterThan => lt(b, a),
            GreaterOrEqual => Ok(!lt(a, b)?),
            LessOrEqual => Ok(!lt(b, a)?),
            Equal | NotEqual => {
                let eq = if a.min == a.max && a == b {
                    true
                } else if a.max < b.min || b.max < a.min {
                    false
                } else {
                    return Err(F::Split);
                };
                Ok(eq == (p == Equal))
            }
        }
    }
    fn route(self, key: u64, width: u64) -> Result<u64> {
        if self.min == 0 {
            return Err(F::Capacity);
        }
        Ok(if self.compare(Lit(key), Width(width), Cmp::LessThan)? {
            key
        } else {
            0
        })
    }
}

// Positions are local allocation ordinals. The replay binds each one once to
// a fresh Allocate and its permission, and checks its final Free independently.
type Pos = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Field(Pos, VirFieldId),
    Head(Pos, Term),
}
use Cell::*;
impl Cell {
    fn base(self) -> Pos {
        match self {
            Field(i, _) | Head(i, _) => i,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Root(Pos),
    Token(Pos),
    Raw(Option<Pos>),
    Address(Cell),
    Word(Term),
    Bool(bool),
    Payload(Pos, u64),
    Tail,
    Rest,
}
use Value::*;
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cut {
    old: Pos,
    new: Pos,
    width: u64,
    physical: u64,
    entries: BTreeMap<u64, (Pos, u64)>,
    chains: BTreeMap<u64, Vec<Pos>>,
    moved: Vec<Pos>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum Event {
    Allocate(Pos, Option<u64>),
    Init(Pos, u64),
    Read(Cell, Value),
    Write(Cell, Value),
    Cycle(Cut),
    /// Every changed cell exactly once; distinct coordinates may commute.
    Patch(Vec<(Cell, Value)>),
    Seal(Pos),
    Free(Pos),
}
use self::Event::*;
type Tape = VecDeque<Event>;

/// Recheck typed SSA for the supplied function (length, query) -> payload.
/// No closure or export is inferred from this independent, local result.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    spec: &Spec,
    b: &mut LogicBudget,
) -> Result<Report> {
    let start = b.remaining();
    let program = program(
        Implementation::preview(preview).ok_or(F::Unsupported)?,
        function,
        spec,
        None,
    )?;
    let (tape, answer) = model::derive(spec, b)?;
    let (mut report, _) = program.verify(tape, answer, b)?;
    b.charge(1)?;
    report.logic_steps = start - b.remaining();
    Ok(report)
}

fn program<'a>(
    body: Implementation<'a>,
    function: VirFunctionId,
    spec: &'a Spec,
    order: Option<[VirFieldId; 2]>,
) -> Result<replay::Program<'a>> {
    let Implementation {
        unit,
        report: verification,
    } = body;
    let checked = verification
        .functions()
        .get(&function)
        .ok_or(F::Unsupported)?;
    let cfg = checked.cfg();
    if !verification.is_memory_checked_core0()
        || !verification.trust_report().entries().is_empty()
        || !checked.is_verified()
        || !checked.summary().audit_complete
        // Includes closure audit iff the function has a cycle.
        || !cfg.all_obligations_proven()
        || !cfg.function_entry_state().allocations().is_empty()
    {
        return Err(F::Unsupported);
    }
    let runtime = unit.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(F::Unsupported)?;
    let specs = &unit.as_unit().specs;
    if specs
        .predicate_actions()
        .iter()
        .any(|a| a.location.function() == function)
        || specs
            .contracts()
            .iter()
            .any(|c| c.function == function && (!c.clauses.is_empty() || !c.resources.is_empty()))
    {
        return Err(F::Unsupported);
    }
    let mut loops = BTreeMap::new();
    for inv in specs
        .loop_invariants()
        .iter()
        .filter(|i| i.function == function)
    {
        let boundary = inv.boundary.as_ref().ok_or(F::Unsupported)?;
        if loops
            .insert(boundary.header, boundary)
            .is_some_and(|v| v != boundary)
        {
            return Err(F::Guard);
        }
    }
    Ok(replay::Program {
        f,
        cfg,
        memory: runtime.memory,
        spec,
        loops,
        order,
    })
}

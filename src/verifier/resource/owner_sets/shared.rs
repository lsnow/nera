//! Finite, single-threaded protocol for immutable strong edges. A handle is
//! storage, not a second node owner. Its linear obligation can move to a
//! field and back while the original node remains in the sealed partition.
use super::*;
use crate::{
    VirConstant, VirFieldId as Field, VirIntegerPredicate as Cmp, VirLoanKind, VirTerminator,
    VirValueId as Ssa,
    predicate_logic::{
        LogicError,
        models::{Nat, Operation as Math},
    },
    verifier::resource::algebra,
};
use symbolic::{Direction, Law};
mod guard;
mod ledger;
mod trace;
use ledger::Ledger;
use trace::Trace;

/// A name in the specification, not a capability. Numbered in external
/// delivery order starting at zero. A returned child gets a new name even
/// though its original obligation is unchanged.
pub type Handle = usize;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operation {
    /// One input per link column. Existing handles move, never clone.
    Create {
        value: u64,
        children: Vec<Option<Handle>>,
    },
    /// Deliver a fresh handle iff count < limit.
    Clone {
        source: Handle,
        limit: u64,
    },
    Read {
        source: Handle,
        path: Vec<Field>,
    },
    /// Last release delivers any children in column order before freeing.
    Release(Handle),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub count: Field,
    pub payload: Field,
    pub links: Vec<Field>,
    pub slot: Field,
    pub operations: Vec<Operation>,
    /// Zero-based read ordinal, not the expected value.
    pub answer: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Holder {
    External(Handle, Id),
    Edge(Id, Field),
}
/// Proof-local name of a checked issuance, not the handle allocation itself.
/// The original storage may have been retired while this duty still exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Credential(Id);
impl Credential {
    pub fn issuance(self) -> Id {
        self.0
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub at: VirLocation,
    pub counts: BTreeMap<Id, u64>,
    /// Original issuance site -> (target, current location). Observations only.
    pub obligations: BTreeMap<Credential, (Id, Holder)>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub target: Id,
    pub issuer: Credential,
    pub value: u64,
    pub bytes: ByteRange,
    pub site: VirLocation,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub closed: Vec<Snapshot>,
    pub reads: Vec<Read>,
    pub denied: Vec<usize>,
    pub retired: Vec<Id>,
    /// All allocations, including temporary handle storage, in Free order.
    pub released: Vec<Id>,
    pub guards: BTreeSet<VirFunctionId>,
    pub logic_steps: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Schema,
    Authority,
    Boundary,
    Guard,
    Overflow,
    Count,
    Immutable,
    Transfer,
    Path,
    Loan,
    Reclaim,
    Outstanding,
    Return,
    Budget,
    Inactive(Handle),
}
use Failure as F;
type Result<T> = std::result::Result<T, F>;
impl From<LogicError> for F {
    fn from(e: LogicError) -> Self {
        match e {
            LogicError::Budget => F::Budget,
            LogicError::Overflow => F::Overflow,
            _ => F::Count,
        }
    }
}
impl From<Error> for F {
    fn from(e: Error) -> Self {
        match e {
            E::Budget => F::Budget,
            E::NotIndependent(..) | E::Release(..) => F::Reclaim,
            _ => F::Authority,
        }
    }
}
fn checked(v: Implementation<'_>, f: VirFunctionId) -> Result<()> {
    let Implementation { unit, report } = v;
    let proof = report.functions().get(&f).ok_or(F::Unsupported)?;
    let specs = &unit.as_unit().specs;
    if !report.is_memory_checked_core0()
        || !report.trust_report().entries().is_empty()
        || !proof.is_verified()
        || !proof.summary().audit_complete
        || !proof.cfg().all_obligations_proven()
        || !proof.cfg().function_entry_state().allocations().is_empty()
        || specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f)
        || specs
            .contracts()
            .iter()
            .any(|c| c.function == f && (!c.clauses.is_empty() || !c.resources.is_empty()))
    {
        return Err(F::Unsupported);
    }
    Ok(())
}

/// Replay the actual local program. The only calls admitted are separately
/// proved pure guarded increments. There is no trusted count or initial pool.
pub fn check(
    v: &VerificationPreview,
    f: VirFunctionId,
    s: &Spec,
    b: &mut LogicBudget,
) -> Result<Report> {
    verify(Implementation::preview(v).ok_or(F::Unsupported)?, f, s, b)
}
pub(crate) fn verify(
    v: Implementation<'_>,
    f: VirFunctionId,
    s: &Spec,
    b: &mut LogicBudget,
) -> Result<Report> {
    checked(v, f)?;
    let start = b.remaining();
    let local = LocalTrace::of(v, f).ok_or(F::Unsupported)?;
    if !local.block.parameters.is_empty() {
        return Err(F::Unsupported);
    }
    let resolved = v.unit.resolve().map_err(|_| F::Unsupported)?;
    let mut guards = BTreeSet::new();
    b.charge(1 + local.block.instructions.len() + s.operations.len() + s.links.len())?;
    for op in &local.block.instructions {
        if let I::Call { target, .. } = &op.instruction {
            let id = resolved.runtime().call_target_id(target).ok_or(F::Guard)?;
            if guards.insert(id) {
                guard::prove(v, id, b)?;
            }
        }
    }
    let mut t = Trace::new(f, local, s)?;
    let mut l = Ledger::default();
    let mut r = Report {
        closed: vec![],
        reads: vec![],
        denied: vec![],
        retired: vec![],
        released: vec![],
        guards,
        logic_steps: 0,
    };
    let (add, d) = Law::propose(s.slot, Direction::Insert, b)?;
    let (take, a) = Law::propose(s.slot, Direction::Take, b)?;
    let add = add.replay(&d, b)?;
    let take = take.replay(&a, b)?;
    let mut answers = vec![];
    for (step, op) in s.operations.iter().enumerate() {
        use Operation::*;
        match op {
            Create { value, children } => l.create(&mut t, *value, children, b)?,
            Clone { source, limit } => {
                if !l.duplicate(&mut t, *source, *limit, &add, b)? {
                    r.denied.push(step);
                }
            }
            Read { source, path } => {
                let (read, ssa) = l.read(&mut t, *source, path, b)?;
                answers.push(ssa);
                r.reads.push(read);
            }
            Release(h) => {
                if let Some(id) = l.release(&mut t, *h, &take, b)? {
                    r.retired.push(id);
                }
            }
        }
        r.closed.push(l.close(&t, b)?);
    }
    if !l.empty() {
        return Err(F::Outstanding);
    }
    r.released = t.finish(*answers.get(s.answer).ok_or(F::Return)?)?;
    b.charge(1)?;
    r.logic_steps = start - b.remaining();
    Ok(r)
}

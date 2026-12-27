//! Whole-owner sets: an optional finite partition and the symbolic rules
//! used by CFG induction. Membership describes the one cleanup duty, not a
//! second permission. Only verified SSA or a real slot can supply a token.
use super::*;
use crate::{
    VirFunctionId, VirInstruction as I, VirLocation, VirMemorySchema, VirMemoryTypeKind,
    VirPointerKind,
    predicate_logic::LogicBudget,
    verification::VerificationPreview,
    verifier::resource_steps::{self, Plan, ReplayError, ReplayReport},
};
use AbstractAllocationId as Id;
pub mod access;
pub mod buckets;
mod cell;
pub mod chains;
pub mod fields;
pub mod graph;
mod partition;
pub mod shared;
pub mod symbolic;
use partition::Partition;
#[cfg(test)]
mod tests;

/// A borrowed implementation, never an authority. Provider issuance uses
/// its own unspecialized verification, not a synthetic application preview.
#[derive(Clone, Copy)]
pub(crate) struct Implementation<'a> {
    pub(crate) unit: &'a crate::ValidatedVirUnit,
    pub(crate) report: &'a crate::ProgramVerification,
}
impl<'a> Implementation<'a> {
    fn preview(v: &'a VerificationPreview) -> Option<Self> {
        v.is_checked().then_some(Self {
            unit: v.validated_unit()?,
            report: v.verification()?,
        })
    }
}

/// Borrow the original instruction boundaries for topology proposals. The
/// separate partition replay still checks every precise case and the plan.
struct LocalTrace<'a> {
    memory: &'a VirMemorySchema,
    block: &'a crate::VirBasicBlock,
    entry: &'a ResourceState,
    states: &'a [ResourceState],
}
impl<'a> LocalTrace<'a> {
    fn get(preview: &'a VerificationPreview, function: VirFunctionId) -> Option<Self> {
        Self::of(Implementation::preview(preview)?, function)
    }
    fn of(body: Implementation<'a>, function: VirFunctionId) -> Option<Self> {
        let runtime = body.unit.runtime();
        let f = runtime.functions.iter().find(|f| f.id == function)?;
        let [block] = f.blocks.as_slice() else {
            return None;
        };
        let cfg = body.report.functions().get(&function)?.cfg();
        let states = cfg.block(block.id)?.instruction_states().ok()?;
        (states.len() == block.instructions.len()).then_some(Self {
            memory: runtime.memory,
            block,
            entry: cfg.function_entry_state(),
            states,
        })
    }
}

/// Set names are local to this proof. Once used, even an empty set retains
/// its nominal element type. Independent owners need not have the same type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    Independent,
    Set(u32),
}

/// Exact allocation pointer and current token SSA, not a raw alias. Revision
/// starts at zero and advances on every change of membership, including removal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim {
    pub binding: PredicateBinding,
    pub revision: usize,
}

/// Atomic insertion, extraction, or transfer of a nonempty subset. Changes
/// sharing the same instruction boundary execute in the supplied order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub before: VirLocation,
    pub from: Place,
    pub to: Place,
    pub owners: Vec<Claim>,
}

/// An observed raw value, not a membership assertion. No target is looked up
/// in the partition when recording a link, including cross-set or stale links.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    Null,
    Location(Id, u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Acquired {
        id: Id,
        binding: PredicateBinding,
    },
    Changed {
        from: Place,
        to: Place,
        revisions: BTreeMap<Id, usize>,
    },
    Link {
        source: Id,
        place: Place,
        offset: u64,
        previous: Option<Address>,
        current: Address,
    },
    Rebound {
        id: Id,
        binding: PredicateBinding,
    },
    Released {
        id: Id,
        binding: PredicateBinding,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub replay: ReplayReport,
    pub events: Vec<(VirLocation, Event)>,
    /// Includes the prerequisite step replay, not proposal generation.
    pub logic_steps: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Replay(ReplayError),
    Symbolic(crate::predicate_logic::LogicError),
    Access(VirLocation, access::Failure),
    Unsupported,
    Budget,
    Site(VirLocation),
    InvalidChange(VirLocation),
    Duplicate(VirLocation, Id),
    Binding(VirLocation, Id),
    Stale(VirLocation, Id),
    Source(VirLocation, Id),
    Element(VirLocation, Id),
    Owner(VirLocation, Id, PredicateError),
    NotIndependent(VirLocation, Id),
    Release(VirLocation, Id),
    Observation(VirLocation),
    Outstanding(Id),
}
use self::Error as E;

fn charge(budget: &mut LogicBudget, n: usize) -> Result<(), E> {
    budget.charge(n).map_err(|_| E::Budget)
}

/// Check one complete local lifetime. The original step checker must accept
/// first. The extra proof can fail without changing the program's verdict.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    changes: &[Change],
    budget: &mut LogicBudget,
) -> Result<Report, E> {
    walk(preview, function, plan, changes, None, None, budget)
}

fn walk(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    changes: &[Change],
    mut audit: Option<&mut access::Audit<'_>>,
    mut symbolic: Option<&mut symbolic::Audit>,
    budget: &mut LogicBudget,
) -> Result<Report, E> {
    let start = budget.remaining();
    let replay = resource_steps::replay(preview, function, plan, budget).map_err(E::Replay)?;
    let unit = preview.validated_unit().ok_or(E::Unsupported)?;
    let runtime = unit.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::Unsupported)?;
    let [block] = f.blocks.as_slice() else {
        return Err(E::Unsupported);
    };
    // No hidden root, package, borrow or ownership-bearing input may be
    // silently reclassified as a set. Replay proved a unique precise path.
    if !block.parameters.is_empty()
        || unit
            .as_unit()
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == function)
    {
        return Err(E::Unsupported);
    }
    let cfg = preview.verification().ok_or(E::Unsupported)?.functions()[&function].cfg();
    let states = cfg
        .block(block.id)
        .ok_or(E::Unsupported)?
        .instruction_conditional_states();
    let mut before = cfg.function_entry_state();
    if !before.allocations().is_empty() || states.len() != block.instructions.len() {
        return Err(E::Unsupported);
    }
    let mut ledger = Partition::default();
    let mut events = vec![];
    charge(budget, changes.len())?;
    let mut prior = 0;
    for change in changes {
        match change.before {
            VirLocation::Instruction {
                function: f,
                block: b,
                ordinal,
            } if f == function
                && b == block.id
                && ordinal >= prior
                && ordinal < states.len() as u64 =>
            {
                prior = ordinal
            }
            other => return Err(E::Site(other)),
        }
    }
    let mut pending = changes.iter().peekable();
    for (i, (op, state)) in block.instructions.iter().zip(states).enumerate() {
        charge(budget, 1)?;
        let [after] = state.cases() else {
            return Err(E::Unsupported);
        };
        let site = VirLocation::Instruction {
            function,
            block: block.id,
            ordinal: i as u64,
        };
        while let Some(change) = pending.next_if(|c| c.before == site) {
            let event = if let Some(pool) = symbolic.as_deref_mut() {
                pool.change(&mut ledger, before, runtime.memory, change, budget)?
            } else {
                ledger.change(before, runtime.memory, change, budget)?
            };
            events.push((site, event));
        }
        if let Some(event) = ledger.step(runtime.memory, site, &op.instruction, before, after)? {
            if let Some(pool) = symbolic.as_deref_mut() {
                pool.observe(site, &op.instruction, &event, budget)?;
            }
            events.push((site, event));
        }
        if let Some(audit) = audit.as_deref_mut() {
            audit.visit(&ledger, site, &op.instruction, before, after, budget)?;
        }
        before = after;
    }
    if let Some(c) = pending.next() {
        return Err(E::Site(c.before));
    }
    ledger.finish(before)?;
    Ok(Report {
        replay,
        events,
        logic_steps: start - budget.remaining(),
    })
}

fn address(p: AbstractPointer) -> Option<Address> {
    if p.is_exact_null() {
        return Some(Address::Null);
    }
    let AbstractProvenance::Known(id) = p.provenance() else {
        return None;
    };
    Some(Address::Location(id, p.offset_bytes().exact_value()?))
}

// Only actual raw stores generate topology events. A missing old observation
// is not a null edge, and a lost new observation cannot establish a write.
fn link(
    memory: &VirMemorySchema,
    op: &I,
    before: &ResourceState,
    after: &ResourceState,
) -> Option<(Id, u64, Option<Address>, Address)> {
    let (pointer, value, access) = match *op {
        I::Initialize {
            pointer,
            value,
            access,
            ..
        }
        | I::Store {
            pointer,
            value,
            access,
            ..
        }
        | I::Write {
            pointer,
            value,
            access,
            ..
        } => (pointer, value, access),
        _ => return None,
    };
    let AbstractValue::Pointer(dst) = *before.value(pointer)? else {
        return None;
    };
    let AbstractValue::Pointer(src) = *before.value(value)? else {
        return None;
    };
    let Address::Location(id, offset) = address(dst)? else {
        return None;
    };
    let range =
        ByteRange::from_start_and_length(offset, memory.object_shape(access).ok()?.size_bytes())
            .ok()?;
    let old = before
        .allocation(id)?
        .address_content(range, access)
        .and_then(address);
    let new = address(after.allocation(id)?.address_content(range, access)?)?;
    (new == address(src)?).then_some((id, offset, old, new))
}

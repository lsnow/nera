//! Structural induction for an attached single-tail segment. Read-only replay
//! is distinct from the atomic transfer on an existing caller package. Neither
//! is a published summary; the segment equation alone never supplies slots.
use super::*;
use crate::predicate_logic::auxiliary::induction::{segment_shape, traversal_shape};
use crate::{
    ResolvedVirUnit, VirAbiValue, VirBlockId, VirConstant, VirFieldId, VirFunction, VirFunctionId,
    VirInstruction as I, VirIntegerPredicate, VirInterfaceTransfer, VirLocation, VirPointerKind,
    VirTerminator as T,
};

mod caller;
mod induction;
mod plan;
mod selector;
mod walk;
pub use caller::{ExtractionBoundary, OutputSites, replay_extraction_boundary};
pub(in crate::verifier) use induction::{
    Path, Trace,
    insert::{Insertion, insertion_paths},
    paths,
};
pub(in crate::verifier) use plan::{Plan, Store};
pub mod sequence;
mod step;
use crate::verifier::summary::{
    Knowledge, ResourceName, SummaryEffects, SummaryFootprint, SummaryRange,
};
pub use step::Case;
use step::{Frame, Term};
mod boundary;
pub(in crate::verifier::resource) use boundary::Obligation;
pub(in crate::verifier) use boundary::{Call, begin};
mod transition;
pub(super) use transition::Residual;
pub(crate) use transition::check_delivery;
pub(in crate::verifier) use transition::insert;
pub use transition::{ExtractionTransfer, transfer_segment_extraction};

#[cfg(test)]
mod tests;

/// Sites in the supplied body, not a transferable proof or an owner.
#[derive(Debug, PartialEq, Eq)]
pub struct ExtractionReplay {
    pub descent: VirLocation,
    pub singleton: VirBlockId,
    pub last_child: VirBlockId,
    pub local_hit: VirBlockId,
    pub deeper_miss: VirBlockId,
    pub deeper_hit: VirBlockId,
    /// Union over all paths, not just the caller's actual discriminant.
    pub effects: SummaryEffects,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtractionFailure {
    Budget,
    Profile,
    Instruction(VirLocation),
    Edge(VirLocation),
}
use ExtractionFailure as Error;

#[derive(Clone, Copy)]
struct Layout {
    node: VirMemoryAccess,
    forward: VirFieldId,
    backward: VirFieldId,
    raw: VirMemoryAccess,
    // A word type, not a preferred offset or a selected field.
    key: Option<VirMemoryAccess>,
}

fn charge(budget: &mut LogicBudget, n: usize) -> Result<(), Error> {
    budget.charge(n).map_err(|_| Error::Budget)
}

fn link_layout(
    unit: &ResolvedVirUnit<'_>,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<Layout, Error> {
    let memory = unit.runtime().memory;
    let segment = traversal_shape(definition).ok_or(Error::Profile)?;
    let shape = definition
        .validate(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(|e| {
            if e == DefinitionError::Budget {
                Error::Budget
            } else {
                Error::Profile
            }
        })?;
    let node = segment.ty;
    let Some(VirMemoryTypeKind::Struct { fields }) = memory.kind(node.ty) else {
        return Err(Error::Profile);
    };
    charge(budget, fields.len())?;
    let field = |index: u32| fields.get(index as usize).copied().ok_or(Error::Profile);
    let forward = field(segment.field)?;
    let backward = field(segment.back_field.ok_or(Error::Profile)?)?;
    let raw = memory
        .field(forward)
        .and_then(|f| memory.access(f.ty))
        .ok_or(Error::Profile)?;
    if shape.pointee != node
        || memory.layout(node.layout).is_none_or(|l| l.size_bytes == 0)
        || memory.field(backward).is_none_or(|f| f.ty != raw.ty)
        || !matches!(memory.kind(raw.ty),Some(VirMemoryTypeKind::Pointer{pointee,kind:VirPointerKind::Raw,mutability:crate::VirMutability::Mutable}) if *pointee==node.ty)
        || !fields.iter().all(|id| {
            matches!(
                memory.field(*id).and_then(|f| memory.kind(f.ty)),
                Some(
                    VirMemoryTypeKind::Bool
                        | VirMemoryTypeKind::Integer(_)
                        | VirMemoryTypeKind::Pointer {
                            kind: VirPointerKind::Raw,
                            ..
                        }
                )
            )
        })
    {
        return Err(Error::Profile);
    }
    Ok(Layout {
        node,
        forward,
        backward,
        raw,
        key: None,
    })
}

fn layout(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<Layout, Error> {
    let Layout {
        node,
        forward,
        backward,
        raw,
        ..
    } = link_layout(unit, definition, budget)?;
    let memory = unit.runtime().memory;
    let segment = traversal_shape(definition).ok_or(Error::Profile)?;
    let abi = &unit
        .runtime()
        .abis
        .function(f.id)
        .ok_or(Error::Profile)?
        .signature;
    let ([root, target], [returned]) = (abi.parameters(), abi.results()) else {
        return Err(Error::Profile);
    };
    let ptr = VirType::Pointer { access: node };
    let key = if f.signature.parameters.last() == Some(&VirType::U64) {
        let VirAbiValue::Scalar {
            access,
            ty: VirType::U64,
        } = target.value()
        else {
            return Err(Error::Profile);
        };
        if !matches!(
            memory.kind(access.ty),
            Some(VirMemoryTypeKind::Integer(crate::VirIntegerType::U64))
        ) || segment.last.is_some()
            || segment.before.is_none()
        {
            return Err(Error::Profile);
        }
        // Preserve the previous instruction budget. The actual comparison
        // operand is resolved in the checked walk, not by scanning fields.
        for block in &f.blocks {
            charge(budget, block.instructions.len())?;
        }
        Some(*access)
    } else {
        if segment.last.is_none()
            || !matches!(target.value(),VirAbiValue::Scalar{access,..} if *access==raw)
        {
            return Err(Error::Profile);
        }
        None
    };
    if f.signature.parameters
        != [
            ptr,
            VirType::Permission,
            if key.is_some() { VirType::U64 } else { ptr },
        ]
        || f.signature.results != [ptr, VirType::Permission]
        || root.parameter_slots() != [0, 1]
        || target.parameter_slots() != [2]
        || returned.result_slots() != [0, 1]
        || root.value() != returned.value()
        || target.interface().transfer != VirInterfaceTransfer::Copy
        || root.interface().transfer != VirInterfaceTransfer::Move
        || returned.interface().transfer != VirInterfaceTransfer::Move
        || !matches!(root.value(),VirAbiValue::Pointer{access,pointee} if *pointee==node && matches!(memory.kind(access.ty),Some(VirMemoryTypeKind::Pointer{kind:VirPointerKind::Own,..})))
    {
        return Err(Error::Profile);
    }
    Ok(Layout {
        node,
        forward,
        backward,
        raw,
        key,
    })
}

/// Replay the *body* under a conditional structural premise: a nonempty,
/// null-terminated, finite segment of initialized, disjoint whole heap owners,
/// no loans, each nonempty direct child attached exactly once and the last
/// slot empty. The selector is comparison-only (a raw address or a word
/// compared with the actual direct child's initialized field). The definition is typed
/// syntax revalidated here, not an imported predicate instance.
///
/// Miss returns the input. Hit returns the removed owner with both links null
/// and the shortened original root in its slot. The caller must still prove
/// the input, discriminate the result and unpack that slot. This routine
/// cannot certify a call site, the rest of the unit, or a `Checked` verdict.
pub fn replay_segment_extraction(
    unit: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<ExtractionReplay, Error> {
    replay(unit, function, definition, budget, |_, _, _, _| Ok(())).map(|(report, _)| report)
}

// The caller receives a private route plan, never a mutable public report.
fn replay(
    unit: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
    visit: impl FnMut(Case, &Frame, &crate::VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<(ExtractionReplay, Plan<Case>), Error> {
    check_cases(
        unit,
        function,
        definition,
        Case::propose().ok_or(Error::Profile)?,
        budget,
        visit,
    )
}

// Explicit internal guidance supplies labels only. It cannot supply entry
// states, routes, outcomes or a descent hypothesis. Never search on failure.
fn check_cases(
    unit: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
    definition: &InductiveDefinition<VirMemoryAccess>,
    cases: Vec<Case>,
    budget: &mut LogicBudget,
    visit: impl FnMut(Case, &Frame, &crate::VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<(ExtractionReplay, Plan<Case>), Error> {
    let initial = budget.remaining();
    charge(budget, unit.runtime().functions.len())?;
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Error::Profile)?;
    let layout = layout(unit, f, definition, budget)?;
    if !Case::covers(cases.iter().copied()) {
        return Err(Error::Profile);
    }
    let walk::Traversal {
        routes,
        descent: cut,
    } = walk::prove(
        unit,
        f,
        &layout,
        cases
            .into_iter()
            .map(|c| (c, Frame::new(c), Frame::entry())),
        budget,
        |_| true,
        visit,
    )?;
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    for &(write, node, field) in routes.iter().flat_map(|r| &r.accesses) {
        let events = if write { &mut writes } else { &mut reads };
        if node == step::Node::Root {
            events.insert((true, field));
        }
        // The strict child's root and descendants both belong to this
        // input's descendant domain. One substitution is a fixed point.
        events.insert((false, field));
    }
    // Historical named diagnostics are a projection, not the premises
    // or the source of the private partition.
    let exit = |case| {
        routes
            .iter()
            .find_map(|r| (r.guard == case).then_some(r.exit))
            .ok_or(Error::Profile)
    };
    let memory = unit.runtime().memory;
    let node = memory.layout(layout.node.layout).ok_or(Error::Profile)?;
    let size = memory
        .layout(layout.raw.layout)
        .ok_or(Error::Profile)?
        .size_bytes;
    let mut project = |events: BTreeSet<(bool, VirFieldId)>| {
        let mut result = Vec::new();
        for (root, field) in events {
            charge(budget, node.fields.len())?;
            let offset = node
                .fields
                .iter()
                .find(|f| f.field == field)
                .ok_or(Error::Profile)?
                .offset_bytes;
            let width = if field == layout.forward || field == layout.backward {
                size
            } else {
                memory
                    .layout(layout.key.ok_or(Error::Profile)?.layout)
                    .ok_or(Error::Profile)?
                    .size_bytes
            };
            let range =
                ByteRange::from_start_and_length(offset, width).map_err(|_| Error::Profile)?;
            result.push(SummaryFootprint {
                resource: if root {
                    ResourceName::Input {
                        parameter: 0,
                        payload_offsets: vec![],
                    }
                } else {
                    ResourceName::InductiveChild { parameter: 0 }
                },
                range: SummaryRange::Exact(range),
            });
        }
        Ok(Knowledge::Known(result))
    };
    let report = ExtractionReplay {
        effects: SummaryEffects {
            may_read: project(reads)?,
            may_write: project(writes)?,
            may_free: Knowledge::Known(vec![]),
        },
        descent: cut.ok_or(Error::Profile)?,
        singleton: exit(Case::Singleton)?,
        last_child: exit(Case::LastChild)?,
        local_hit: exit(Case::Here)?,
        deeper_miss: exit(Case::ThereMiss)?,
        deeper_hit: exit(Case::ThereHit)?,
    };
    let plan = Plan::new(f, routes, &report.effects, initial - budget.remaining());
    plan.probe().ok_or(Error::Profile)?;
    Ok((report, plan))
}

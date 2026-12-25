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
pub use caller::{ExtractionBoundary, OutputSites, replay_extraction_boundary};
pub(in crate::verifier) use induction::{
    Path,
    insert::{Insertion, insertion_paths},
    paths,
};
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
    key: Option<(VirFieldId, VirMemoryAccess, ByteRange)>,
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
        // Identify the actual typed selector slot from the callee, not a
        // preferred field, offset, or value seen at a particular call site.
        let mut key = None;
        for op in f.blocks.iter().flat_map(|b| &b.instructions) {
            charge(budget, 1)?;
            if let I::FieldAddress {
                owner,
                field,
                field_access,
                ..
            } = op.instruction
                && owner == node
                && field_access == *access
                && key.replace(field).is_some_and(|old| old != field)
            {
                return Err(Error::Profile);
            }
        }
        let field = key.ok_or(Error::Profile)?;
        let offset = memory
            .layout(node.layout)
            .ok_or(Error::Profile)?
            .fields
            .iter()
            .find(|s| s.field == field)
            .ok_or(Error::Profile)?
            .offset_bytes;
        let bytes = ByteRange::from_start_and_length(
            offset,
            memory
                .layout(access.layout)
                .ok_or(Error::Profile)?
                .size_bytes,
        )
        .map_err(|_| Error::Profile)?;
        Some((field, *access, bytes))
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
    replay(
        unit,
        function,
        definition,
        budget,
        |_, _, _| Ok(()),
        |_, _, _, _| Ok(()),
    )
}

// A transfer may instantiate the exact local write sites while replaying the
// body. The public, mutable site report is never an input to that operation.
fn replay(
    unit: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
    mut write: impl FnMut(&Frame, &crate::VirBasicBlock, usize) -> Result<(), Error>,
    mut visit: impl FnMut(Case, &Frame, &crate::VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<ExtractionReplay, Error> {
    charge(budget, unit.runtime().functions.len())?;
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Error::Profile)?;
    let layout = layout(unit, f, definition, budget)?;
    charge(budget, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut covered = BTreeSet::new();
    let mut cut = None;
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    // Exhaust the constructor split, not a sample of concrete lengths. The
    // last three worlds retain an arbitrary nonempty opaque remainder.
    let mut path = |case| {
        let mut frame = Frame::new(case);
        let mut block = *blocks.get(&f.entry).ok_or(Error::Profile)?;
        let mut incoming = Frame::entry();
        let mut seen = BTreeSet::new();
        loop {
            charge(budget, 1 + block.parameters.len())?;
            if !seen.insert(block.id) || incoming.len() != block.parameters.len() {
                return Err(Error::Profile);
            }
            covered.insert(block.id);
            frame.bind(&block.parameters, incoming);
            for (i, op) in block.instructions.iter().enumerate() {
                charge(budget, 1)?;
                let site = VirLocation::Instruction {
                    function,
                    block: block.id,
                    ordinal: i as u64,
                };
                if let I::Call { target, .. } = &op.instruction {
                    if unit.runtime().call_target_id(target) != Some(function)
                        || cut.is_some_and(|other| other != site)
                    {
                        return Err(Error::Instruction(site));
                    }
                    cut = Some(site);
                }
                frame
                    .apply(&layout, &op.instruction)
                    .ok_or(Error::Instruction(site))?;
                let (pointer, events) = match op.instruction {
                    I::Write { pointer, .. } => {
                        write(&frame, block, i)?;
                        (pointer, &mut writes)
                    }
                    I::Load { pointer, .. } => (pointer, &mut reads),
                    _ => continue,
                };
                let Some(Term::Field(node, field)) = frame.get(pointer) else {
                    return Err(Error::Instruction(site));
                };
                if node == step::Node::Root {
                    events.insert((true, field));
                }
                // At the strict-child cut, even a callee root is a descendant
                // of this input. Repeating the substitution reaches a fixed
                // point immediately; do not drop this on a concrete miss.
                events.insert((false, field));
            }
            visit(case, &frame, block, &layout)?;
            let site = VirLocation::Terminator {
                function,
                block: block.id,
            };
            let edge = Error::Edge(site);
            let target = match &block.terminator.terminator {
                T::Jump { target } => target,
                T::Branch {
                    condition,
                    then_target,
                    else_target,
                } => match frame.get(*condition) {
                    Some(Term::Guard(true)) => then_target,
                    Some(Term::Guard(false)) => else_target,
                    _ => return Err(edge),
                },
                T::Return { values } => {
                    if !frame.finish(values) {
                        return Err(edge);
                    }
                    return Ok(block.id);
                }
            };
            charge(budget, target.arguments.len())?;
            incoming = frame.forward(&target.arguments).ok_or(edge)?;
            block = *blocks.get(&target.block).ok_or(edge)?;
        }
    };
    let singleton = path(Case::Singleton)?;
    let last_child = path(Case::LastChild)?;
    let local_hit = path(Case::Here)?;
    let deeper_miss = path(Case::ThereMiss)?;
    let deeper_hit = path(Case::ThereHit)?;
    if covered.len() != blocks.len() {
        return Err(Error::Profile);
    }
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
            let range = match layout.key {
                Some((key, _, bytes)) if field == key => bytes,
                _ => ByteRange::from_start_and_length(offset, size).map_err(|_| Error::Profile)?,
            };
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
    Ok(ExtractionReplay {
        effects: SummaryEffects {
            may_read: project(reads)?,
            may_write: project(writes)?,
            may_free: Knowledge::Known(vec![]),
        },
        descent: cut.ok_or(Error::Profile)?,
        singleton,
        last_child,
        local_hit,
        deeper_miss,
        deeper_hit,
    })
}

//! Inverse of a removal, with *two* independent inputs. The destination is
//! nonempty. Its old direct successor, if present, keeps its opaque suffix.
//! No recurrence or unrolling is needed to prove this local rewrite.
use super::super::step::Node::{Child, Rest, Root};
use super::*;
use crate::VirBasicBlock;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Insertion {
    pub predicate: crate::VirPredicateId,
    pub effects: SummaryEffects,
    // No successor / nonempty suffix, in return-evidence order.
    pub exits: [VirBlockId; 2],
}

struct Split {
    layout: Layout,
    forward: ByteRange,
    backward: ByteRange,
    routes: [Vec<VirBlockId>; 2],
    proof: Insertion,
}

// Exhaust both constructor alternatives, including the one not selected by
// a concrete call. Each edge forwards the entire set of linear SSA values.
fn split(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    mut write: impl FnMut(bool, &Frame, &VirBasicBlock, usize) -> Result<(), Error>,
    mut visit: impl FnMut(bool, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Split, Error> {
    let vir = unit.as_unit();
    let predicate =
        crate::vir::inductive_interface::insertion_predicate(vir, f).ok_or(Error::Profile)?;
    let [decl] = vir.specs.predicates() else {
        return Err(Error::Profile);
    };
    let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
        return Err(Error::Profile);
    };
    if !vir.specs.proves().is_empty()
        || !vir.specs.helper_applications.is_empty()
        || !vir.specs.trust_entries().is_empty()
    {
        return Err(Error::Profile);
    }
    let source = vir
        .source_map
        .source_span_for_origin(decl.origin)
        .ok_or(Error::Profile)?
        .source;
    let layout = link_layout(unit, d, budget)?;
    let memory = unit.runtime().memory;
    let node = memory.layout(layout.node.layout).ok_or(Error::Profile)?;
    let size = memory
        .layout(layout.raw.layout)
        .ok_or(Error::Profile)?
        .size_bytes;
    let field = |id| {
        let offset = node
            .fields
            .iter()
            .find(|slot| slot.field == id)?
            .offset_bytes;
        ByteRange::from_start_and_length(offset, size).ok()
    };
    let forward = field(layout.forward).ok_or(Error::Profile)?;
    let backward = field(layout.backward).ok_or(Error::Profile)?;
    charge(budget, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut covered = BTreeSet::new();
    let mut reads = vec![];
    let mut writes = vec![];
    let mut routes = [vec![], vec![]];
    for (n, route) in routes.iter_mut().enumerate() {
        let suffix = n != 0;
        let mut frame = Frame::insertion(suffix);
        let mut args = vec![
            Term::Address(Root),
            Term::Owner(Root),
            Term::Address(Child),
            Term::Owner(Child),
        ];
        let mut block = *blocks.get(&f.entry).ok_or(Error::Profile)?;
        let mut seen = BTreeSet::new();
        loop {
            charge(budget, block.parameters.len() + 1)?;
            if !seen.insert(block.id) || args.len() != block.parameters.len() {
                return Err(Error::Profile);
            }
            covered.insert(block.id);
            route.push(block.id);
            frame.bind(&block.parameters, args);
            for (i, op) in block.instructions.iter().enumerate() {
                charge(budget, 1)?;
                let site = VirLocation::Instruction {
                    function: f.id,
                    block: block.id,
                    ordinal: i as u64,
                };
                if !vir
                    .source_map
                    .source_span(site)
                    .is_some_and(|s| s.source == source)
                {
                    return Err(Error::Instruction(site));
                }
                frame
                    .apply(&layout, &op.instruction)
                    .ok_or(Error::Instruction(site))?;
                let (pointer, events) = match op.instruction {
                    I::Write { pointer, .. } => {
                        if !matches!(i.checked_sub(1).map(|j|&block.instructions[j].instruction),Some(I::FieldAddress{result,..}) if result.id==pointer)
                        {
                            return Err(Error::Instruction(site));
                        }
                        write(suffix, &frame, block, i)?;
                        (pointer, &mut writes)
                    }
                    I::Load { pointer, .. } => (pointer, &mut reads),
                    _ => continue,
                };
                let Some(Term::Field(role, slot)) = frame.get(pointer) else {
                    return Err(Error::Instruction(site));
                };
                let resource = match role {
                    Root | Child => ResourceName::Input {
                        parameter: if role == Root { 0 } else { 2 },
                        payload_offsets: vec![],
                    },
                    Rest => ResourceName::InductiveChild { parameter: 0 },
                    _ => return Err(Error::Profile),
                };
                let event = SummaryFootprint {
                    resource,
                    range: SummaryRange::Exact(if slot == layout.forward {
                        forward
                    } else {
                        backward
                    }),
                };
                if !events.contains(&event) {
                    events.push(event)
                }
            }
            visit(suffix, &frame, block, &layout)?;
            let edge = Error::Edge(VirLocation::Terminator {
                function: f.id,
                block: block.id,
            });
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
                    break;
                }
            };
            charge(budget, target.arguments.len())?;
            args = frame.forward(&target.arguments).ok_or(edge)?;
            block = *blocks.get(&target.block).ok_or(edge)?;
        }
    }
    let exits = [
        *routes[0].last().ok_or(Error::Profile)?,
        *routes[1].last().ok_or(Error::Profile)?,
    ];
    if exits[0] == exits[1]
        || covered.len() != blocks.len()
        || reads.len() != 1
        || writes.len() != 4
    {
        return Err(Error::Profile);
    }
    let effects = SummaryEffects {
        may_read: Knowledge::Known(reads),
        may_write: Knowledge::Known(writes),
        may_free: Knowledge::Known(vec![]),
    };
    Ok(Split {
        layout,
        forward,
        backward,
        routes,
        proof: Insertion {
            predicate,
            effects,
            exits,
        },
    })
}

pub(in crate::verifier) fn insertion_paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
) -> Option<(Insertion, Vec<Path>)> {
    if !entry.loans.is_empty() || entry.allocations.len() != 2 {
        return None;
    }
    let split = split(
        unit,
        f,
        &mut LogicBudget::default(),
        |_, _, _, _| Ok(()),
        |_, _, _, _| Ok(()),
    )
    .ok()?;
    let block = f.blocks.iter().find(|b| b.id == f.entry)?;
    let [a, p, b, q] = block.parameters.as_slice() else {
        return None;
    };
    let owner = |a: &VirValue, p: &VirValue| {
        let AbstractValue::Pointer(pointer) = *entry.value(a.id)? else {
            return None;
        };
        let AbstractValue::Permission(token) = *entry.value(p.id)? else {
            return None;
        };
        let alloc = id(pointer.provenance())?;
        (alloc != REST && token.provenance() == pointer.provenance()).then_some((alloc, token))
    };
    let (root, token) = owner(a, p)?;
    let (item, _) = owner(b, q)?;
    if root == item {
        return None;
    }
    let prototype = entry.allocation(root)?;
    let mut paths = vec![];
    for (n, blocks) in split.routes.into_iter().enumerate() {
        let mut path = Path {
            case: None,
            blocks,
            state: entry.clone(),
            slots: BTreeMap::new(),
            root,
            prototype: prototype.clone(),
            backward: split.backward,
            forward: split.forward,
            layout: split.layout,
        };
        path.cell(item, path.backward, AbstractPointer::null())?;
        path.cell(item, path.forward, AbstractPointer::null())?;
        if n == 0 {
            path.cell(root, path.forward, AbstractPointer::null())?;
        } else {
            path.state.define_allocation(REST, prototype.clone()).ok()?;
            path.cell(root, path.forward, path.address(REST))?;
            path.cell(REST, path.backward, path.address(root))?;
            path.slots.insert(
                root,
                AbstractPermission::new(
                    AbstractProvenance::Known(REST),
                    token.range(),
                    token.access(),
                    token.free_capability(),
                ),
            );
        }
        paths.push(path);
    }
    Some((split.proof, paths))
}

pub(in crate::verifier::resource::inductive::extraction) fn replay_insertion(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    write: impl FnMut(bool, &Frame, &VirBasicBlock, usize) -> Result<(), Error>,
) -> Result<Insertion, Error> {
    Ok(split(unit, f, budget, write, |_, _, _, _| Ok(()))?.proof)
}

pub(in crate::verifier::resource::inductive::extraction) fn observe_insertion(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    visit: impl FnMut(bool, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Insertion, Error> {
    Ok(split(unit, f, budget, |_, _, _, _| Ok(()), visit)?.proof)
}

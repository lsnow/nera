//! Reuse the scalar walk's exact cases and raw transfers. A prefix of real
//! allocations/initializations is followed only by stores, frees and control.
use super::*;
use crate::{
    VirIntegerType, VirMemoryTypeKind,
    verifier::{
        ByteRange,
        algebra::{
            Carrier, ResourceFootprint,
            physical::{direct_product, direct_step},
        },
    },
};

#[derive(Clone, Copy, Debug)]
pub(super) enum Effect {
    Boundary,
    Write { id: Id, index: usize, word: u64 },
    Free(Id),
    Jump(VirBlockId),
    Branch([VirBlockId; 2]),
    Return,
}
#[derive(Clone, Debug)]
pub(super) struct Row {
    pub binding: PredicateBinding,
    pub words: Vec<u64>,
}
pub(super) type Rows = BTreeMap<Id, Row>;
#[derive(Clone, Debug)]
pub(super) struct Event {
    pub site: Site,
    pub before: Rows,
    pub after: Option<Rows>,
    pub effect: Effect,
}

pub(super) struct Layout {
    element: VirMemoryAccess,
    cells: Vec<(ByteRange, VirMemoryAccess)>,
}
impl Layout {
    pub(super) fn resolve(memory: &VirMemorySchema, slots: &[Slot]) -> Result<Self, E> {
        let owner = memory
            .field(slots.first().ok_or(E::Schema)?.field)
            .ok_or(E::Schema)?
            .owner;
        let element = memory.access(owner).ok_or(E::Schema)?;
        let layout = memory.layout(element.layout).ok_or(E::Schema)?;
        let mut cells = Vec::new();
        let mut starts = BTreeSet::new();
        for slot in slots {
            let field = memory.field(slot.field).ok_or(E::Schema)?;
            let offset = layout
                .fields
                .iter()
                .find(|x| x.field == slot.field)
                .ok_or(E::Schema)?
                .offset_bytes;
            let range = ByteRange::from_start_and_length(offset, 8).map_err(|_| E::Schema)?;
            if field.owner != owner
                || slot.empty == slot.full
                || offset % 8 != 0
                || !starts.insert(offset)
                || !matches!(
                    memory.kind(field.ty),
                    Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
                )
            {
                return Err(E::Schema);
            }
            cells.push((range, memory.access(field.ty).ok_or(E::Schema)?));
        }
        Ok(Self { element, cells })
    }
    pub(super) fn rows(
        &self,
        h: &ResourceState,
        fp: &ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<Rows, E> {
        let mut rows = BTreeMap::new();
        for (&id, owner) in &fp.owners {
            charge(b, self.cells.len())?;
            let Carrier::Direct(binding) = owner.carrier else {
                return Err(E::Unsupported);
            };
            let allocation = h.allocation(id).ok_or(E::Unsupported)?;
            let mut words = Vec::new();
            for &(range, access) in &self.cells {
                let Some(AbstractValue::U64(n)) = allocation.scalar_content(range, access) else {
                    return Err(E::Unsupported);
                };
                words.push(n.exact_value().ok_or(E::Unsupported)?);
            }
            rows.insert(id, Row { binding, words });
        }
        Ok(rows)
    }
}

pub(super) fn recover(
    v: &VerificationPreview,
    f: VirFunctionId,
    spec: &Spec,
    b: &mut LogicBudget,
) -> Result<(super::super::Goal, Vec<Event>), E> {
    let mut sites = Vec::new();
    let base = source::walk(v, f, b, Some(&mut sites))?;
    let runtime = v.validated_unit().ok_or(E::Unsupported)?.runtime();
    let function = runtime
        .functions
        .iter()
        .find(|x| x.id == f)
        .ok_or(E::Unsupported)?;
    let blocks: BTreeMap<_, _> = function.blocks.iter().map(|x| (x.id, x)).collect();
    let layout = Layout::resolve(runtime.memory, &spec.slots)?;
    let cfg = v.verification().ok_or(E::Unsupported)?.functions()[&f].cfg();
    let mut claims: BTreeMap<_, _> = base.objectives.iter().map(|x| (x.site, &x.claim)).collect();
    let mut events = Vec::new();
    let mut originals = BTreeSet::new();
    for site in sites {
        charge(b, 1)?;
        let block = site.location.block().ok_or(E::Unsupported)?;
        let states = cfg.block(block).ok_or(E::Unsupported)?;
        let claim = claims.remove(&site);
        let (h, transition) = match site.location {
            VirLocation::Instruction { ordinal, .. } => {
                let n = ordinal as usize;
                let op = &blocks[&block].instructions[n].instruction;
                match *op {
                    VirInstruction::Allocate {
                        pointer_result,
                        element,
                        ..
                    } => {
                        if block != base.entry
                            || !events.is_empty()
                            || element != layout.element
                            || !originals.insert(Id::vir_allocation_site(pointer_result.id))
                        {
                            return Err(E::Unsupported);
                        }
                        continue;
                    }
                    VirInstruction::Initialize { .. } => {
                        if block != base.entry
                            || !events.is_empty()
                            || !matches!(claim,Some(Claim::Write(w)) if w.kind==WriteKind::Initialize && originals.contains(&w.permission.allocation))
                        {
                            return Err(E::Unsupported);
                        }
                        continue;
                    }
                    _ => (),
                }
                let retained = states.instruction_conditional_states();
                let before = if n == 0 {
                    states.entry_conditional_state()
                } else {
                    &retained[n - 1]
                };
                (source::one(before)?, Some((op, source::one(&retained[n])?)))
            }
            VirLocation::Terminator { .. } => (source::one(states.exit_conditional_state())?, None),
            _ => return Err(E::Unsupported),
        };
        let product = |h: &ResourceState, b: &mut LogicBudget| {
            direct_product(h, runtime.memory, layout.element, b)
        };
        let fp = product(h, b)?;
        if events.is_empty() && (originals.is_empty() || !originals.iter().eq(fp.owners.keys())) {
            return Err(E::Unsupported);
        }
        let before = layout.rows(h, &fp, b)?;
        let (effect, after) = if let Some((op, post)) = transition {
            let (id, range, effect) = match (op, claim) {
                (VirInstruction::Store { .. }, Some(Claim::Write(w))) => {
                    let id = w.permission.allocation;
                    let index = layout
                        .cells
                        .iter()
                        .position(|(r, a)| r.start() == w.offset && *a == w.access)
                        .ok_or(E::Schema)?;
                    if before.get(&id).map(|r| r.binding.permission) != Some(w.permission.ssa) {
                        return Err(E::Unsupported);
                    }
                    (
                        id,
                        Some(layout.cells[index].0),
                        Effect::Write {
                            id,
                            index,
                            word: w.word,
                        },
                    )
                }
                (
                    VirInstruction::Free {
                        pointer,
                        permission,
                    },
                    None,
                ) => {
                    let binding = PredicateBinding {
                        pointer: *pointer,
                        permission: *permission,
                    };
                    let id = *before
                        .iter()
                        .find(|(_, r)| r.binding == binding)
                        .ok_or(E::Unsupported)?
                        .0;
                    (id, None, Effect::Free(id))
                }
                _ => return Err(E::Unsupported),
            };
            let out = product(post, b)?;
            direct_step(&fp, &out, id, range, b)?;
            if let Some(&changed) = fp
                .owners
                .keys()
                .find(|&&x| x != id && h.allocation(x) != post.allocation(x))
            {
                return Err(E::Physical(algebra::Failure::Frame(changed)));
            }
            (effect, Some(layout.rows(post, &out, b)?))
        } else {
            let effect = match claim {
                Some(Claim::Branch { arms, .. }) => Effect::Branch(*arms),
                Some(Claim::Jump(to)) => Effect::Jump(*to),
                Some(Claim::Return {
                    loans,
                    attached,
                    payloads,
                    ..
                }) if loans.is_empty() && attached.is_empty() && payloads.is_empty() => {
                    Effect::Return
                }
                _ => return Err(E::Unsupported),
            };
            (effect, None)
        };
        events.push(Event {
            site,
            before,
            after,
            effect,
        });
    }
    if !claims.is_empty() || events.is_empty() {
        return Err(E::Unsupported);
    }
    Ok((base, events))
}

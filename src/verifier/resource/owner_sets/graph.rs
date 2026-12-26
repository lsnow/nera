//! Strong links on a changing finite set of independent owners. The heap
//! supplies the vertices and all edge fields; there is no caller-provided
//! edge inventory, incoming count or deletion certificate.
use super::cell::Cell;
use super::*;
use crate::VirFieldId;
use Place::{Independent, Set};
use access::{Member, Mode, Request};
mod index;
use index::Index;

/// Identity of one edge slot, even if many slots name the same vertex.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edge {
    pub source: Id,
    pub field: VirFieldId,
}

/// Additionally require that the load at `site` uses the current target of
/// the earlier link load `via`. This is not an authority to read that target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Follow {
    pub site: VirLocation,
    pub via: VirValueId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Observation {
    Published {
        nodes: BTreeSet<Id>,
        non_null: usize,
    },
    Redirected {
        edge: Edge,
        old: Option<Id>,
        new: Option<Id>,
    },
    Loaded {
        edge: Edge,
        target: Option<Id>,
        result: VirValueId,
    },
    Removed {
        vertex: Id,
        checked_cells: usize,
        outgoing: Vec<(Edge, Id)>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    pub observations: Vec<(VirLocation, Observation)>,
    pub partition: Report,
    pub logic_steps: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Schema,
    Budget,
    Partition(Error),
    Coverage(VirLocation),
    Follow(VirLocation),
    Unknown(VirLocation, Edge),
    Index(VirLocation),
    Target {
        site: VirLocation,
        edge: Edge,
        value: Address,
    },
    Incoming {
        site: VirLocation,
        target: Id,
        edge: Edge,
    },
    Frame(VirLocation, Id),
}
use Failure as F;
fn spend(budget: &mut LogicBudget, n: usize) -> Result<(), F> {
    budget.charge(n).map_err(|_| F::Budget)
}

// No optional field list: admitting an unexamined aggregate or a foreign
// pointer type could hide another source of live incoming edges.
type Cells = BTreeMap<u64, Cell>;
fn schema(
    m: &VirMemorySchema,
    element: VirMemoryAccess,
    budget: &mut LogicBudget,
) -> Result<Cells, F> {
    Cell::all(m, element, budget).map_err(|err| match err {
        Error::Budget => F::Budget,
        _ => F::Schema,
    })
}

// One local set. Revision 0 names the fresh, ungrouped allocation; each
// allocation joins exactly once and leaves only at its physical cleanup.
const GRAPH: u32 = 0;
struct Trace<'a> {
    memory: &'a VirMemorySchema,
    cells: Cells,
    bindings: BTreeMap<Id, PredicateBinding>,
    pending: BTreeSet<Id>,
    index: Index,
    follows: std::iter::Peekable<std::slice::Iter<'a, Follow>>,
    changes: Vec<Change>,
    requests: Vec<Request>,
    observations: Vec<(VirLocation, Observation)>,
}

/// Check a single straight-line lifetime with interleaved construction,
/// edits and removal. All direct self-pointer fields are strong. `follows`
/// adds use-site obligations in program order; it never selects which edges
/// to check. The returned account does not replace ordinary verification.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    follows: &[Follow],
    budget: &mut LogicBudget,
) -> Result<Checked, F> {
    let start = budget.remaining();
    let LocalTrace {
        memory,
        block,
        states,
        entry,
    } = LocalTrace::get(preview, function).ok_or(F::Unsupported)?;
    if !block.parameters.is_empty() {
        return Err(F::Unsupported);
    }
    spend(budget, states.len())?;
    spend(budget, follows.len())?;
    let element = block
        .instructions
        .iter()
        .find_map(|op| match op.instruction {
            I::Allocate { element, .. } => Some(element),
            _ => None,
        })
        .ok_or(F::Unsupported)?;
    let mut graph = Trace {
        memory,
        cells: schema(memory, element, budget)?,
        bindings: BTreeMap::new(),
        pending: BTreeSet::new(),
        index: Index::default(),
        follows: follows.iter().peekable(),
        changes: vec![],
        requests: vec![],
        observations: vec![],
    };
    let mut before = entry;
    let mut retiring = None;
    for (i, (op, after)) in block.instructions.iter().zip(states).enumerate() {
        let site = VirLocation::Instruction {
            function,
            block: block.id,
            ordinal: i as u64,
        };
        let op = &op.instruction;
        if retiring.is_some() && !matches!(op, I::Free { .. }) {
            return Err(F::Coverage(site));
        }
        match *op {
            I::Allocate {
                element: ty,
                pointer_result,
                permission_result,
                ..
            } => {
                if ty != element {
                    return Err(F::Schema);
                }
                let binding = PredicateBinding {
                    pointer: pointer_result.id,
                    permission: permission_result.id,
                };
                let id = Id::vir_allocation_site(binding.pointer);
                if graph.bindings.insert(id, binding).is_some() || !graph.pending.insert(id) {
                    return Err(F::Coverage(site));
                }
            }
            I::Initialize { pointer, .. } => {
                let (id, _) = location(before, pointer, site)?;
                if !graph.pending.contains(&id) {
                    return Err(F::Coverage(site));
                }
            }
            I::FieldAddress { .. } | I::RawAddress { .. } | I::Constant { .. } => {}
            _ => {
                graph.publish(before, site, budget)?;
                match *op {
                    I::Store { .. } | I::Write { .. } | I::Load { .. } => {
                        graph.access(site, op, before, after)?
                    }
                    I::PermissionMove { source, result } => {
                        let Some(AbstractValue::Permission(p)) = before.value(source) else {
                            return Err(F::Coverage(site));
                        };
                        let AbstractProvenance::Known(id) = p.provenance() else {
                            return Err(F::Coverage(site));
                        };
                        let binding = graph.bindings.get_mut(&id).ok_or(F::Coverage(site))?;
                        if binding.permission != source {
                            return Err(F::Coverage(site));
                        }
                        binding.permission = result.id;
                    }
                    I::ObjectDrop { pointer, .. } => {
                        let id = Id::vir_allocation_site(pointer);
                        graph.remove(site, before, id, budget)?;
                        retiring = Some((id, before));
                    }
                    I::Free { pointer, .. } => {
                        let id = Id::vir_allocation_site(pointer);
                        let frame = match retiring.take() {
                            Some((prior, frame)) if prior == id => frame,
                            Some(_) => return Err(F::Coverage(site)),
                            None => {
                                graph.remove(site, before, id, budget)?;
                                before
                            }
                        };
                        spend(budget, graph.bindings.len())?;
                        for (&other, binding) in &graph.bindings {
                            if frame.allocation(other) != after.allocation(other)
                                || frame.value(binding.pointer) != after.value(binding.pointer)
                                || frame.value(binding.permission)
                                    != after.value(binding.permission)
                            {
                                return Err(F::Frame(site, other));
                            }
                        }
                    }
                    I::Check { .. }
                    | I::PointerCompare { .. }
                    | I::Compare { .. }
                    | I::WordAdd { .. } => {}
                    _ => return Err(F::Unsupported),
                }
            }
        }
        before = after;
    }
    if !graph.bindings.is_empty() || retiring.is_some() {
        return Err(F::Unsupported);
    }
    if let Some(extra) = graph.follows.next() {
        return Err(F::Follow(extra.site));
    }
    // A private schedule is still only a proposal. Replay the entire program
    // path and all actual member accesses before publishing any result.
    let partition = access::check(
        preview,
        function,
        plan,
        &graph.changes,
        &graph.requests,
        budget,
    )
    .map_err(F::Partition)?;
    Ok(Checked {
        observations: graph.observations,
        partition,
        logic_steps: start - budget.remaining(),
    })
}

fn location(state: &ResourceState, pointer: VirValueId, site: VirLocation) -> Result<(Id, u64), F> {
    let Some(AbstractValue::Pointer(p)) = state.value(pointer) else {
        return Err(F::Coverage(site));
    };
    let Some(Address::Location(id, offset)) = address(*p) else {
        return Err(F::Coverage(site));
    };
    Ok((id, offset))
}

impl Trace<'_> {
    fn publish(
        &mut self,
        state: &ResourceState,
        site: VirLocation,
        budget: &mut LogicBudget,
    ) -> Result<(), F> {
        if self.pending.is_empty() {
            return Ok(());
        }
        let nodes = std::mem::take(&mut self.pending);
        let non_null = self
            .index
            .publish(state, site, &nodes, &self.cells, budget)?;
        let owners = nodes
            .iter()
            .map(|id| Claim {
                binding: self.bindings[id],
                revision: 0,
            })
            .collect();
        self.changes.push(Change {
            before: site,
            from: Independent,
            to: Set(GRAPH),
            owners,
        });
        self.observations
            .push((site, Observation::Published { nodes, non_null }));
        Ok(())
    }
    fn remove(
        &mut self,
        site: VirLocation,
        state: &ResourceState,
        id: Id,
        budget: &mut LogicBudget,
    ) -> Result<(), F> {
        let event = self.index.remove(state, site, id, &self.cells, budget)?;
        let binding = self.bindings.remove(&id).ok_or(F::Coverage(site))?;
        self.changes.push(Change {
            before: site,
            from: Set(GRAPH),
            to: Independent,
            owners: vec![Claim {
                binding,
                revision: 1,
            }],
        });
        self.observations.push((site, event));
        Ok(())
    }
    fn access(
        &mut self,
        site: VirLocation,
        op: &I,
        before: &ResourceState,
        after: &ResourceState,
    ) -> Result<(), F> {
        let (pointer, access, load) = match *op {
            I::Load {
                pointer,
                access,
                result,
                ..
            } => (pointer, access, Some(result.id)),
            I::Store {
                pointer, access, ..
            }
            | I::Write {
                pointer, access, ..
            } => (pointer, access, None),
            _ => return Err(F::Unsupported),
        };
        let (source, offset) = location(before, pointer, site)?;
        let binding = *self.bindings.get(&source).ok_or(F::Coverage(site))?;
        let range = ByteRange::from_start_and_length(
            offset,
            self.memory
                .object_shape(access)
                .map_err(|_| F::Schema)?
                .size_bytes(),
        )
        .map_err(|_| F::Schema)?;
        let via = self.follows.next_if(|f| f.site == site).map(|f| f.via);
        if via.is_some() && load.is_none() {
            return Err(F::Follow(site));
        }
        let mode = if load.is_some() {
            Mode::Read
        } else {
            Mode::Write
        };
        self.requests.push(Request {
            site,
            member: Member {
                set: GRAPH,
                claim: Claim {
                    binding,
                    revision: 1,
                },
            },
            range,
            mode,
            via,
        });
        let Some(&cell) = self.cells.get(&offset) else {
            if !matches!(
                self.memory.kind(access.ty),
                Some(VirMemoryTypeKind::Integer(_) | VirMemoryTypeKind::Bool)
            ) || self
                .cells
                .range(..range.end())
                .next_back()
                .is_some_and(|(_, c)| c.range.overlaps(range))
            {
                return Err(F::Schema);
            }
            return Ok(());
        };
        if cell.range != range || cell.access != access {
            return Err(F::Schema);
        }
        let edge = Edge {
            source,
            field: cell.field,
        };
        let value = cell
            .contents(before, source)
            .ok_or(F::Unknown(site, edge))?;
        let old = self.index.target(site, edge, value)?;
        let event = if let Some(result) = load {
            let Some(AbstractValue::Pointer(p)) = after.value(result) else {
                return Err(F::Unknown(site, edge));
            };
            if address(*p) != Some(value) {
                return Err(F::Unknown(site, edge));
            }
            Observation::Loaded {
                edge,
                target: old,
                result,
            }
        } else {
            let (id, at, previous, current) =
                link(self.memory, op, before, after).ok_or(F::Unknown(site, edge))?;
            if id != source || at != offset || previous != Some(value) {
                return Err(F::Unknown(site, edge));
            }
            let new = self.index.target(site, edge, current)?;
            self.index.redirect(site, edge, old, new)?;
            Observation::Redirected { edge, old, new }
        };
        self.observations.push((site, event));
        Ok(())
    }
}

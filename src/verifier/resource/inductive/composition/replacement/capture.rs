//! A cut is an actual PermissionMove, never a supplied heap or a source span.
use super::*;
use crate::{VirBasicBlock, VirIntegerType};

#[derive(Clone, Copy)]
struct Field {
    bytes: ByteRange,
    access: VirMemoryAccess,
}
impl Field {
    fn word(self, a: &AbstractAllocation) -> Result<u64> {
        let Some(AbstractValue::U64(v)) = a.scalar_content(self.bytes, self.access) else {
            return Err(F::Schema);
        };
        v.exact_value().ok_or(F::Schema)
    }
    fn target(self, a: &AbstractAllocation) -> Result<Option<Id>> {
        let p = a
            .address_content(self.bytes, self.access)
            .ok_or(F::Schema)?;
        if p.is_exact_null() {
            return Ok(None);
        }
        let AbstractProvenance::Known(id) = p.provenance() else {
            return Err(F::Authority);
        };
        if p.offset_bytes().exact_value() != Some(0) {
            return Err(F::Authority);
        }
        Ok(Some(id))
    }
}
struct Schema {
    down: [Field; 2],
    positions: [u32; 2],
    back: Field,
    key: Field,
    height: Field,
}
impl Schema {
    fn new(node: &Node, cols: Columns) -> Option<Self> {
        let m = &node.memory;
        let element = node.pointer.memory_access()?;
        let VirMemoryTypeKind::Struct { fields } = m.kind(element.ty)? else {
            return None;
        };
        let field = |id| {
            let ty = m.field(id)?.ty;
            let access = m.access(ty)?;
            let offset = m
                .layout(element.layout)?
                .fields
                .iter()
                .find(|f| f.field == id)?
                .offset_bytes;
            let bytes =
                ByteRange::from_start_and_length(offset, m.object_shape(access).ok()?.size_bytes())
                    .ok()?;
            Some(Field { bytes, access })
        };
        let word = |id| {
            let f = field(id)?;
            (fields.contains(&id)
                && matches!(
                    m.kind(f.access.ty)?,
                    VirMemoryTypeKind::Integer(VirIntegerType::U64)
                ))
            .then_some(f)
        };
        let link = |index: u32| {
            let f = field(*fields.get(index as usize)?)?;
            let VirMemoryTypeKind::Pointer {
                kind: crate::VirPointerKind::Raw,
                pointee,
                ..
            } = m.kind(f.access.ty)?
            else {
                return None;
            };
            (*pointee == element.ty).then_some(f)
        };
        let [l, r] = node.children.as_slice() else {
            return None;
        };
        let d = &node.declaration.body;
        let [rel] = d.step.relations.as_slice() else {
            return None;
        };
        use InductiveTerm::{Field as Read, Parameter};
        let parent = match (&rel.left, &rel.right) {
            (Read { root: 0, field }, Parameter(2)) | (Parameter(2), Read { root: 0, field })
                if rel.equal =>
            {
                *field
            }
            _ => return None,
        };
        if d.parameters.len() != 3
            || !d
                .step
                .children
                .iter()
                .all(|c| matches!(c.as_slice(), [_, Parameter(1), Parameter(0)]))
            || [l.field, r.field].contains(&parent)
            || cols.key == cols.height
        {
            return None;
        }
        Some(Self {
            down: [link(l.field)?, link(r.field)?],
            positions: [l.field, r.field],
            back: link(parent)?,
            key: word(cols.key)?,
            height: word(cols.height)?,
        })
    }
}

fn collect(
    id: Id,
    parent: Option<Id>,
    rows: &BTreeMap<Id, Row>,
    seen: &mut BTreeSet<Id>,
    order: &mut Vec<Id>,
) -> Result<Concrete<Id>> {
    if !seen.insert(id) {
        return Err(F::Identity);
    }
    let row = rows.get(&id).ok_or(F::Identity)?;
    if row.parent != parent {
        return Err(F::Parent(id));
    }
    let descend = |child: Option<Id>, seen: &mut BTreeSet<Id>, order: &mut Vec<Id>| {
        child.map_or(Ok(Tip(())), |x| collect(x, Some(id), rows, seen, order))
    };
    let left = descend(row.children[0], seen, order)?;
    order.push(id);
    let right = descend(row.children[1], seen, order)?;
    Ok(Concrete::fork(id, left, right))
}

fn snapshot(
    s: &ResourceState,
    carrier: VirValueId,
    layout: &Schema,
    b: &mut LogicBudget,
) -> Result<Cut> {
    factory::check_packed(s, b).map_err(|e| {
        if e == E::Budget {
            F::Budget
        } else {
            F::Authority
        }
    })?;
    let nodes = &s.predicates.compositions;
    b.charge(1 + nodes.len() * 6)?;
    if !s.predicates.inductive.is_empty()
        || nodes.len() != s.allocations().len()
        || nodes.len() > crate::predicate_logic::MAX_EXPRESSION_NODES
    {
        return Err(F::Boundary);
    }
    let mut root = None;
    let mut independent = None;
    let mut rows = BTreeMap::new();
    for n in nodes.values() {
        let id = n.allocation;
        let a = s.allocation(id).ok_or(F::Identity)?;
        let binding = n.binding.ok_or(F::Authority)?;
        if id != Id::vir_allocation_site(binding.pointer) {
            return Err(F::Identity);
        }
        let [l, r] = n.children.as_slice() else {
            return Err(F::Schema);
        };
        let target = |edge: &Edge, field: Field| {
            let actual = field.target(a)?;
            if actual != edge.target.map(|(h, _)| nodes[&h].allocation) {
                return Err(F::Identity);
            }
            Ok(actual)
        };
        let children = [target(l, layout.down[0])?, target(r, layout.down[1])?];
        if n.whole_root() {
            if binding.permission == carrier {
                if root.replace(id).is_some() {
                    return Err(F::Identity);
                }
            } else if children != [None, None] || independent.replace(id).is_some() {
                return Err(F::Boundary);
            }
        }
        let row = Row {
            generation: n.id,
            children,
            parent: layout.back.target(a)?,
            height: layout.height.word(a)?,
            key: layout.key.word(a)?,
        };
        if rows.insert(id, row).is_some() {
            return Err(F::Identity);
        }
    }
    let root = root.ok_or(F::Boundary)?;
    let mut seen = BTreeSet::new();
    let mut order = vec![];
    let tree = collect(root, None, &rows, &mut seen, &mut order)?;
    if let Some(x) = independent
        && (rows[&x].parent.is_some() || !seen.insert(x))
    {
        return Err(F::Parent(x));
    }
    if seen.len() != rows.len() {
        return Err(F::Identity);
    }
    Ok(Cut {
        root,
        tree,
        independent,
        rows,
        order,
    })
}

/// A slot is identified by its original pair, field and BOTH generations.
/// In particular the same raw edge may still require actual transport.
type Slot = (Id, InductiveInstanceId, u32, Id, InductiveInstanceId);
impl Cut {
    fn slots(&self, positions: [u32; 2]) -> BTreeSet<Slot> {
        let mut set = BTreeSet::new();
        for (&id, n) in &self.rows {
            for (field, child) in positions.into_iter().zip(n.children) {
                if let Some(x) = child {
                    set.insert((id, n.generation, field, x, self.rows[&x].generation));
                }
            }
        }
        set
    }
}

/// Every changed cell is written once. Replay has already checked actual
/// operands and permissions. This checks the history, including frame writes
/// later undone, rather than inferring a footprint from the final heap alone.
struct Trace<'a> {
    preview: &'a VerificationPreview,
    function: VirFunctionId,
    block: &'a VirBasicBlock,
    states: &'a [ResourceState],
    layout: Schema,
    plan: &'a Plan,
}
impl Trace<'_> {
    fn carriers(
        &self,
        from: usize,
        to: usize,
        old: &Cut,
        new: &Cut,
        b: &mut LogicBudget,
    ) -> Result<[usize; 2]> {
        use resource_steps::{Direction, Instance, Rule};
        b.charge(old.rows.len() + new.rows.len() + self.plan.steps.len())?;
        let left = old.slots(self.layout.positions);
        let right = new.slots(self.layout.positions);
        let mut take = &left - &right;
        let mut put = &right - &left;
        let counts = [take.len(), put.len()];
        // Only after full resource_steps replay: the proposal itself is
        // not evidence of any slot, instruction or generation.
        for step in &self.plan.steps {
            let Rule::Transport {
                direction,
                field: Some(field),
                parent,
                child,
                instance:
                    Instance::Concrete {
                        parent: p,
                        child: c,
                    },
            } = step.rule
            else {
                continue;
            };
            let VirLocation::Instruction { ordinal, .. } = step.site.location else {
                return Err(F::Boundary);
            };
            let i = ordinal as usize;
            if i <= from || i >= to {
                continue;
            }
            let due = match direction {
                Direction::Attach => &mut put,
                Direction::Detach { .. } => &mut take,
            };
            if !due.remove(&(parent.allocation, p, field, child.allocation, c)) {
                return Err(F::Transport(i));
            }
        }
        if !take.is_empty() || !put.is_empty() {
            return Err(F::Transport(to));
        }
        Ok(counts)
    }
    fn transition(
        &self,
        from: usize,
        to: usize,
        old: &Cut,
        new: &Cut,
        b: &mut LogicBudget,
    ) -> Result<usize> {
        b.charge(to - from + old.rows.len() * 4)?;
        if old.rows.keys().ne(new.rows.keys()) {
            return Err(F::Identity);
        }
        let mut due = BTreeMap::new();
        let mut opened = BTreeSet::new();
        for (&id, l) in &old.rows {
            let r = &new.rows[&id];
            if l.key != r.key {
                return Err(F::Frame(id));
            }
            let mut changed = false;
            for (field, diff) in [
                (self.layout.down[0], l.children[0] != r.children[0]),
                (self.layout.down[1], l.children[1] != r.children[1]),
                (self.layout.back, l.parent != r.parent),
                (self.layout.height, l.height != r.height),
            ] {
                if diff {
                    changed = true;
                    due.insert((id, field.bytes.start()), field.access);
                }
            }
            if !changed && self.states[from].allocation(id) != self.states[to].allocation(id) {
                return Err(F::Frame(id));
            }
            if changed && l.generation >= r.generation {
                return Err(F::Frame(id));
            }
            if changed {
                let mut current = Some(id);
                while let Some(x) = current {
                    if !opened.insert(x) {
                        break;
                    }
                    current = old.rows[&x].parent;
                }
            }
        }
        // Only the write frontier and its old ancestors may be reopened.
        for (&id, row) in &old.rows {
            if !opened.contains(&id) && row.generation != new.rows[&id].generation {
                return Err(F::Frame(id));
            }
        }
        let count = due.len();
        for i in from + 1..to {
            let before = &self.states[i - 1];
            match self.block.instructions[i].instruction {
                I::Store {
                    pointer, access, ..
                }
                | I::Write {
                    pointer, access, ..
                } => {
                    let Some(AbstractValue::Pointer(p)) = before.value(pointer) else {
                        return Err(F::Write(i));
                    };
                    let AbstractProvenance::Known(id) = p.provenance() else {
                        return Err(F::Write(i));
                    };
                    let offset = p.offset_bytes().exact_value().ok_or(F::Write(i))?;
                    if due.remove(&(id, offset)) != Some(access) {
                        return Err(F::Write(i));
                    }
                }
                I::WordAdd { .. } => {
                    let site = VirLocation::Instruction {
                        function: self.function,
                        block: self.block.id,
                        ordinal: i as u64,
                    };
                    arithmetic::addition(self.preview, site, b).map_err(|e| {
                        if e == LogicError::Budget {
                            F::Budget
                        } else {
                            F::Arithmetic(i)
                        }
                    })?;
                }
                I::PermissionAttachAt { .. }
                | I::PermissionDetachAt { .. }
                | I::FieldAddress { .. }
                | I::Load { .. }
                | I::Constant { .. }
                | I::RawAddress { .. }
                | I::PointerCompare { .. }
                | I::Compare { .. }
                | I::Check { .. } => {}
                _ => return Err(F::Unsupported),
            }
        }
        if !due.is_empty() {
            return Err(F::Write(to));
        }
        Ok(count)
    }
}

pub fn observe(
    v: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    columns: Columns,
    b: &mut LogicBudget,
) -> Result<History> {
    let start = b.remaining();
    let replay = resource_steps::replay(v, function, plan, b).map_err(|e| {
        if e == ReplayError::Budget {
            F::Budget
        } else {
            F::Replay(e)
        }
    })?;
    let runtime = v.validated_unit().ok_or(F::Unsupported)?.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(F::Unsupported)?;
    let [block] = f.blocks.as_slice() else {
        return Err(F::Unsupported);
    };
    let cfg = v.verification().ok_or(F::Unsupported)?.functions()[&function].cfg();
    let states = cfg
        .block(block.id)
        .ok_or(F::Unsupported)?
        .instruction_states()
        .map_err(|_| F::Unsupported)?;
    b.charge(block.instructions.len())?;
    let moves = block
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| match op.instruction {
            I::PermissionMove { result, .. } => Some((i, result.id)),
            _ => None,
        })
        .collect::<Vec<_>>();
    if moves.len() < 2 || states.len() != block.instructions.len() {
        return Err(F::Boundary);
    }
    let first = states[moves[0].0]
        .predicates
        .compositions
        .values()
        .next()
        .ok_or(F::Boundary)?;
    let layout = Schema::new(first, columns).ok_or(F::Schema)?;
    let trace = Trace {
        preview: v,
        function,
        block,
        states,
        layout,
        plan,
    };
    let mut cuts = vec![];
    let mut transports = vec![];
    let mut writes = vec![];
    for &(i, carrier) in &moves {
        let state = &states[i];
        if state
            .predicates
            .compositions
            .values()
            .any(|n| n.declaration != first.declaration || n.memory != first.memory)
        {
            return Err(F::Schema);
        }
        let cut = snapshot(state, carrier, &trace.layout, b)?;
        if let Some(prev) = cuts.last() {
            let from = moves[cuts.len() - 1].0;
            writes.push(trace.transition(from, i, prev, &cut, b)?);
            transports.push(trace.carriers(from, i, prev, &cut, b)?);
        }
        cuts.push(cut);
    }
    Ok(History {
        cuts,
        writes,
        transports,
        replay,
        cost: start - b.remaining(),
    })
}

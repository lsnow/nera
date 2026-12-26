//! A two-root frame rule. Only the two tested positions are partitioned.
//! Every other position, including all children of the transported root,
//! remains universally quantified: no instruction can observe those cells.
use super::*;
mod caller;
#[cfg(test)]
mod tests;
use crate::verifier::summary::GraftSummary;
use crate::{
    ResolvedVirUnit, VirBlockId, VirConstant, VirFunction, VirIntegerPredicate as C,
    VirTerminator as T,
};
pub(in crate::verifier) use caller::apply;
type Id = AbstractAllocationId;
type Cell = (ByteRange, VirMemoryAccess);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Root(usize),
    Owner(usize),
    Null,
    Cell(usize, u32),
    Link(usize),
    Test(usize, bool),
    Scalar,
    Other,
}

// Check the exact path of the guarded reads, detach, disconnection, parent
// change and reattachment. The regular CFG separately proves every memory
// operation, SSA permission move and aggregate transfer on this path.
fn route(
    f: &VirFunction,
    proof: &GraftSummary,
    mask: usize,
    fields: &[crate::VirFieldId],
    budget: &mut LogicBudget,
) -> Option<Vec<VirBlockId>> {
    use Term::*;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    let mut b = *blocks.get(&f.entry)?;
    let start = [Root(0), Owner(0), Root(1), Owner(1), Other, Other];
    let mut terms = b
        .parameters
        .iter()
        .zip(start)
        .map(|(v, t)| (v.id, t))
        .collect::<BTreeMap<_, _>>();
    let mut path = vec![];
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Stage {
        Closed,
        Taken,
        Disconnected,
        Independent,
        Reparented,
        Linked,
        Packed,
    }
    use Stage::*;
    let mut stage = Closed;
    let mut loaded = [false; 2];
    let mut tested = [false; 2];
    let [from, to] = proof.positions;
    let back = proof.parent;
    loop {
        budget
            .charge(b.instructions.len() + b.parameters.len() + 1)
            .ok()?;
        if path.contains(&b.id) {
            return None;
        }
        path.push(b.id);
        for op in &b.instructions {
            let get = |v: &VirValueId| terms.get(v).copied();
            let (out, t) = match &op.instruction {
                I::Constant {
                    result,
                    value: VirConstant::NullPointer(_),
                } => (*result, Null),
                I::Constant {
                    result,
                    value: VirConstant::Bool(_) | VirConstant::U64(_),
                } => (*result, Scalar),
                I::RawAddress {
                    result,
                    base,
                    source_permission,
                    ..
                } if get(base) == Some(Root(1)) && get(source_permission) == Some(Owner(1)) => {
                    (*result, Root(1))
                }
                I::FieldAddress {
                    result,
                    base,
                    field,
                    ..
                } => {
                    let i = match get(base)? {
                        Root(i) => i,
                        Link(0) => 2,
                        Other => {
                            terms.insert(result.id, Other);
                            continue;
                        }
                        _ => return None,
                    };
                    (
                        *result,
                        Cell(i, fields.iter().position(|v| v == field)? as u32),
                    )
                }
                I::Load {
                    result,
                    pointer,
                    permission,
                    ..
                } => {
                    let Cell(i, field) = get(pointer)? else {
                        return None;
                    };
                    if stage != Closed
                        || proof.positions.get(i) != Some(&field)
                        || loaded[i]
                        || get(permission) != Some(Owner(i))
                    {
                        return None;
                    }
                    loaded[i] = true;
                    (*result, Link(i))
                }
                I::PointerCompare {
                    result,
                    left,
                    right,
                    predicate,
                } => {
                    let i = match (get(left)?, get(right)?) {
                        (Link(i), Null) | (Null, Link(i)) => i,
                        _ => return None,
                    };
                    let nonempty = match predicate {
                        C::Equal => false,
                        C::NotEqual => true,
                        _ => return None,
                    };
                    (*result, Test(i, nonempty))
                }
                I::PermissionDetachAt {
                    parent,
                    field,
                    pointer,
                    result,
                } if stage == Closed
                    && mask == 1
                    && tested == [true, true]
                    && *field == from
                    && get(parent) == Some(Owner(0))
                    && get(pointer) == Some(Link(0)) =>
                {
                    stage = Taken;
                    (*result, Owner(2))
                }
                I::Write {
                    pointer,
                    permission,
                    value,
                    ..
                } => {
                    stage = match (stage, get(pointer)?, get(permission)?, get(value)?) {
                        (Taken, Cell(0, f), Owner(0), Null) if f == from => Disconnected,
                        (Disconnected, Cell(2, f), Owner(2), Null) if f == back => Independent,
                        (Independent, Cell(2, f), Owner(2), Root(1)) if f == back => Reparented,
                        (Reparented, Cell(1, f), Owner(1), Link(0)) if f == to => Linked,
                        _ => return None,
                    };
                    continue;
                }
                I::PermissionAttachAt {
                    parent,
                    field,
                    child,
                } if stage == Linked
                    && *field == to
                    && get(parent) == Some(Owner(1))
                    && get(child) == Some(Owner(2)) =>
                {
                    stage = Packed;
                    continue;
                }
                I::PermissionMove { result, source }
                    if matches!(get(source), Some(Owner(0 | 1))) =>
                {
                    (*result, get(source)?)
                }
                I::LocalStorage {
                    pointer_result,
                    permission_result,
                    ..
                } => {
                    terms.insert(pointer_result.id, Other);
                    (*permission_result, Other)
                }
                I::ResourceInitialize {
                    destination,
                    destination_permission,
                    value,
                    value_permission,
                    ..
                } if get(destination) == Some(Other)
                    && get(destination_permission) == Some(Other)
                    && matches!((get(value),get(value_permission)),(Some(Root(i)),Some(Owner(j))) if i==j) =>
                {
                    continue;
                }
                I::ObjectTransfer {
                    destination,
                    source,
                    destination_permission,
                    source_permission,
                    ..
                } if [
                    destination,
                    source,
                    destination_permission,
                    source_permission,
                ]
                .iter()
                .all(|id| get(id) == Some(Other)) =>
                {
                    continue;
                }
                _ => return None,
            };
            terms.insert(out.id, t);
        }
        let edge = match &b.terminator.terminator {
            T::Jump { target } => target,
            T::Branch {
                condition,
                then_target,
                else_target,
            } if stage == Closed && then_target.block != else_target.block => {
                let Test(i, nonempty) = *terms.get(condition)? else {
                    return None;
                };
                if tested[i] {
                    return None;
                }
                tested[i] = true;
                if ((mask & (1 << i)) != 0) == nonempty {
                    then_target
                } else {
                    else_target
                }
            }
            T::Return { .. } if stage == if mask == 1 { Packed } else { Closed } => {
                return Some(path);
            }
            _ => return None,
        };
        b = *blocks.get(&edge.block)?;
        terms = edge
            .arguments
            .iter()
            .zip(&b.parameters)
            .map(|(v, p)| Some((p.id, *terms.get(v)?)))
            .collect::<Option<_>>()?;
    }
}

pub(in crate::verifier) struct Path {
    pub blocks: Vec<VirBlockId>,
    pub state: ResourceState,
    roots: [(AbstractPointer, AbstractPermission); 3],
    children: [Option<(AbstractPointer, AbstractPermission)>; 2],
    cells: [Cell; 3],
    keys: [ResourcePayloadKey; 2],
    pending: bool,
    moved: bool,
}

pub(in crate::verifier) fn paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    limit: usize,
) -> Option<(GraftSummary, Vec<Path>)> {
    let vir = unit.as_unit();
    let memory = &vir.memory;
    let predicate = crate::vir::inductive_interface::position_transfer(vir, f)?;
    let [decl] = vir.specs.predicates() else {
        return None;
    };
    let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
        return None;
    };
    let mut budget = LogicBudget::default();
    let positions = body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(memory),
            &mut budget,
            false,
        )
        .ok()?;
    use InductiveTerm::{Field, Parameter};
    let [rel] = body.step.relations.as_slice() else {
        return None;
    };
    let parent = match (&rel.left, &rel.right) {
        (Field { root: 0, field }, Parameter(2)) | (Parameter(2), Field { root: 0, field })
            if rel.equal =>
        {
            *field
        }
        _ => return None,
    };
    let access = positions.first()?.pointee;
    if limit < 4
        || positions[0].root != 0
        || positions[0].endpoint != Parameter(1)
        || body.parameters.len() != 3
        || body
            .parameters
            .iter()
            .any(|p| p.ty != crate::predicate_logic::LogicType::Address(access))
        || !body.base.relations.is_empty()
        || !body.base.constraints.is_empty()
        || !body.base.witnesses.is_empty()
        || !body.step.constraints.is_empty()
        || !body.step.witnesses.iter().all(|w| {
            matches!(w.default, Some(Field { root: 0, field }) if positions.iter().any(|p| p.child_field == field))
        })
        || positions.iter().any(|p| p.child_field == parent)
        || !body
            .step
            .children
            .iter()
            .all(|args| matches!(args.as_slice(), [_, Parameter(1), Parameter(0)]))
        || entry.allocations.len() != 3
        || !entry.loans.is_empty()
        || entry.predicate_instance_count() != 0
        || !vir.specs.trust_entries().is_empty()
        || !vir.specs.proves().is_empty()
        || !vir.specs.helper_applications.is_empty()
    {
        return None;
    }
    let mut from = None;
    let mut to = None;
    for op in f.blocks.iter().flat_map(|b| &b.instructions) {
        match op.instruction {
            I::PermissionDetachAt { field, .. } if from.is_none() => from = Some(field),
            I::PermissionAttachAt { field, .. } if to.is_none() => to = Some(field),
            I::PermissionDetachAt { .. } | I::PermissionAttachAt { .. } => return None,
            _ => {}
        }
    }
    let pair = [from?, to?];
    if !pair
        .iter()
        .all(|field| positions.iter().any(|p| p.child_field == *field))
    {
        return None;
    }
    let VirMemoryTypeKind::Struct { fields } = memory.kind(access.ty)? else {
        return None;
    };
    let cell = |index: u32| {
        let id = *fields.get(index as usize)?;
        let offset = memory
            .layout(access.layout)?
            .fields
            .iter()
            .find(|f| f.field == id)?
            .offset_bytes;
        let ty = memory.ty(memory.field(id)?.ty)?;
        Some((
            ByteRange::from_start_and_length(offset, memory.layout(ty.layout)?.size_bytes).ok()?,
            VirMemoryAccess::new(ty.id, ty.layout),
        ))
    };
    let cells = [cell(pair[0])?, cell(pair[1])?, cell(parent)?];
    let parameters = &f.blocks.iter().find(|b| b.id == f.entry)?.parameters;
    let arg = |i: usize| {
        let AbstractValue::Pointer(p) = *entry.value(parameters[i].id)? else {
            return None;
        };
        let AbstractValue::Permission(q) = *entry.value(parameters[i + 1].id)? else {
            return None;
        };
        Some((p, q))
    };
    let roots = [arg(0)?, arg(2)?, arg(4)?];
    let shape = memory.object_shape(roots[2].0.memory_access()?).ok()?;
    let keys: [_; 2] = shape
        .resource_leaves()
        .iter()
        .map(|leaf| ResourcePayloadKey::new(leaf.bytes().start_bytes(), leaf.access()))
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    let mut proof = GraftSummary {
        predicate,
        positions: pair,
        parent,
        cells,
        keys,
        exits: vec![],
    };
    let mut paths = vec![];
    for mask in 0..4 {
        let blocks = route(f, &proof, mask, fields, &mut budget)?;
        proof.exits.push(*blocks.last()?);
        let mut state = entry.clone();
        let mut children = [None; 2];
        for i in 0..2 {
            let (root, token) = roots[i];
            let id = check_node_owner(
                &state,
                memory,
                access,
                root,
                token,
                PermissionAvailability::Available,
            )
            .ok()?;
            let prototype = entry.allocation(id)?;
            if !prototype.object_state().resource_payloads().is_empty() {
                return None;
            }
            let child = if mask & (1 << i) != 0 {
                let child_id = Id::External(u32::MAX - i as u32);
                let prov = AbstractProvenance::Known(child_id);
                let p = AbstractPointer::new(prov, U64Interval::exact(0), prototype.alignment())
                    .with_memory_access(Some(access));
                let q = AbstractPermission::new(
                    prov,
                    token.range(),
                    token.access(),
                    token.free_capability(),
                );
                state.define_allocation(child_id, prototype.clone()).ok()?;
                check_node_owner(
                    &state,
                    memory,
                    access,
                    p,
                    q,
                    PermissionAvailability::Available,
                )
                .ok()?;
                state
                    .allocation_mut(child_id)?
                    .record_address_content(cells[2].0, cells[2].1, root);
                children[i] = Some((p, q));
                p
            } else {
                AbstractPointer::null()
            };
            let a = state.allocation_mut(id)?;
            a.record_address_content(cells[i].0, cells[i].1, child);
            if a.address_content(cells[i].0, cells[i].1) != Some(child) {
                return None;
            }
        }
        paths.push(Path {
            blocks,
            state,
            roots,
            children,
            cells,
            keys,
            pending: false,
            moved: false,
        });
    }
    Some((proof, paths))
}

impl Path {
    pub fn transport(&mut self, op: &I) -> Option<()> {
        let (p, q) = self.children[0]?;
        if self.children[1].is_some() || self.moved {
            return None;
        }
        match *op {
            I::PermissionDetachAt {
                result,
                parent,
                pointer,
                ..
            } if !self.pending
                && self.state.value(parent)
                    == Some(&AbstractValue::Permission(self.roots[0].1))
                && self.state.value(pointer) == Some(&AbstractValue::Pointer(p)) =>
            {
                self.state
                    .define_value(result.id, AbstractValue::Permission(q))
                    .ok()?;
                self.pending = true;
            }
            I::PermissionAttachAt { parent, child, .. }
                if self.pending
                    && self.state.value(parent)
                        == Some(&AbstractValue::Permission(self.roots[1].1))
                    && self.state.value(child) == Some(&AbstractValue::Permission(q)) =>
            {
                *self.state.value_mut(child)? = AbstractValue::Permission(
                    q.with_availability(PermissionAvailability::Consumed),
                );
                self.pending = false;
                self.moved = true;
            }
            _ => return None,
        }
        Some(())
    }
    pub fn export(&self, values: &[VirValueId]) -> Option<BTreeSet<Id>> {
        let [v] = values else { return None };
        let (out, token) = self.roots[2];
        let allocation = |p: AbstractPointer| match p.provenance() {
            AbstractProvenance::Known(id) => Some(id),
            _ => None,
        };
        if self.pending
            || self.moved != (self.children[0].is_some() && self.children[1].is_none())
            || self.state.value(*v) != Some(&AbstractValue::Permission(token))
        {
            return None;
        }
        let buffer = self.state.allocation(allocation(out)?)?;
        let mut attached = BTreeSet::new();
        for i in 0..2 {
            let (p, q) = self.roots[i];
            if buffer.resource_payload(self.keys[i])
                != MovePathState::available(TypedResourcePayload::new(p, q))
            {
                return None;
            }
            let cell = self.cells[i];
            let child = if self.moved {
                self.children[1 - i]
            } else {
                self.children[i]
            };
            let expected = child.map_or(AbstractPointer::null(), |c| c.0);
            if self
                .state
                .allocation(allocation(p)?)?
                .address_content(cell.0, cell.1)
                != Some(expected)
            {
                return None;
            }
            if let Some((child, _)) = child {
                let id = allocation(child)?;
                let (bytes, access) = self.cells[2];
                if !attached.insert(id)
                    || self.state.allocation(id)?.address_content(bytes, access) != Some(p)
                {
                    return None;
                }
            }
        }
        Some(attached)
    }
}

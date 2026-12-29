//! A two-root frame rule. Only the two tested positions are partitioned.
//! Every other position, including all children of the transported root,
//! remains universally quantified: no instruction can observe those cells.
use super::*;
mod caller;
mod frontier;
mod observe;
mod replace;
pub(in crate::verifier) use frontier::Frontier;
use frontier::{At, Event};
pub(in crate::verifier) use observe::Trace;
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

// Resolve logical owners and result storage independently of the physical
// slot numbers. The existing position_transfer gate still restricts the ABI.
fn bindings(abi: &crate::VirAbiSignature, args: &[VirValueId]) -> Option<[PredicateBinding; 3]> {
    let [a, b] = abi.parameters() else {
        return None;
    };
    let [out] = abi.results() else { return None };
    let pair = |v: &crate::VirAbiBinding| {
        let &[p, q] = v.parameter_slots() else {
            return None;
        };
        Some(PredicateBinding {
            pointer: *args.get(p as usize)?,
            permission: *args.get(q as usize)?,
        })
    };
    (args.len() == abi.physical().parameters.len()).then_some([pair(a)?, pair(b)?, pair(out)?])
}

// Follow actual guarded reads and permission SSA before deciding which
// positions changed. Transport instructions cannot supply the read fields.
fn route(
    f: &VirFunction,
    inputs: &[PredicateBinding; 3],
    occupied: [bool; 2],
    fields: &[crate::VirFieldId],
    budget: &mut LogicBudget,
) -> Option<(Vec<VirBlockId>, Vec<At>)> {
    use Term::*;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    let mut b = *blocks.get(&f.entry)?;
    let mut terms = BTreeMap::new();
    for (i, v) in inputs.iter().enumerate() {
        terms.insert(v.pointer, if i < occupied.len() { Root(i) } else { Other });
        terms.insert(
            v.permission,
            if i < occupied.len() { Owner(i) } else { Other },
        );
    }
    let mut path = vec![];
    let mut events = vec![];
    let mut opened = None;
    let mut loaded = [false; 2];
    let mut tested = [false; 2];
    loop {
        budget
            .charge(b.instructions.len() + b.parameters.len() + 1)
            .ok()?;
        if path.contains(&b.id) {
            return None;
        }
        path.push(b.id);
        for (index, op) in b.instructions.iter().enumerate() {
            let mut record = |event| {
                events.push(At {
                    block: b.id,
                    index,
                    event,
                })
            };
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
                } => {
                    let Root(i) = get(base)? else { return None };
                    if get(source_permission) != Some(Owner(i)) {
                        return None;
                    }
                    (*result, Root(i))
                }
                I::FieldAddress {
                    result,
                    base,
                    field,
                    ..
                } => {
                    let i = match get(base)? {
                        Root(i) => i,
                        Link(i) if opened == Some(i) => occupied.len(),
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
                    if opened.is_some() || *loaded.get(i)? || get(permission) != Some(Owner(i)) {
                        return None;
                    }
                    loaded[i] = true;
                    record(Event::Read(i, field));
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
                } if opened.is_none() && tested == [true, true] => {
                    let Owner(i) = get(parent)? else { return None };
                    if get(pointer) != Some(Link(i)) || !*occupied.get(i)? {
                        return None;
                    }
                    record(Event::Take(i, *field));
                    opened = Some(i);
                    (*result, Owner(occupied.len()))
                }
                I::Write {
                    pointer,
                    permission,
                    value,
                    ..
                } => {
                    let Cell(i, field) = get(pointer)? else {
                        return None;
                    };
                    let address = match get(value)? {
                        Null => None,
                        Root(j) => Some(j),
                        Link(i) if opened == Some(i) => Some(occupied.len()),
                        _ => return None,
                    };
                    if get(permission) != Some(Owner(i)) {
                        return None;
                    }
                    record(Event::Store(i, field, address));
                    continue;
                }
                I::PermissionAttachAt {
                    parent,
                    field,
                    child,
                } if get(child) == Some(Owner(occupied.len())) => {
                    let Owner(i) = get(parent)? else { return None };
                    record(Event::Put(i, *field));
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
            } if opened.is_none() && then_target.block != else_target.block => {
                let Test(i, nonempty) = *terms.get(condition)? else {
                    return None;
                };
                if tested[i] {
                    return None;
                }
                tested[i] = true;
                if occupied[i] == nonempty {
                    then_target
                } else {
                    else_target
                }
            }
            T::Return { .. } => return Some((path, events)),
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
    frontier: Frontier,
    transport_index: usize,
}

fn coordinates(
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    [a, b]: [u32; 2],
    parent: u32,
) -> Option<[Cell; 3]> {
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
    Some([cell(a)?, cell(b)?, cell(parent)?])
}

impl GraftSummary {
    pub(in crate::verifier) fn bound_to(
        &self,
        body: &VirFunction,
        abi: &crate::VirAbiSignature,
        memory: &VirMemorySchema,
    ) -> bool {
        let [a, b] = abi.parameters() else {
            return false;
        };
        let [out] = abi.results() else { return false };
        let crate::VirAbiValue::Pointer { pointee, .. } = a.value() else {
            return false;
        };
        let crate::VirAbiValue::IndirectAggregate { access } = out.value() else {
            return false;
        };
        self.body.as_ref() == body
            && a.value() == b.value()
            && coordinates(memory, *pointee, self.positions, self.parent) == Some(self.cells)
            && memory.object_shape(*access).is_ok_and(|shape| {
                shape
                    .resource_leaves()
                    .iter()
                    .map(|v| ResourcePayloadKey::new(v.bytes().start_bytes(), v.access()))
                    .eq(self.keys)
            })
    }
}

pub(in crate::verifier) fn paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    limit: usize,
) -> Option<(GraftSummary, Vec<Path>)> {
    let cases = crate::predicate_logic::delivery::cover::propose(limit)?;
    check_cases(unit, f, entry, limit, &cases)
}

/// Explicit premises have no paths, child identities or authority. Check the
/// entire product before constructing any path, independent of enumeration.
pub(in crate::verifier) fn check_cases(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    limit: usize,
    cases: &[[bool; 2]],
) -> Option<(GraftSummary, Vec<Path>)> {
    if cases.len() > limit
        || !crate::predicate_logic::delivery::cover::product([0, 1], cases.iter().copied())
    {
        return None;
    }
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
    if positions[0].root != 0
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
    let VirMemoryTypeKind::Struct { fields } = memory.kind(access.ty)? else {
        return None;
    };
    let parameters = &f.blocks.iter().find(|b| b.id == f.entry)?.parameters;
    let inputs = bindings(
        &vir.runtime.abis.function(f.id)?.signature,
        &parameters.iter().map(|v| v.id).collect::<Vec<_>>(),
    )?;
    let mut reads = [None; 2];
    let mut traces = vec![];
    for &occupied in cases {
        let (blocks, events) = route(f, &inputs, occupied, fields, &mut budget)?;
        for at in &events {
            if let Event::Read(i, field) = at.event
                && reads.get_mut(i)?.replace(field).is_some_and(|v| v != field)
            {
                return None;
            }
        }
        traces.push((occupied, blocks, events));
    }
    let pair = [reads[0]?, reads[1]?];
    if !pair
        .iter()
        .all(|field| positions.iter().any(|p| p.child_field == *field))
    {
        return None;
    }
    let cells = coordinates(memory, access, pair, parent)?;
    let arg = |v: PredicateBinding| {
        let AbstractValue::Pointer(p) = *entry.value(v.pointer)? else {
            return None;
        };
        let AbstractValue::Permission(q) = *entry.value(v.permission)? else {
            return None;
        };
        Some((p, q))
    };
    let [a, b, out] = inputs.map(arg);
    let roots = [a?, b?, out?];
    let shape = memory.object_shape(roots[2].0.memory_access()?).ok()?;
    let keys: [_; 2] = shape
        .resource_leaves()
        .iter()
        .map(|leaf| ResourcePayloadKey::new(leaf.bytes().start_bytes(), leaf.access()))
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    let mut proof = GraftSummary {
        body: std::sync::Arc::new(f.clone()),
        predicate,
        positions: pair,
        parent,
        cells,
        keys,
        exits: vec![],
        frontiers: vec![],
    };
    let mut paths = vec![];
    for (occupied, blocks, events) in traces {
        let frontier = Frontier::check(&proof, occupied, &blocks, events)?;
        proof.exits.push((occupied, *blocks.last()?));
        proof.frontiers.push(frontier.clone());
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
            let child = if occupied[i] {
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
            frontier,
            transport_index: 0,
        });
    }
    proof.covers_positions().then_some((proof, paths))
}

impl Path {
    pub fn transport(&mut self, op: &I) -> Option<()> {
        let (p, q) = self.children[self.frontier.relocation()?.from]?;
        let event = self
            .frontier
            .events
            .iter()
            .filter(|e| matches!(e.event, Event::Take(..) | Event::Put(..)))
            .nth(self.transport_index)?;
        match (event.event, op) {
            (
                Event::Take(i, expected),
                &I::PermissionDetachAt {
                    result,
                    parent,
                    pointer,
                    field,
                },
            ) if field == expected
                && self.state.value(parent)
                    == Some(&AbstractValue::Permission(self.roots[i].1))
                && self.state.value(pointer) == Some(&AbstractValue::Pointer(p)) =>
            {
                self.state
                    .define_value(result.id, AbstractValue::Permission(q))
                    .ok()?;
            }
            (
                Event::Put(i, expected),
                &I::PermissionAttachAt {
                    parent,
                    child,
                    field,
                },
            ) if field == expected
                && self.state.value(parent)
                    == Some(&AbstractValue::Permission(self.roots[i].1))
                && self.state.value(child) == Some(&AbstractValue::Permission(q)) =>
            {
                *self.state.value_mut(child)? = AbstractValue::Permission(
                    q.with_availability(PermissionAvailability::Consumed),
                );
            }
            _ => return None,
        }
        self.transport_index += 1;
        Some(())
    }
    pub fn export(&self, values: &[VirValueId]) -> Option<BTreeSet<Id>> {
        let [v] = values else { return None };
        let (out, token) = self.roots[2];
        let allocation = |p: AbstractPointer| match p.provenance() {
            AbstractProvenance::Known(id) => Some(id),
            _ => None,
        };
        if self.transport_index
            != self
                .frontier
                .events
                .iter()
                .filter(|e| matches!(e.event, Event::Take(..) | Event::Put(..)))
                .count()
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
            let child = self.frontier.destination[i].and_then(|source| self.children[source]);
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

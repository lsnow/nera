//! A structural consumption proof for a packed, null-ended owner. Partition
//! only the direct positions, not the height. Every occupied slot denotes an
//! arbitrary nonempty, separated package with the current root as predecessor.
use super::*;
use crate::verifier::summary::DrainSummary;
use crate::{
    ResolvedVirUnit, VirBlockId, VirConstant, VirFieldId, VirFunction, VirIntegerPredicate,
    VirLocation, VirTerminator as T,
};
type Id = AbstractAllocationId;

// A constructor route is proposed from typed SSA, never from source names.
// The CFG transfer independently executes every load, branch, move and free.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Root,
    Owner,
    Null,
    Cell(u32),
    Address(u32),
    Test(u32),
    Child(u32),
    Flag(bool),
    Word,
}

fn route(
    f: &VirFunction,
    fields: &BTreeMap<VirFieldId, u32>,
    full: &BTreeSet<u32>,
    proof: &mut DrainSummary,
    budget: &mut LogicBudget,
) -> Option<Vec<VirBlockId>> {
    use Term::*;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut block = *blocks.get(&f.entry)?;
    let [root, perm] = block.parameters.as_slice() else {
        return None;
    };
    let mut terms = BTreeMap::from([(root.id, Root), (perm.id, Owner)]);
    let mut steps = vec![];
    let mut visited = BTreeSet::new();
    // The address on the guard, detach and recursive ABI must descend
    // from a single load (including any CFG parameter renamings).
    let mut loaded = BTreeSet::new();
    let mut tested = BTreeSet::new();
    let mut paid = BTreeSet::new();
    let mut order = vec![];
    let mut due = None;
    let mut dropped = false;
    let mut freed = false;
    loop {
        if !visited.insert(block.id) {
            return None;
        }
        budget
            .charge(block.instructions.len() + block.parameters.len() + 1)
            .ok()?;
        steps.push(block.id);
        for (ordinal, op) in block.instructions.iter().enumerate() {
            let get = |v: &VirValueId| terms.get(v).copied();
            let (out, term) = match &op.instruction {
                I::Constant { result, value } => (
                    *result,
                    match value {
                        VirConstant::NullPointer(_) => Null,
                        VirConstant::Bool(v) => Flag(*v),
                        VirConstant::U64(_) => Word,
                    },
                ),
                I::FieldAddress {
                    result,
                    base,
                    field,
                    ..
                } if !dropped && get(base) == Some(Root) => (*result, Cell(*fields.get(field)?)),
                I::Load {
                    result,
                    pointer,
                    permission,
                    ..
                } if !dropped && get(permission) == Some(Owner) => {
                    let Cell(field) = get(pointer)? else {
                        return None;
                    };
                    if !loaded.insert(field) {
                        return None;
                    }
                    (*result, Address(field))
                }
                I::PointerCompare {
                    result,
                    predicate: VirIntegerPredicate::NotEqual,
                    left,
                    right,
                } => {
                    let field = match (get(left)?, get(right)?) {
                        (Address(field), Null) | (Null, Address(field)) => field,
                        _ => return None,
                    };
                    (*result, Test(field))
                }
                I::PermissionDetachAt {
                    result,
                    parent,
                    field,
                    pointer,
                } if get(parent) == Some(Owner)
                    && get(pointer) == Some(Address(*field))
                    && due == Some(*field) =>
                {
                    (*result, Child(*field))
                }
                I::PermissionMove { result, source } => {
                    let child @ Child(_) = get(source)? else {
                        return None;
                    };
                    (*result, child)
                }
                I::Call {
                    arguments, results, ..
                } => {
                    let [a, p] = arguments.as_slice() else {
                        return None;
                    };
                    let [out] = results.as_slice() else {
                        return None;
                    };
                    let field = due.take()?;
                    if get(a) != Some(Address(field))
                        || get(p) != Some(Child(field))
                        || !paid.insert(field)
                    {
                        return None;
                    }
                    order.push(field);
                    let site = VirLocation::Instruction {
                        function: f.id,
                        block: block.id,
                        ordinal: ordinal as u64,
                    };
                    if proof
                        .descents
                        .insert(site, field)
                        .is_some_and(|prior| prior != field)
                    {
                        return None;
                    }
                    (*out, Word)
                }
                I::ObjectDrop {
                    pointer,
                    permission,
                    condition,
                    ..
                } if !dropped
                    && due.is_none()
                    && tested.len() == fields.len()
                    && paid == *full
                    && get(pointer) == Some(Root)
                    && get(permission) == Some(Owner)
                    && get(condition) == Some(Flag(true)) =>
                {
                    dropped = true;
                    continue;
                }
                I::Free {
                    pointer,
                    permission,
                } if dropped
                    && !freed
                    && get(pointer) == Some(Root)
                    && get(permission) == Some(Owner) =>
                {
                    freed = true;
                    continue;
                }
                _ => return None,
            };
            if terms.insert(out.id, term).is_some() {
                return None;
            }
        }
        let edge = match &block.terminator.terminator {
            T::Jump { target } => target,
            T::Branch {
                condition,
                then_target,
                else_target,
            } if due.is_none() && then_target.block != else_target.block => {
                let Test(field) = *terms.get(condition)? else {
                    return None;
                };
                if !tested.insert(field) {
                    return None;
                }
                if full.contains(&field) {
                    due = Some(field);
                    then_target
                } else {
                    else_target
                }
            }
            T::Return { values }
                if freed && matches!(values.as_slice(),[v] if terms.get(v)==Some(&Word)) =>
            {
                proof.orders.push(order);
                return Some(steps);
            }
            _ => return None,
        };
        block = *blocks.get(&edge.block)?;
        terms = edge
            .arguments
            .iter()
            .zip(&block.parameters)
            .map(|(a, v)| Some((v.id, *terms.get(a)?)))
            .collect::<Option<_>>()?;
    }
}

pub(in crate::verifier) struct Path {
    pub blocks: Vec<VirBlockId>,
    pub state: ResourceState,
    root: AbstractPointer,
    token: AbstractPermission,
    slots: BTreeMap<u32, (AbstractPointer, AbstractPermission)>,
    pending: Option<(u32, AbstractPointer, AbstractPermission)>,
}

pub(in crate::verifier) fn paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    max_cases: usize,
) -> Option<(DrainSummary, Vec<Path>)> {
    let vir = unit.as_unit();
    let predicate = crate::vir::inductive_interface::position_drain(vir, f)?;
    let [decl] = vir.specs.predicates() else {
        return None;
    };
    let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
        return None;
    };
    let mut budget = LogicBudget::default();
    let positions = body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(&vir.memory),
            &mut budget,
            false,
        )
        .ok()?;
    let first = positions.first()?;
    let count = 1usize.checked_shl(positions.len() as u32)?;
    use InductiveTerm::Parameter;
    if count > max_cases
        || count > budget.remaining()
        || first.root != 0
        || first.endpoint != Parameter(1)
        || !body
            .step
            .children
            .iter()
            .all(|a| a.get(1) == Some(&Parameter(1)))
        || !vir.specs.proves().is_empty()
        || !vir.specs.trust_entries().is_empty()
        || !vir.specs.helper_applications.is_empty()
        || !entry.loans.is_empty()
        || entry.allocations.len() != 1
        || entry.predicate_instance_count() != 0
    {
        return None;
    }
    let access = first.pointee;
    let memory = &vir.memory;
    let VirMemoryTypeKind::Struct { fields } = memory.kind(access.ty)? else {
        return None;
    };
    let layout = memory.layout(access.layout)?;
    let mut cells = BTreeMap::new();
    let mut indices = BTreeMap::new();
    for p in &positions {
        let id = *fields.get(p.child_field as usize)?;
        let offset = layout.fields.iter().find(|l| l.field == id)?.offset_bytes;
        let ty = memory.ty(memory.field(id)?.ty)?;
        let range =
            ByteRange::from_start_and_length(offset, memory.layout(ty.layout)?.size_bytes).ok()?;
        cells.insert(
            p.child_field,
            (range, VirMemoryAccess::new(ty.id, ty.layout)),
        );
        indices.insert(id, p.child_field);
    }
    let b = f.blocks.iter().find(|b| b.id == f.entry)?;
    let AbstractValue::Pointer(root) = *entry.value(b.parameters[0].id)? else {
        return None;
    };
    let AbstractValue::Permission(token) = *entry.value(b.parameters[1].id)? else {
        return None;
    };
    let AbstractProvenance::Known(parent) = root.provenance() else {
        return None;
    };
    let prototype = entry.allocation(parent)?;
    if token.provenance() != root.provenance()
        || token.availability() != PermissionAvailability::Available
        || token.authority() != PermissionAuthority::Owner
        || !prototype.object_state().resource_payloads().is_empty()
    {
        return None;
    }
    let mut proof = DrainSummary::new(
        predicate,
        positions.iter().map(|p| p.child_field).collect(),
        prototype.size_bytes(),
    )?;
    let mut paths = vec![];
    for mask in 0..count {
        let mut state = entry.clone();
        let mut slots = BTreeMap::new();
        for (i, p) in positions.iter().enumerate() {
            let field = p.child_field;
            let address = if mask & (1 << i) != 0 {
                // Disjoint, symbolic child roots of the input premise. These
                // names are local to the proof, not new runtime allocations.
                let id = Id::External(u32::MAX - i as u32);
                state.define_allocation(id, prototype.clone()).ok()?;
                let provenance = AbstractProvenance::Known(id);
                let ptr =
                    AbstractPointer::new(provenance, U64Interval::exact(0), prototype.alignment())
                        .with_memory_access(Some(access));
                let perm = AbstractPermission::new(
                    provenance,
                    token.range(),
                    token.access(),
                    token.free_capability(),
                );
                check_node_owner(
                    &state,
                    memory,
                    access,
                    ptr,
                    perm,
                    PermissionAvailability::Available,
                )
                .ok()?;
                slots.insert(field, (ptr, perm));
                ptr
            } else {
                AbstractPointer::null()
            };
            let (bytes, raw) = cells[&field];
            let a = state.allocation_mut(parent)?;
            a.record_address_content(bytes, raw, address);
            if a.address_content(bytes, raw) != Some(address) {
                return None;
            }
        }
        let blocks = route(
            f,
            &indices,
            &slots.keys().copied().collect(),
            &mut proof,
            &mut budget,
        )?;
        proof.exits.push(*blocks.last()?);
        paths.push(Path {
            blocks,
            state,
            root,
            token,
            slots,
            pending: None,
        });
    }
    Some((proof, paths))
}

mod caller;
#[cfg(test)]
mod tests;
pub(in crate::verifier) use caller::consume;

impl Path {
    pub fn transport(&mut self, op: &I) -> Option<()> {
        let I::PermissionDetachAt {
            result,
            parent,
            field,
            pointer,
        } = *op
        else {
            return None;
        };
        let &(ptr, token) = self.slots.get(&field)?;
        if self.pending.is_some()
            || self.state.value(parent) != Some(&AbstractValue::Permission(self.token))
            || self.state.value(pointer) != Some(&AbstractValue::Pointer(ptr))
        {
            return None;
        }
        self.state
            .define_value(result.id, AbstractValue::Permission(token))
            .ok()?;
        self.slots.remove(&field);
        self.pending = Some((field, ptr, token));
        Some(())
    }
    pub fn descend(
        &mut self,
        field: u32,
        arguments: &[VirValueId],
        results: &[VirValue],
    ) -> Option<()> {
        let (position, ptr, token) = self.pending?;
        let [address, permission] = arguments else {
            return None;
        };
        let [value] = results else { return None };
        let AbstractProvenance::Known(id) = ptr.provenance() else {
            return None;
        };
        if position != field
            || self.state.value(*address) != Some(&AbstractValue::Pointer(ptr))
            || self.state.value(*permission) != Some(&AbstractValue::Permission(token))
            || self.state.allocation(id)?.liveness() != LivenessState::Live
            || self.state.value(value.id).is_some()
        {
            return None;
        }
        let binding = PredicateBinding {
            pointer: *address,
            permission: *permission,
        };
        check_exclusive(&self.state, id, Some(binding), ptr).ok()?;
        let mut next = self.state.transition_candidate();
        *next.value_mut(*permission)? =
            AbstractValue::Permission(token.with_availability(PermissionAvailability::Consumed));
        next.allocation_mut(id)?.mark_dead();
        cleanup::check_dead_exclusive(
            &next,
            &step::HeadCarrier {
                allocation: id,
                binding: Some(binding),
                storage: None,
                borrowing: None,
                pointer: ptr,
                permission: token,
            },
        )
        .ok()?;
        next.define_value(value.id, AbstractValue::U64(U64Interval::unknown()))
            .ok()?;
        self.state = next;
        self.pending = None;
        Some(())
    }
    pub fn export(&self) -> Option<BTreeSet<Id>> {
        let AbstractProvenance::Known(id) = self.root.provenance() else {
            return None;
        };
        let live_permission = |v: &AbstractValue| matches!(v,AbstractValue::Permission(p) if p.availability()!=PermissionAvailability::Consumed);
        if !self.slots.is_empty()
            || self.pending.is_some()
            || self.state.allocation(id)?.liveness() != LivenessState::Dead
            || self.state.allocations.values().any(|a| {
                a.liveness() != LivenessState::Dead || a.ownership() != OwnershipState::Unowned
            })
            || self.state.values.values().any(live_permission)
        {
            return None;
        }
        Some(BTreeSet::new())
    }
}

//! Boundaries supplied by real transfers, not by the editable derivation.
//! `required` fixes the domain and actual effects. Neither it nor `output`
//! can replace consuming each original source exactly once.
use super::*;
use crate::{VirFunctionId, verification::VerificationPreview};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Premise {
    pub at: Boundary,
    pub input: ResourceFootprint,
    pub output: ResourceFootprint,
    pub required: ResourceDelta,
    pub released: BTreeSet<Id>,
}

pub(super) fn initialized(
    state: &ResourceState,
    footprint: &ResourceFootprint,
    b: &mut LogicBudget,
) -> Check<()> {
    charge(b, footprint.owners.len())?;
    for &id in footprint.owners.keys() {
        whole::check_node_initialized(state, id).map_err(|_| E::Source(id))?;
    }
    Ok(())
}

pub(in crate::verifier) fn direct_binding(
    h: &ResourceState,
    memory: &crate::VirMemorySchema,
    element: VirMemoryAccess,
    binding: PredicateBinding,
) -> Check<Id> {
    let id = whole::check_head_owner(h, memory, element, binding).map_err(|_| E::Storage)?;
    whole::check_node_initialized(h, id).map_err(|_| E::Source(id))?;
    Ok(id)
}

/// Complete, initialized product of homogeneous, direct local owners.
/// Re-resolve the carrier after a CFG edge: allocation identity is stable,
/// but the block parameters are not the predecessor's permission SSA.
pub(in crate::verifier) fn direct_product(
    h: &ResourceState,
    memory: &crate::VirMemorySchema,
    element: VirMemoryAccess,
    b: &mut LogicBudget,
) -> Check<ResourceFootprint> {
    if !h.loans().is_empty() {
        return Err(E::Storage);
    }
    direct_cut(h, memory, element, b)
}

/// A closed CFG edge may retain *ended* loan records. No active, suspended
/// or imprecise loan can be forgotten when rebinding the owner parameters.
pub(in crate::verifier) fn direct_cut(
    h: &ResourceState,
    memory: &crate::VirMemorySchema,
    element: VirMemoryAccess,
    b: &mut LogicBudget,
) -> Check<ResourceFootprint> {
    charge(
        b,
        h.values().len() + h.allocations().len() + h.loans().len(),
    )?;
    if h.loans()
        .values()
        .any(|l| l.activity() != crate::verifier::LoanActivity::Ended)
    {
        return Err(E::Storage);
    }
    let mut pointers = BTreeMap::new();
    let mut permissions = BTreeMap::new();
    for (&ssa, value) in h.values() {
        match value {
            AbstractValue::Pointer(p) if p.memory_access() == Some(element) => {
                if let AbstractProvenance::Known(id) = p.provenance() {
                    pointers.insert(id, ssa);
                }
            }
            AbstractValue::Permission(p)
                if p.availability() != PermissionAvailability::Consumed =>
            {
                let AbstractProvenance::Known(id) = p.provenance() else {
                    return Err(E::Storage);
                };
                if permissions.insert(id, ssa).is_some() {
                    return Err(E::Duplicate(id));
                }
            }
            _ => (),
        }
    }
    let mut fp = ResourceFootprint::default();
    for (&id, a) in h.allocations() {
        if a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned {
            continue;
        }
        let binding = PredicateBinding {
            pointer: *pointers.get(&id).ok_or(E::Source(id))?,
            permission: permissions.remove(&id).ok_or(E::Source(id))?,
        };
        if whole::check_head_owner(h, memory, element, binding) != Ok(id) {
            return Err(E::Source(id));
        }
        fp.direct_owner(h, memory, id, element, binding)?;
    }
    if !permissions.is_empty() || h.predicate_instance_count() != 0 {
        return Err(E::Storage);
    }
    initialized(h, &fp, b)?;
    fp.separated(b)?;
    Ok(fp)
}

/// A canonical direct store (Some) or Free (None), not a proposed flow.
pub(in crate::verifier) fn direct_step(
    input: &ResourceFootprint,
    output: &ResourceFootprint,
    id: Id,
    write: Option<ByteRange>,
    b: &mut LogicBudget,
) -> Check<()> {
    let delta = ResourceDelta {
        flows: vec![Flow {
            source: id,
            destination: write.and_then(|_| input.owners.get(&id).cloned()),
        }],
        accesses: write
            .into_iter()
            .map(|range| Access {
                allocation: id,
                range,
                mode: Mode::Write,
                field: None,
            })
            .collect(),
        frame: input.owners.keys().copied().filter(|x| *x != id).collect(),
        returned_buffers: BTreeMap::new(),
        invalidated: BTreeSet::new(),
    };
    let released = if write.is_some() {
        BTreeSet::new()
    } else {
        BTreeSet::from([id])
    };
    input.clone().commit(&delta, output, &released, b)
}

pub(in crate::verifier) fn calls(
    v: &VerificationPreview,
    f: VirFunctionId,
    b: &mut LogicBudget,
) -> Check<Vec<Premise>> {
    let mut observations = vec![];
    calls::walk(
        calls::Source::Independent(v),
        f,
        b,
        &mut ledger::Sink::Gather(&mut observations),
    )?;
    Ok(observations)
}

pub(in crate::verifier) fn fields(
    v: &VerificationPreview,
    f: VirFunctionId,
    plan: &resource_steps::Plan,
    spec: &multi::Spec,
    b: &mut LogicBudget,
) -> Check<Vec<Premise>> {
    let mut observations = vec![];
    fields::walk(
        v,
        f,
        plan,
        spec,
        b,
        &mut ledger::Sink::Gather(&mut observations),
    )?;
    Ok(observations)
}

impl Premise {
    /// The direct owner and active loan table have already been read from
    /// real SSA. Record only the addressed field, not the convex hull of
    /// other cells. An independent observation has no list membership.
    pub(in crate::verifier) fn store(
        &mut self,
        before: &ResourceState,
        after: &ResourceState,
        memory: &crate::VirMemorySchema,
        access: VirMemoryAccess,
        site: VirLocation,
        b: &mut LogicBudget,
    ) -> Check<()> {
        initialized(before, &self.input, b)?;
        initialized(after, &self.output, b)?;
        let [write] = self.required.accesses.as_mut_slice() else {
            return Err(E::Effect);
        };
        let id = write.allocation;
        match memory.kind(access.ty) {
            Some(crate::VirMemoryTypeKind::Integer(_) | crate::VirMemoryTypeKind::Bool) => {
                return Ok(());
            }
            Some(crate::VirMemoryTypeKind::Pointer {
                kind: crate::VirPointerKind::Raw,
                ..
            }) => (),
            _ => return Err(E::Unsupported),
        }
        for (fp, h) in [(&mut self.input, before), (&mut self.output, after)] {
            let owner = fp.owners.get_mut(&id).ok_or(E::Source(id))?;
            let (field, value) = h
                .link_cell(memory, id, owner.element, access, write.range)
                .ok_or(E::Range(id))?;
            let stamp = Stamp {
                node: id,
                hook: field.get(),
                place: owner_sets::Place::Independent,
                revision: 0,
            };
            owner.groups.insert(
                stamp.hook,
                Group {
                    stamp,
                    cells: vec![(field, write.range)],
                },
            );
            fp.facts.insert(
                (id, field),
                LinkFact {
                    stamp,
                    range: write.range,
                    value,
                },
            );
            write.field = Some((stamp, field, site));
            self.required.invalidated.insert((id, field));
        }
        self.required.flows[0].destination = Some(self.input.owners[&id].clone());
        Ok(())
    }

    /// Independent of the order chosen for the separating product. A frame
    /// cannot be exchanged for an identity flow, nor a write for a read.
    /// Check the bound recipe too: e.g. the ABI slot required by a formal
    /// result need not be the first compatible slot found in the post-state.
    pub(in crate::verifier) fn apply(
        &self,
        current: &mut ResourceFootprint,
        delta: &ResourceDelta,
        b: &mut LogicBudget,
    ) -> Check<()> {
        if current != &self.input {
            return Err(E::Effect);
        }
        // Bound variable-size candidate data before copying a destination
        // or the result map. No candidate controls the cost of a heap walk.
        charge(
            b,
            1 + delta.flows.len() + delta.returned_buffers.len() + delta.invalidated.len(),
        )?;
        for owner in delta.flows.iter().filter_map(|f| f.destination.as_ref()) {
            charge(b, owner.groups.len())?;
            for g in owner.groups.values() {
                charge(b, g.cells.len())?;
            }
        }
        current.commit_checked(delta, &self.output, &self.released, b, |next, b| {
            let bound = &self.required;
            if delta.accesses != bound.accesses
                || delta.frame != bound.frame
                || delta.returned_buffers != bound.returned_buffers
                || delta.invalidated != bound.invalidated
                || delta.flows.len() != bound.flows.len()
            {
                return Err(E::Effect);
            }
            // commit has proved injectivity, totality, release and separation.
            // Each bound route must independently point at that same owner.
            for route in &bound.flows {
                if next.owners.get(&route.source) != route.destination.as_ref() {
                    return Err(E::Destination(route.source));
                }
            }
            charge(b, 1)
        })
    }
}

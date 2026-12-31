//! Instantiate a published structural world on a checked physical transition.
//! No member list, split index, ABI slot convention or diagnostic substitution
//! is an input. This projection never writes a permission back to either heap.
use super::*;
use crate::verifier::{
    AbstractByteRange, AbstractPermission, AbstractPointer, AbstractProvenance, AbstractValue,
    MovePathState, PredicateBinding, ResourceState,
};
use crate::{VirValue, VirValueId};
use audit::{ResourceSubstitution, WorldInstantiation};
use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

pub(in crate::verifier) struct Instance {
    pub world: WorldInstantiation,
    pub events: Vec<EffectEvent>,
    pub indirect: bool,
}

struct Row {
    index: usize,
    resource: ResourceSubstitution,
    pointer: AbstractPointer,
    token: AbstractPermission,
}

fn rows(
    before: &ResourceState,
    args: &[VirValueId],
    abi: &VirAbiSignature,
    inputs: &Inputs<'_>,
    entry: &[ResourcePostState],
) -> Option<Vec<Row>> {
    if args.len() != abi.physical().parameters.len() || entry.len() != inputs.len() {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut rows = Vec::new();
    for formal in entry {
        let (binding, free) = match *inputs.get(&formal.name)? {
            Role::Owner(i) => (abi.parameters().get(i)?, FreeCapability::Yes),
            Role::ResultStorage(i) => (abi.results().get(i)?, FreeCapability::No),
            _ => return None,
        };
        let &[p, q] = binding.parameter_slots() else {
            return None;
        };
        let parameter = p as usize;
        if formal.name
            != (ResourceName::Input {
                parameter,
                payload_offsets: vec![],
            })
        {
            return None;
        }
        let binding = PredicateBinding {
            pointer: *args.get(parameter)?,
            permission: *args.get(q as usize)?,
        };
        let members = if free == FreeCapability::Yes {
            before.delivery_originals(binding)?
        } else {
            let AbstractValue::Pointer(ptr) = *before.value(binding.pointer)? else {
                return None;
            };
            let AbstractValue::Permission(token) = *before.value(binding.permission)? else {
                return None;
            };
            vec![(ptr, token)]
        };
        for (index, (pointer, token)) in members.into_iter().enumerate() {
            let AbstractProvenance::Known(allocation) = pointer.provenance() else {
                return None;
            };
            let a = before.allocation(allocation)?;
            let size = a.size_bytes();
            if !seen.insert(allocation)
                || pointer.offset_bytes().exact_value() != Some(0)
                || pointer.domain() != crate::VirPointerDomain::Allocation
                || pointer.slice_footprint().is_some()
                || a.liveness() != LivenessState::Live
                || a.ownership() != formal.ownership
                || size != formal.size
                || token
                    != AbstractPermission::new(
                        pointer.provenance(),
                        AbstractByteRange::Exact(ByteRange::new(0, size).ok()?),
                        AccessPermission::Write,
                        free,
                    )
            {
                return None;
            }
            let formal = if index == 0 {
                formal.name.clone()
            } else {
                ResourceName::InductiveChild { parameter }
            };
            rows.push(Row {
                index,
                resource: ResourceSubstitution {
                    formal,
                    allocation,
                    base: 0,
                    size,
                },
                pointer,
                token,
            });
        }
    }
    Some(rows)
}

// A child formal ranges over the entire corresponding group. An empty group
// is legal only for a known owner, never for a buffer or absent parameter.
fn events(
    rows: &[Row],
    effects: &SummaryEffects,
    after: &ResourceState,
) -> Option<Vec<EffectEvent>> {
    let mut events = vec![];
    let mut domain = BTreeMap::new();
    for row in rows {
        let name = &row.resource.formal;
        if let ResourceName::Input { parameter, .. } = *name
            && row.token.free_capability() == FreeCapability::Yes
        {
            domain.insert(
                ResourceName::InductiveChild { parameter },
                (row.resource.size, Vec::new()),
            );
        }
        domain
            .entry(name.clone())
            .or_insert_with(|| (row.resource.size, Vec::new()))
            .1
            .push(row);
    }
    for (ranges, kind) in [
        (&effects.may_read, EffectKind::Read),
        (&effects.may_write, EffectKind::Write),
    ] {
        let Knowledge::Known(ranges) = ranges else {
            return None;
        };
        for r in ranges {
            let SummaryRange::Exact(range) = r.range else {
                return None;
            };
            let (size, group) = domain.get(&r.resource)?;
            if range.end() > *size {
                return None;
            }
            for row in group {
                events.push(EffectEvent {
                    kind,
                    pointer: Some(row.pointer),
                    range: AbstractByteRange::Exact(range),
                });
            }
        }
    }
    let Knowledge::Known(frees) = &effects.may_free else {
        return None;
    };
    if frees.iter().any(|n| !domain.contains_key(n)) {
        return None;
    }
    for row in rows {
        let dead = frees.contains(&row.resource.formal);
        let expected = if dead {
            LivenessState::Dead
        } else {
            LivenessState::Live
        };
        if after.allocation(row.resource.allocation)?.liveness() != expected {
            return None;
        }
        if dead {
            if row.token.free_capability() != FreeCapability::Yes {
                return None;
            }
            events.push(EffectEvent {
                kind: EffectKind::Free,
                pointer: Some(row.pointer),
                range: row.token.range(),
            });
        }
    }
    Some(events)
}

// The physical transfer has already selected its evidence. Check that the
// corresponding *private* guard holds, even for ABI-identical alternatives.
fn guard(
    body: &FunctionSummary,
    (evidence, partition): (usize, Partition),
    before: &ResourceState,
    args: &[VirValueId],
    inputs: &Inputs<'_>,
    rows: &[Row],
    returned: Option<usize>,
) -> Option<()> {
    let owner = |index| {
        let (name, _) = inputs.iter().find(|(_, r)| **r == Role::Owner(index))?;
        let ResourceName::Input { parameter, .. } = **name else {
            return None;
        };
        Some(parameter)
    };
    let width = |parameter| {
        1 + rows
            .iter()
            .filter(|r| r.resource.formal == ResourceName::InductiveChild { parameter })
            .count()
    };
    match partition {
        Partition::Selection { case, .. } => {
            let abi = &body
                .binding
                .unit
                .implementation
                .runtime()
                .abis
                .function(body.binding.function)?
                .signature;
            let &[slot] = abi.parameters().get(1)?.parameter_slots() else {
                return None;
            };
            let target = *before.value(*args.get(slot as usize)?)?;
            if rows.len() != width(owner(0)?) {
                return None;
            }
            let proof = body.extraction.as_ref()?;
            if !proof.plan.covers_cases(&proof.exits) || proof.exits.get(evidence)?.0 != case {
                return None;
            }
            proof.plan.confirms(
                before,
                target,
                rows.iter().map(|row| row.pointer),
                returned?,
                evidence,
            )
        }
        Partition::Attachment { occupied, .. } => {
            (occupied == (width(owner(0)?) > 1)).then_some(())
        }
        Partition::Positions {
            positions,
            occupied,
            ..
        } => {
            for (i, (field, expected)) in positions.into_iter().zip(occupied).enumerate() {
                if before.delivery_occupancy(*args.get(owner(i)?)?, field)? != expected {
                    return None;
                }
            }
            Some(())
        }
        Partition::Ordinary => Some(()),
    }
}

/// Reconstruct the scalar domain of each installed outcome from the real
/// input and raw post-states. No world, search result, or formal exit ID
/// determines the cover. Adjacent cells may have identical owner results.
pub(crate) fn covered_inputs<'a, 'b>(
    body: &FunctionSummary,
    before: &'a ResourceState,
    args: &[VirValueId],
    mut posts: impl ExactSizeIterator<Item = &'b ResourceState>,
) -> Option<Vec<std::borrow::Cow<'a, ResourceState>>> {
    use std::borrow::Cow;
    if posts.len() == 0 || posts.len() > body.binding.config.max_guarded_cases_per_block {
        return None;
    }
    if body.extraction.is_none() {
        return (posts.len() == 1).then(|| vec![Cow::Borrowed(before)]);
    }
    let abi = &body
        .binding
        .unit
        .implementation
        .runtime()
        .abis
        .function(body.binding.function)?
        .signature;
    let &[slot] = abi.parameters().get(1)?.parameter_slots() else {
        return None;
    };
    let key = *args.get(slot as usize)?;
    let original = before.value(key)?;
    if posts.len() == 1 {
        return (posts.next()?.value(key)? == original).then(|| vec![Cow::Borrowed(before)]);
    }
    let AbstractValue::U64(domain) = original else {
        return None;
    };
    let cells = posts
        .map(|post| match *post.value(key)? {
            AbstractValue::U64(cell) => Some(cell),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    if !domain.partitioned_by(&cells) {
        return None;
    }
    cells
        .into_iter()
        .map(|cell| {
            let mut input = before.clone();
            input.restrict_word_case(key, cell)?;
            Some(Cow::Owned(input))
        })
        .collect()
}

pub(crate) fn matches_instance(
    body: &FunctionSummary,
    before: &ResourceState,
    after: &ResourceState,
    args: &[VirValueId],
    results: &[VirValue],
    observed: &WorldInstantiation,
) -> bool {
    body.structural_authorized()
        && substitute(body, before, after, args, results, observed.return_evidence)
            .is_some_and(|i| i.world == *observed)
}

pub(in crate::verifier) fn substitute(
    body: &FunctionSummary,
    before: &ResourceState,
    after: &ResourceState,
    args: &[VirValueId],
    results: &[VirValue],
    evidence: usize,
) -> Option<Instance> {
    let runtime = body.binding.unit.implementation.runtime();
    let abi = &runtime.abis.function(body.binding.function)?.signature;
    let inputs = flow::inputs(body, abi)?;
    let formal = body.world_shapes.get(evidence)?;
    if formal.return_evidence != evidence
        || formal.effects != body.effects
        || formal.values.len() != results.len()
    {
        return None;
    }
    let partition = if body.drain.is_some() {
        Partition::Ordinary
    } else {
        delivery::partition(body, evidence)?.1
    };
    let edge = delivery::carriage(body, evidence, partition, &inputs).ok()?;
    let destinations = flow::destinations(abi, &inputs, formal, edge.as_ref())?;
    let rows = rows(before, args, abi, &inputs, &body.input_resources)?;
    let mut values = results
        .iter()
        .map(|r| after.value(r.id).copied())
        .collect::<Option<Vec<_>>>()?;
    let find = |name: &ResourceName| rows.iter().find(|r| &r.resource.formal == name);
    let mut returned = None;
    for (&name, dest) in &destinations {
        match *dest {
            Destination::Returned {
                pointer,
                permission,
            } => {
                let (p, q) = (pointer as usize, permission as usize);
                let AbstractValue::Pointer(ptr) = *values.get(p)? else {
                    return None;
                };
                let row = rows
                    .iter()
                    .find(|r| &r.resource.formal == name && r.pointer == ptr)?;
                if returned.replace(row.index).is_some() {
                    return None;
                }
                let token = values.get_mut(q)?;
                // A reserved result may appear available in the contract view
                // only if this exact SSA pair owns the new sealed record.
                if edge
                    .as_ref()
                    .is_some_and(|e| inputs.contains_key(&e.carrier))
                {
                    let binding = PredicateBinding {
                        pointer: results.get(p)?.id,
                        permission: results.get(q)?.id,
                    };
                    let group = after.delivery_originals(binding)?;
                    if let Partition::Attachment { .. } = partition {
                        let owner = |index: usize| {
                            let &[x, q] = abi.parameters().get(index)?.parameter_slots() else {
                                return None;
                            };
                            Some(PredicateBinding {
                                pointer: *args.get(x as usize)?,
                                permission: *args.get(q as usize)?,
                            })
                        };
                        before.spends_receipt(owner(0)?, owner(1)?, after, binding)?;
                        let held = &edge.as_ref()?.held;
                        let mut spine = vec![];
                        let mut middle = vec![];
                        for original in &rows {
                            let part = if &original.resource.formal == held {
                                &mut middle
                            } else {
                                &mut spine
                            };
                            part.push((original.pointer, original.token));
                        }
                        let actual = crate::predicate_logic::delivery::word::Cut::recover(
                            &spine, &middle, &group,
                        )?;
                        if actual
                            != body
                                .insertion
                                .as_ref()?
                                .plan
                                .expand(evidence, spine.len())?
                        {
                            return None;
                        }
                    }
                    if group.first()? != &(ptr, row.token)
                        || *token
                            != AbstractValue::Permission(
                                row.token
                                    .with_availability(PermissionAvailability::Consumed),
                            )
                    {
                        return None;
                    }
                    *token = AbstractValue::Permission(row.token);
                } else if *token != AbstractValue::Permission(row.token) {
                    return None;
                }
            }
            Destination::Storage { permission } => {
                if *values.get(permission as usize)? != AbstractValue::Permission(find(name)?.token)
                {
                    return None;
                }
            }
            Destination::Stored { buffer, key } => {
                let storage = find(buffer)?.resource.allocation;
                let row = find(name)?;
                let MovePathState::Available(payload) =
                    after.allocation(storage)?.resource_payload(key)
                else {
                    return None;
                };
                if before.allocation(storage)?.resource_payload(key) != MovePathState::Moved
                    || payload.pointer() != row.pointer
                    || payload.permission()
                        != row
                            .token
                            .with_availability(PermissionAvailability::Consumed)
                    || after.inductive_storage_claims(storage, key) != 1
                {
                    return None;
                }
            }
            Destination::Carried { by }
                if matches!(destinations.get(by), Some(Destination::Returned { .. })) =>
            {
                find(name)?;
            }
            Destination::Released
                if after
                    .allocation(find(name)?.resource.allocation)?
                    .liveness()
                    == LivenessState::Dead => {}
            _ => return None,
        }
    }
    if let Partition::Selection { .. } = partition {
        let &[x, q] = abi.parameters().first()?.parameter_slots() else {
            return None;
        };
        let &[pointer, permission] = abi.results().first()?.result_slots() else {
            return None;
        };
        before.suspends_result(
            PredicateBinding {
                pointer: *args.get(x as usize)?,
                permission: *args.get(q as usize)?,
            },
            after,
            PredicateBinding {
                pointer: results.get(pointer as usize)?.id,
                permission: results.get(permission as usize)?.id,
            },
            returned?,
        )?;
    }
    guard(
        body,
        (evidence, partition),
        before,
        args,
        &inputs,
        &rows,
        returned,
    )?;
    Some(Instance {
        events: events(&rows, &formal.effects, after)?,
        indirect: inputs
            .values()
            .any(|role| matches!(role, Role::ResultStorage(_))),
        world: WorldInstantiation {
            alternative: 0,
            return_evidence: evidence,
            entry_links: vec![],
            exit_links: vec![],
            guard: vec![],
            resources: rows.into_iter().map(|r| r.resource).collect(),
            effects: formal.effects.clone(),
            results: values,
        },
    })
}

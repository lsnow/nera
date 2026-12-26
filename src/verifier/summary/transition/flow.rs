//! Recover a linear boundary from physical ABI values and typed payloads.
//! Effects are retained separately; they never choose a destination.
use super::*;
use crate::{InitializationClass, VirAbiBinding, VirAbiValue, VirInterfaceTransfer as Transfer};
use Destination as D;

type Resources<'a> = BTreeMap<&'a ResourceName, &'a ResourcePostState>;
type Destinations<'a> = BTreeMap<&'a ResourceName, Destination<'a>>;

fn resources(states: &[ResourcePostState]) -> Option<Resources<'_>> {
    let map: Resources = states.iter().map(|s| (&s.name, s)).collect();
    (map.len() == states.len()).then_some(map)
}

fn coordinates(values: &[ValueMapping], epoch: ValueEpoch, count: usize) -> Option<()> {
    (values.len() == count
        && values.iter().enumerate().all(|(i, v)| {
            v.coordinate.epoch == epoch
                && v.coordinate.coordinate
                    == match epoch {
                        ValueEpoch::Pre => ValueCoordinate::Parameter(i),
                        ValueEpoch::Post => ValueCoordinate::Result(i),
                    }
        }))
    .then_some(())
}

fn permission(values: &[ValueMapping], slot: u32) -> Option<&SummaryPermission> {
    let SummaryValue::Permission(p) = &values.get(slot as usize)?.value else {
        return None;
    };
    Some(p)
}

fn pointer(values: &[ValueMapping], slot: u32) -> Option<&SummaryPointer> {
    let SummaryValue::Pointer(p) = &values.get(slot as usize)?.value else {
        return None;
    };
    Some(p)
}

fn whole(
    r: &ResourcePostState,
    token: &SummaryPermission,
    authority: SummaryAuthority,
    free: FreeCapability,
) -> Option<()> {
    (r.liveness == LivenessState::Live
        && r.size > 0
        && token.authority == authority
        && matches!(&token.resource,Knowledge::Known(n) if n==&r.name)
        && token.access == AccessPermission::Write
        && token.free == free
        && token.availability == PermissionAvailability::Available
        && token.range == SummaryRange::Exact(ByteRange::new(0, r.size).ok()?))
    .then_some(())
}

fn owner<'a>(
    states: &Resources<'a>,
    address: &SummaryPointer,
    token: &SummaryPermission,
) -> Option<&'a ResourceName> {
    let Knowledge::Known(id) = &address.resource else {
        return None;
    };
    let r = *states.get(id)?;
    whole(r, token, SummaryAuthority::Owner, FreeCapability::Yes)?;
    (r.ownership == OwnershipState::Owned
        && address.offset.exact_value() == Some(0)
        && address.domain == SummaryDomain::Allocation
        && address.slice_range.is_none())
    .then_some(&r.name)
}

fn root(parameter: usize) -> ResourceName {
    ResourceName::Input {
        parameter,
        payload_offsets: vec![],
    }
}

fn scalar(binding: &VirAbiBinding) -> bool {
    matches!(
        binding.value(),
        VirAbiValue::Unit { .. }
            | VirAbiValue::Scalar {
                ty: VirType::U64 | VirType::Bool,
                ..
            }
    )
}

pub(super) fn inputs<'a>(body: &'a FunctionSummary, abi: &VirAbiSignature) -> Option<Inputs<'a>> {
    coordinates(
        &body.inputs,
        ValueEpoch::Pre,
        abi.physical().parameters.len(),
    )?;
    let states = resources(&body.input_resources)?;
    let mut inputs = Inputs::new();
    for (output, bindings) in [(false, abi.parameters()), (true, abi.results())] {
        for (i, b) in bindings.iter().enumerate() {
            if scalar(b) || output && !b.value().is_indirect_aggregate() {
                continue;
            }
            let &[p, q] = b.parameter_slots() else {
                return None;
            };
            let r = *states.get(&root(p as usize))?;
            let a = pointer(&body.inputs, p)?;
            let t = permission(&body.inputs, q)?;
            if a.resource != t.resource || a.offset.exact_value() != Some(0) {
                return None;
            }
            let role = match (b.value(), b.interface().transfer) {
                (VirAbiValue::Pointer { .. }, Transfer::BorrowMutable) => {
                    whole(
                        r,
                        t,
                        SummaryAuthority::InputLoan(q as usize),
                        FreeCapability::No,
                    )?;
                    Role::Loan(i)
                }
                (VirAbiValue::Pointer { .. }, Transfer::Move) => {
                    if owner(&states, a, t)? != &r.name {
                        return None;
                    }
                    Role::Owner(i)
                }
                (VirAbiValue::IndirectAggregate { .. }, Transfer::Move | Transfer::Copy) => {
                    whole(r, t, SummaryAuthority::Owner, FreeCapability::No)?;
                    if output {
                        Role::ResultStorage(i)
                    } else {
                        Role::ArgumentStorage(i)
                    }
                }
                _ => return None,
            };
            if inputs.insert(&r.name, role).is_some() {
                return None;
            }
            for payload in &r.payloads {
                match &payload.state {
                    SummaryMovePath::Moved => {}
                    SummaryMovePath::Available {
                        pointer,
                        permission,
                    } if matches!(role, Role::ArgumentStorage(_)) => {
                        let name = owner(&states, pointer, permission)?;
                        let ResourceName::Input {
                            parameter,
                            payload_offsets,
                        } = name
                        else {
                            return None;
                        };
                        if *parameter != p as usize
                            || payload_offsets != &[payload.offset]
                            || inputs.insert(name, Role::Owner(i)).is_some()
                        {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
    }
    (inputs.len() == states.len() && states.values().all(|s| s.storage == ResourceStorage::Input))
        .then_some(inputs)
}

fn view<'a>(
    abi: &VirAbiSignature,
    world: &'a ReturnWorld,
    index: usize,
    parent: &SummaryPermission,
) -> Option<View<'a>> {
    let rel = abi.borrow_result()?;
    let b = abi.results().get(rel.result as usize)?;
    let &[p, n, q] = b.result_slots() else {
        return None;
    };
    let a = pointer(&world.values, p)?;
    let t = permission(&world.values, q)?;
    (rel.parameter as usize == index
        && rel.parameter_field.is_none()
        && matches!(b.value(), VirAbiValue::Slice { .. })
        && b.interface().transfer == Transfer::BorrowMutable
        && matches!(
            world.values.get(n as usize)?.value,
            SummaryValue::Word { .. }
        )
        && a.resource == parent.resource
        && t.resource == parent.resource
        && t.authority == parent.authority
        && t.free == FreeCapability::No
        && t.access == AccessPermission::Write
        && t.availability == PermissionAvailability::Available
        && t.range != SummaryRange::Unknown
        && a.slice_range.as_ref() == Some(&t.range)
        && matches!(&a.domain, SummaryDomain::Restricted(r) if r == &t.range))
    .then_some(View {
        pointer: p,
        length: n,
        permission: q,
        range: &t.range,
    })
}

fn restore<'a>(
    abi: &VirAbiSignature,
    w: &'a ReturnWorld,
    r: &ResourcePostState,
    role: Role,
) -> Option<Destination<'a>> {
    let b = match role {
        Role::Loan(i) | Role::ArgumentStorage(i) => abi.parameters().get(i)?,
        Role::ResultStorage(i) => abi.results().get(i)?,
        Role::Owner(_) => return None,
    };
    let &[slot] = b.result_slots() else {
        return None;
    };
    let token = permission(&w.values, slot)?;
    if r.ownership != OwnershipState::Unowned || !r.object_precise {
        return None;
    }
    let Role::Loan(i) = role else {
        whole(r, token, SummaryAuthority::Owner, FreeCapability::No)?;
        return Some(D::Storage { permission: slot });
    };
    let &[_, q] = b.parameter_slots() else {
        return None;
    };
    whole(
        r,
        token,
        SummaryAuthority::InputLoan(q as usize),
        FreeCapability::No,
    )?;
    let witness = w
        .borrow_restoration
        .iter()
        .find(|x| x.input_permission == q as usize)?;
    if &witness.permission != token {
        return None;
    }
    let view = match witness.activity {
        LoanActivity::Active => None,
        LoanActivity::Suspended => Some(view(abi, w, i, token)?),
        _ => return None,
    };
    let range = ByteRange::new(0, r.size).ok()?;
    (r.initialization.classify(range) == InitializationClass::Initialized
        && r.validity.contains(range))
    .then_some(D::Restored {
        permission: slot,
        activity: witness.activity,
        view,
    })
}

pub(super) fn destinations<'a>(
    abi: &VirAbiSignature,
    inputs: &Inputs<'_>,
    w: &'a ReturnWorld,
    partition: Partition,
) -> Option<Destinations<'a>> {
    coordinates(&w.values, ValueEpoch::Post, abi.physical().results.len())?;
    if !known(&w.effects)
        || !w.stored_borrow_restoration.is_empty()
        || !abi.borrow_result_alternatives().is_empty()
    {
        return None;
    }
    let states = resources(&w.resources)?;
    let mut out = Destinations::new();
    let mut loans = 0;
    let mut views = 0;
    for (&name, &role) in inputs {
        let r = *states.get(name)?;
        if r.storage != ResourceStorage::Input {
            return None;
        }
        if matches!(role, Role::Owner(_)) {
            if r.liveness == LivenessState::Dead
                && r.ownership == OwnershipState::Unowned
                && matches!(&w.effects.may_free, Knowledge::Known(ids) if ids.contains(name))
            {
                out.insert(&r.name, D::Released);
            }
        } else {
            let d = restore(abi, w, r, role)?;
            loans += usize::from(matches!(d, D::Restored { .. }));
            views += usize::from(matches!(d, D::Restored { view: Some(_), .. }));
            out.insert(&r.name, d);
        }
    }
    if loans != w.borrow_restoration.len() || views != usize::from(abi.borrow_result().is_some()) {
        return None;
    }
    for r in &w.resources {
        for payload in &r.payloads {
            match &payload.state {
                SummaryMovePath::Moved => {}
                SummaryMovePath::Available {
                    pointer,
                    permission,
                } if matches!(inputs.get(&r.name), Some(Role::ResultStorage(_))) => {
                    let key = ResourcePayloadKey::new(payload.offset, payload.access);
                    let name = owner(&states, pointer, permission)?;
                    if out
                        .insert(
                            name,
                            D::Stored {
                                buffer: &r.name,
                                key,
                            },
                        )
                        .is_some()
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
    }
    for b in abi.results() {
        if scalar(b) || b.value().is_indirect_aggregate() {
            continue;
        }
        if matches!(b.value(), VirAbiValue::Slice { .. }) && views == 1 {
            continue;
        }
        let &[p, q] = b.result_slots() else {
            return None;
        };
        let name = owner(&states, pointer(&w.values, p)?, permission(&w.values, q)?)?;
        if b.interface().transfer != Transfer::Move
            || out
                .insert(
                    name,
                    D::Returned {
                        pointer: p,
                        permission: q,
                    },
                )
                .is_some()
        {
            return None;
        }
    }
    // The checked selection proof, not an absent result or a raw link, is
    // the evidence that the residual root travels in the selected member.
    let hit = matches!(
        partition,
        Partition::Selection {
            case: Case::Here | Case::ThereHit,
            ..
        }
    );
    let mut selected = false;
    for r in &w.resources {
        match r.name {
            ResourceName::Input { .. } if inputs.contains_key(&r.name) => {}
            ResourceName::Fresh(_) if r.storage == ResourceStorage::Heap => {}
            ResourceName::InductiveChild { parameter }
                if hit && r.storage == ResourceStorage::Input =>
            {
                let parent = &states.get(&root(parameter))?.name;
                if selected
                    || !matches!(inputs.get(parent), Some(Role::Owner(_)))
                    || !matches!(out.get(&r.name), Some(D::Returned { .. }))
                    || out.insert(parent, D::Carried { by: &r.name }).is_some()
                {
                    return None;
                }
                selected = true;
            }
            _ => return None,
        }
    }
    (selected == hit && out.len() == states.len()).then_some(out)
}

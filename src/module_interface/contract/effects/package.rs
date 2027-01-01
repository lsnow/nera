//! Collapse offsets only *after* checking the complete group, including the
//! indirect output buffer, separately for every normal world.
use super::*;
mod delivery;
use crate::predicate_logic::{LogicBudget, delivery::Equation};
use crate::verifier::summary::transition::StoredProduct;
#[cfg(test)]
mod tests;
use crate::verifier::summary::{
    FunctionSummary, ResourcePostState, SummaryAuthority, SummaryDomain, SummaryMovePath,
};
use crate::{
    AccessPermission, FreeCapability, LivenessState, OwnershipState, PermissionAvailability,
    VirAbiBinding, VirAbiSignature,
};

fn buffer(binding: &VirAbiBinding) -> Option<ResourceName> {
    let [slot, _] = binding.parameter_slots() else {
        return None;
    };
    binding
        .value()
        .is_indirect_aggregate()
        .then(|| ResourceName::Input {
            parameter: *slot as usize,
            payload_offsets: vec![],
        })
}
fn resource<'a>(
    states: &'a [ResourcePostState],
    name: &ResourceName,
) -> Option<&'a ResourcePostState> {
    let mut matches = states.iter().filter(|r| &r.name == name);
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}
fn offsets(layout: &HirLayout, parts: &[&HirLayout]) -> Option<Vec<Vec<u64>>> {
    if parts.is_empty() {
        return Some(vec![layout.fields.iter().map(|f| f.offset_bytes).collect()]);
    }
    if parts.len() != layout.fields.len() {
        return None;
    }
    let mut fields = vec![];
    for (base, component) in layout.fields.iter().zip(parts) {
        if base.offset_bytes.checked_add(component.size_bytes)? > layout.size_bytes {
            return None;
        }
        let row = component
            .fields
            .iter()
            .map(|f| base.offset_bytes.checked_add(f.offset_bytes))
            .collect::<Option<Vec<_>>>()?;
        fields.push(row);
    }
    Some(fields)
}
fn owners(
    states: &[ResourcePostState],
    root: &ResourceName,
    layout: &HirLayout,
    slots: &[Vec<u64>],
) -> Option<Vec<ResourceName>> {
    let storage = resource(states, root)?;
    if !storage.object_precise
        || storage.liveness != LivenessState::Live
        || storage.size != layout.size_bytes
        || storage.payloads.len() != slots.iter().map(Vec::len).sum::<usize>()
        || slots.is_empty()
        || slots.iter().any(Vec::is_empty)
    {
        return None;
    }
    let mut names = vec![];
    for &offset in slots.iter().flatten() {
        let payload = storage.payloads.iter().find(|p| p.offset == offset)?;
        let SummaryMovePath::Available {
            pointer,
            permission,
        } = &payload.state
        else {
            return None;
        };
        let Knowledge::Known(name) = &pointer.resource else {
            return None;
        };
        let member = resource(states, name)?;
        if pointer.offset.upper() != 0
            || pointer.domain != SummaryDomain::Allocation
            || pointer.slice_range.is_some()
            || pointer.access.is_none()
            || pointer
                .object_path
                .as_ref()
                .is_none_or(|p| !p.steps.is_empty() || Some(p.access) != pointer.access)
            || pointer.domain_path != pointer.object_path
            || pointer.resource != permission.resource
            || permission.authority != SummaryAuthority::Owner
            || permission.free != FreeCapability::Yes
            || permission.access != AccessPermission::Write
            || permission.availability != PermissionAvailability::Available
            || !matches!(permission.range,SummaryRange::Exact(r) if r.start()==0 && r.end()==member.size)
            || member.liveness != LivenessState::Live
            || member.ownership != OwnershipState::Owned
            || names.contains(name)
        {
            return None;
        }
        names.push(name.clone());
    }
    Some(names)
}

type Product = Vec<Vec<ResourceName>>;

/// Private evidence, before V4 erases the sealed groups. Each outcome has
/// its own physical originals, even for two indistinguishable returns.
pub(super) struct Checked {
    inputs: Product,
    outcomes: Vec<Product>,
    effects: ObservedEffects,
}

pub(super) fn prove(
    body: &FunctionSummary,
    (abi, product): (&VirAbiSignature, &StoredProduct),
    before: &[&HirLayout],
    after: Option<&HirLayout>,
    parts: &[&HirLayout],
    declaration: Option<&Equation>,
    budget: &mut LogicBudget,
) -> Option<Checked> {
    if abi.parameters().len() != before.len() || (!parts.is_empty() && after.is_none()) {
        return None;
    }
    if before.is_empty() || after.is_none() {
        if declaration.is_some() {
            return None;
        }
    } else if before.len() > 1 || !parts.is_empty() {
        budget.charge(1 + declaration?.sources.len()).ok()?;
    }
    let mut outcomes = Vec::new();
    let mut members = BTreeMap::new();
    let mut groups = vec![];
    for (i, (binding, layout)) in abi.parameters().iter().zip(before).enumerate() {
        let root = buffer(binding)?;
        let ResourceName::Input { parameter, .. } = &root else {
            return None;
        };
        let slots = offsets(layout, &[])?;
        product.agrees(binding, &slots)?;
        let owners = owners(&body.input_resources, &root, layout, &slots)?;
        for (field, name) in layout.fields.iter().zip(&owners) {
            let expected = ResourceName::Input {
                parameter: *parameter,
                payload_offsets: vec![field.offset_bytes],
            };
            if &expected != name || members.insert(expected, i as u32).is_some() {
                return None;
            }
        }
        groups.push((root, owners));
    }
    let inputs = members.keys().cloned().collect::<BTreeSet<_>>();
    let result = if let Some(layout) = after {
        let [binding] = abi.results() else {
            return None;
        };
        let slots = offsets(layout, parts)?;
        product.agrees(binding, &slots)?;
        Some((buffer(binding)?, layout, slots))
    } else {
        None
    };
    let Knowledge::Known(alternatives) = &body.normal_returns else {
        return None;
    };
    if alternatives.is_empty() || alternatives.iter().any(|a| a.worlds.is_empty()) {
        return None;
    }
    let project = |e: &SummaryEffects| {
        project_with_members(e, abi.parameters(), abi.results(), &members).ok()
    };
    // After product_abi checked each world against its own physical heap,
    // erase local fresh names *before* taking the public may-effect union.
    let separate = crate::verifier::summary::transition::separate_births(body, abi);
    let mut effects = if separate {
        result.as_ref()?;
        ObservedEffects {
            may_read: BTreeSet::new(),
            may_write: BTreeSet::new(),
            may_free: BTreeSet::new(),
        }
    } else {
        let Knowledge::Known(releases) = &body.effects.may_free else {
            return None;
        };
        if result.is_some() && !releases.is_empty()
            || result.is_none() && releases.iter().cloned().collect::<BTreeSet<_>>() != inputs
        {
            return None;
        }
        project(&body.effects)?
    };
    for world in alternatives.iter().flat_map(|a| &a.worlds) {
        // Compare *before* hiding members: an effect on one field cannot
        // cover an omitted effect on another field of the same parameter.
        let covered = |all: &Knowledge<Vec<SummaryFootprint>>,
                       one: &Knowledge<Vec<SummaryFootprint>>| {
            matches!((all,one),(Knowledge::Known(all),Knowledge::Known(one)) if one.iter().all(|event|all.contains(event)))
        };
        if separate {
            let local = project(&world.effects)?;
            if !local.may_free.is_empty() {
                return None;
            }
            effects.may_read.extend(local.may_read);
            effects.may_write.extend(local.may_write);
        } else if !covered(&body.effects.may_read, &world.effects.may_read)
            || !covered(&body.effects.may_write, &world.effects.may_write)
        {
            return None;
        }
        let states = &world.resources;
        for ((root, group), layout) in groups.iter().zip(before) {
            let old = resource(states, root)?;
            if !old.object_precise
                || old.payloads.len() != group.len()
                || old.liveness != LivenessState::Live
                || old.size != layout.size_bytes
                || !layout.fields.iter().all(|field| {
                    old.payloads.iter().any(|p| {
                        p.offset == field.offset_bytes && p.state == SummaryMovePath::Moved
                    })
                })
            {
                return None;
            }
        }
        let Knowledge::Known(frees) = &world.effects.may_free else {
            return None;
        };
        if let Some((root, layout, slots)) = &result {
            let output = owners(states, root, layout, slots)?;
            if !frees.is_empty() {
                return None;
            }
            if let Some(eq) = declaration {
                let rows = groups.iter().map(|(_, g)| g.as_slice()).collect::<Vec<_>>();
                eq.check(&rows, &output, budget)?;
            } else if groups.is_empty()
                && !output.iter().all(|n| matches!(n, ResourceName::Fresh(_)))
            {
                return None;
            }
            if !groups.is_empty() && output.iter().cloned().collect::<BTreeSet<_>>() != inputs {
                return None;
            }
            let mut leaves = output.into_iter();
            outcomes.push(
                slots
                    .iter()
                    .map(|g| leaves.by_ref().take(g.len()).collect())
                    .collect(),
            );
        } else {
            outcomes.push(vec![]);
            if frees.len() != inputs.len()
                || frees.iter().cloned().collect::<BTreeSet<_>>() != inputs
            {
                return None;
            }
            for name in &inputs {
                let member = resource(states, name)?;
                if member.liveness != LivenessState::Dead
                    || member.ownership != OwnershipState::Unowned
                {
                    return None;
                }
            }
        }
    }
    Some(Checked {
        inputs: groups.into_iter().map(|(_, g)| g).collect(),
        outcomes,
        effects,
    })
}

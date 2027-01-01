//! A closed segment reserves a *consumed* SSA token. Ordinary liveness
//! cannot tell that token from disposable history. Check the reservation
//! against the original constructor, never by searching for an equal value.
use super::*;

#[cfg(test)]
mod tests;

type Bindings = BTreeMap<PredicateHolder, PredicateBinding>;

fn reserved(state: &ResourceState, root: &InductiveInstance) -> Option<PredicateBinding> {
    let head = root.construction.step()?;
    let binding = head.binding?;
    let token = head
        .permission
        .with_availability(PermissionAvailability::Consumed);
    (root.folded
        && !root.stale
        && head.returned_root.is_none()
        && head.attached_to.is_none()
        && head.permission.availability() == PermissionAvailability::Available
        && state.value(binding.pointer)? == &AbstractValue::Pointer(head.pointer)
        && state.value(binding.permission)? == &AbstractValue::Permission(token))
        .then_some(binding)
}

// The call has already checked all spines through Base. While the result
// is suspended, only the two SSA coordinates of each framed root may change.
// Hidden constructors have no independent SSA bindings at all.
fn bindings(state: &ResourceState, frame: &PredicateLedger) -> Option<Bindings> {
    let actual = &state.predicates;
    if actual.inductive.len() != frame.inductive.len()
        || actual.sealed_inductive.len() != frame.sealed_inductive.len()
    {
        return None;
    }
    retained(state, frame)
}

// The unpacked continuation additionally contains the returned segment
// and, on a hit, the detached item. Inspect just the original frame there.
fn retained(state: &ResourceState, frame: &PredicateLedger) -> Option<Bindings> {
    let actual = &state.predicates;
    if actual.finite != frame.finite || actual.compositions != frame.compositions {
        return None;
    }
    let mut owners = BTreeSet::new();
    let mut coordinates = BTreeSet::new();
    let mut bindings = BTreeMap::new();
    for (&holder, original) in &frame.inductive {
        let current = actual.inductive.get(&holder)?;
        let head = current.construction.step()?;
        let binding = reserved(state, current)?;
        let mut unchanged = original.clone();
        unchanged.construction.step_mut()?.binding = Some(binding);
        if *current != unchanged
            || !owners.insert(head.allocation)
            || !coordinates.insert(binding.pointer)
            || !coordinates.insert(binding.permission)
        {
            return None;
        }
        bindings.insert(holder, binding);
    }
    for (id, node) in &frame.sealed_inductive {
        if actual.sealed_inductive.get(id)? != node {
            return None;
        }
        if let Some(step) = node.construction.step()
            && (step.binding.is_some() || !owners.insert(step.allocation))
        {
            return None;
        }
    }
    for value in state.values().values() {
        if let AbstractValue::Permission(p) = value
            && p.availability() != PermissionAvailability::Consumed
            && let AbstractProvenance::Known(id) = p.provenance()
            && owners.contains(&id)
        {
            return None;
        }
    }
    Some(bindings)
}

pub(super) fn check_bindings(
    before: &ResourceState,
    after: &ResourceState,
    frame: &PredicateLedger,
    coords: &Coordinates,
) -> Option<()> {
    let actual = bindings(after, frame)?;
    for (holder, binding) in bindings(before, frame)? {
        if *actual.get(&holder)? != coords.binding(binding)? {
            return None;
        }
    }
    Some(())
}

// Call substitution sees the suspended state and a read-only continuation,
// not the intervening CFG states. Compose the recorded edge operands only;
// do not re-run the generic projector or install any prediction.
pub(in crate::verifier::resource::inductive::extraction) fn continuation(
    suspended: &ResourceState,
    frame: &PredicateLedger,
    expected: &ResourceState,
    elimination: &Elimination,
) -> Option<()> {
    let mut carried = bindings(suspended, frame)?;
    for edge in elimination.edges() {
        let coords = edge.arguments()?.coordinates;
        for binding in carried.values_mut() {
            *binding = coords.binding(*binding)?;
        }
    }
    for (holder, binding) in &carried {
        if frame.inductive.get(holder)?.construction.step()?.binding != Some(*binding) {
            return None;
        }
    }
    (carried == retained(expected, frame)?).then_some(())
}

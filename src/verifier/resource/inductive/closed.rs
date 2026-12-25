//! Read-only responsibility audit. Follow concrete sealed token edges and stop
//! at opaque boundary responsibilities; never follow raw links or manufacture
//! interior authority. Do not retain a certificate across transfers.
use super::*;

pub(super) fn check(
    state: &ResourceState,
    root: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    // A window temporarily reserves the sole opaque package. Its ledger
    // identity survives, but a second opening, borrow, call or move cannot
    // use it as an independently closed package until every view is gone.
    if state.allocations.values().any(|a| a.cursor.is_some()) {
        return Err(InductiveCheckError::Resource(PredicateError::Borrowed));
    }
    check_ledger(state, root, budget)
}

/// Audit only. The cursor adapter checks view reservations separately; CFG
/// joins must also preserve their exact metadata and ordinary loan state.
pub(super) fn check_ledger(
    state: &ResourceState,
    root: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    let charge = |budget: &mut LogicBudget| {
        budget
            .charge(1)
            .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))
    };
    // Multi-position bodies may use this ledger only as one intact
    // opaque parameter, never as a concrete HeadTail decomposition.
    if root.definition.body.step.children.len() > 1
        && !matches!(root.construction, instance::Construction::Opaque(_))
    {
        return Err(resource(PredicateError::InvalidBinding));
    }
    let (_, pointee) = root
        .definition
        .body
        .opaque_root(&crate::vir::inductive_schema::Schema(&root.memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    let mut instances = BTreeSet::new();
    let mut allocations = BTreeSet::new();
    let mut permissions = BTreeSet::new();
    let mut slots = BTreeSet::new();
    let mut direct_parent = None;
    let mut current = root;
    loop {
        charge(budget)?;
        if !instances.insert(current.id) {
            return Err(resource(PredicateError::AliasedAuthority));
        }
        if current.definition != root.definition || current.memory != root.memory {
            return Err(resource(PredicateError::WrongDeclaration));
        }
        if !current.folded
            || current.opening.is_some()
            || matches!(current.construction, instance::Construction::OpaqueOpen(_))
        {
            return Err(resource(PredicateError::OpenBoundary));
        }
        if current.stale {
            return Err(resource(PredicateError::InvalidBinding));
        }
        if matches!(
            current.construction,
            instance::Construction::AnchoredTail { .. }
        ) {
            super::opaque::tail::check(state, current, budget)?;
        }
        if matches!(current.construction, instance::Construction::Opaque(_))
            && !current.witnesses.is_empty()
        {
            return Err(resource(PredicateError::InvalidBinding));
        }
        let Some(head) = current.construction.carrier() else {
            break;
        };
        if head.borrowing.is_some() {
            return Err(resource(PredicateError::Borrowed));
        }
        if !allocations.insert(head.allocation) {
            return Err(resource(PredicateError::AliasedAuthority));
        }
        let consumed = head
            .permission
            .with_availability(PermissionAvailability::Consumed);
        let attached = current.construction.step().and_then(|s| s.attached_to);
        match (head.binding, head.storage, attached) {
            (None, None, Some(parent)) if direct_parent == Some(parent) => {
                // Reached only via this parent's checked sealed edge. An
                // attached root cannot be exposed, moved or audited alone.
            }
            (Some(binding), None, None) => {
                if !permissions.insert(binding.permission) {
                    return Err(resource(PredicateError::AliasedAuthority));
                }
                if state.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
                    || state.value(binding.permission) != Some(&AbstractValue::Permission(consumed))
                {
                    return Err(resource(PredicateError::MissingAuthority));
                }
                if state.finite_carrier_claims(binding.permission) != 0 {
                    return Err(resource(PredicateError::AliasedAuthority));
                }
            }
            (None, Some((container, key)), None) => {
                if !slots.insert((container, key))
                    || state.finite_storage_claims(container, key) != 0
                {
                    return Err(resource(PredicateError::AliasedAuthority));
                }
                if !storage::owner_slot(current, key)
                    || state.allocation(container).is_none_or(|a| {
                        a.liveness() != LivenessState::Live
                            || !matches!(a.resource_payload(key), MovePathState::Available(p)
                                if p.pointer() == head.pointer && p.permission() == consumed)
                    })
                {
                    return Err(resource(PredicateError::MissingAuthority));
                }
            }
            _ => return Err(resource(PredicateError::MissingAuthority)),
        }
        if head.permission.availability() != PermissionAvailability::Available
            || check_node_owner(
                state,
                &current.memory,
                pointee,
                head.pointer,
                consumed,
                PermissionAvailability::Consumed,
            )
            .map_err(resource)?
                != head.allocation
        {
            return Err(resource(PredicateError::MissingAuthority));
        }
        // Opaque input records reserve an owner ABI carrier, not an opened
        // constructor. In the base case even that endpoint need not be initialized.
        if current.construction.step().is_some() {
            check_node_initialized(state, head.allocation).map_err(resource)?;
        }
        if state.finite_references_allocation(head.allocation) {
            return Err(resource(PredicateError::AliasedAuthority));
        }
        let Some(step) = current.construction.step() else {
            break;
        };
        direct_parent = Some(current.id);
        current = state
            .predicates
            .sealed_inductive
            .get(&step.tail)
            .filter(|child| child.id == step.tail)
            .ok_or(resource(PredicateError::InvalidBinding))?;
    }

    // Each record has exactly one ledger location. In particular a hidden
    // child must not also have an independent visible holder (even for bases).
    let mut seen = BTreeSet::new();
    let mut sealed_uses = BTreeMap::new();
    let mut opaque_origins = BTreeMap::new();
    let mut live_ids = BTreeSet::new();
    for (sealed_key, entry) in state
        .predicates
        .inductive
        .values()
        .map(|entry| (None, entry))
        .chain(
            state
                .predicates
                .sealed_inductive
                .iter()
                .map(|(id, entry)| (Some(*id), entry)),
        )
    {
        charge(budget)?;
        if !entry.valid_opaque_origin(state.next_predicate_scope) {
            return Err(resource(PredicateError::InvalidBinding));
        }
        live_ids.insert(entry.id);
        if let Some(origin) = entry.opaque_origin
            && opaque_origins.insert(origin, entry.id).is_some()
        {
            return Err(resource(PredicateError::AliasedAuthority));
        }
        if entry.folded
            && let Some(head) = entry.construction.step()
            && instances.contains(&head.tail)
        {
            *sealed_uses.entry(head.tail).or_insert(0usize) += 1;
        }
        if instances.contains(&entry.id) {
            if !seen.insert(entry.id) {
                return Err(resource(PredicateError::AliasedAuthority));
            }
            // Identity alone cannot authenticate a detached or outdated root
            // snapshot, nor an entry stored under a different hidden key.
            if sealed_key.is_some_and(|id| id != entry.id) || (entry.id == root.id && entry != root)
            {
                return Err(resource(PredicateError::InvalidBinding));
            }
        } else if entry.construction.carrier().is_some_and(|h| {
            allocations.contains(&h.allocation)
                || h.binding
                    .is_some_and(|b| permissions.contains(&b.permission))
                || h.storage.is_some_and(|slot| slots.contains(&slot))
                || h.storage
                    .is_some_and(|(container, _)| allocations.contains(&container))
        }) {
            return Err(resource(PredicateError::AliasedAuthority));
        }
    }
    if seen != instances {
        return Err(resource(PredicateError::InvalidBinding));
    }
    // A refreshed record may retain its entry obligation, but the retired
    // source generation must not remain visible or sealed anywhere else.
    if opaque_origins
        .iter()
        .any(|(origin, current)| origin != current && live_ids.contains(origin))
    {
        return Err(resource(PredicateError::AliasedAuthority));
    }
    for id in &instances {
        let expected = usize::from(state.predicates.sealed_inductive.contains_key(id));
        if sealed_uses.get(id).copied().unwrap_or(0) != expected {
            return Err(resource(PredicateError::AliasedAuthority));
        }
    }
    if allocations.is_empty() {
        return Ok(());
    }
    let overlaps = |provenance| match provenance {
        AbstractProvenance::Known(id) => allocations.contains(&id),
        AbstractProvenance::Unknown => true,
        _ => false,
    };
    for value in state.values.values() {
        charge(budget)?;
        if matches!(value, AbstractValue::Permission(p)
            if p.availability() != PermissionAvailability::Consumed && overlaps(p.provenance()))
        {
            return Err(resource(PredicateError::AliasedAuthority));
        }
    }
    if !state.loan_precision_losses.is_empty() {
        return Err(resource(PredicateError::Borrowed));
    }
    for loan in state.loans.values() {
        charge(budget)?;
        if (loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty())
            && overlaps(loan.provenance())
        {
            return Err(resource(PredicateError::Borrowed));
        }
    }
    for (container, allocation) in &state.allocations {
        charge(budget)?;
        for (key, payload) in allocation.object_state().resource_payloads() {
            charge(budget)?;
            if slots.contains(&(*container, *key)) && !allocations.contains(container) {
                continue;
            }
            if match payload {
                MovePathState::Moved => false,
                MovePathState::Unknown => true,
                MovePathState::Available(p) => {
                    allocations.contains(container) || overlaps(p.pointer().provenance())
                }
            } {
                return Err(resource(PredicateError::UnsupportedStorage));
            }
        }
    }
    Ok(())
}

/// Resource-only transport entrypoint. Keep logical errors out of ordinary
/// instruction consumers, but preserve exhaustion as a failed budget check.
pub(super) fn check_transport(
    state: &ResourceState,
    root: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), PredicateError> {
    root.memory
        .validate()
        .map_err(|_| PredicateError::InvalidDefinition)?;
    check(state, root, budget).map_err(|error| match error {
        InductiveCheckError::Resource(error) => error,
        InductiveCheckError::Definition(DefinitionError::Budget)
        | InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget)) => {
            PredicateError::Budget
        }
        InductiveCheckError::Definition(_) => PredicateError::InvalidDefinition,
        _ => PredicateError::InvalidBinding,
    })
}

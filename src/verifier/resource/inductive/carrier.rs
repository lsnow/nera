//! SSA ownership transport, separate from constructor logic and cleanup.
//! Pointer equality can select a new raw view only after the unique permission
//! carrier has been identified. It cannot recreate a lost linear binding.
use super::*;

pub(super) fn check_rebinding(
    input: &ResourceState,
    holder: PredicateHolder,
    parent: &InductiveInstance,
    proposed: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<(), PredicateError> {
    if !parent.folded {
        return Err(PredicateError::OpenBoundary);
    }
    if parent.stale {
        return Err(PredicateError::InvalidBinding);
    }
    check_binding(input, holder, parent, proposed)?;
    super::closed::check_transport(input, parent, budget)
}

pub(super) fn check_open_carrier(
    input: &ResourceState,
    holder: PredicateHolder,
    parent: &InductiveInstance,
    proposed: PredicateBinding,
) -> Result<(), PredicateError> {
    if parent.folded {
        return Err(PredicateError::OpenBoundary);
    }
    if parent.branch() != Some(BranchId::Step) {
        return Err(PredicateError::InvalidBinding);
    }
    check_binding(input, holder, parent, proposed)?;
    let head = parent.construction.carrier().unwrap();
    let binding = head.binding.unwrap();
    parent
        .memory
        .validate()
        .map_err(|_| PredicateError::InvalidDefinition)?;
    let shape = parent
        .definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&parent.memory),
            &mut LogicBudget::default(),
        )
        .map_err(|_| PredicateError::InvalidDefinition)?;
    let mut candidate = input.clone();
    candidate.predicates.inductive.remove(&holder);
    *candidate
        .value_mut(binding.permission)
        .ok_or(PredicateError::MissingAuthority)? = AbstractValue::Permission(head.permission);
    check_head_owner(&candidate, &parent.memory, shape.pointee, proposed)?;
    Ok(())
}

// Binding is checked separately from the closed subtree or open head facts.
fn check_binding(
    input: &ResourceState,
    holder: PredicateHolder,
    parent: &InductiveInstance,
    proposed: PredicateBinding,
) -> Result<(), PredicateError> {
    if input.predicates.inductive.get(&holder) != Some(parent) {
        return Err(PredicateError::InvalidBinding);
    }
    let sealed = parent.folded;
    let head = parent
        .construction
        .carrier()
        .ok_or(PredicateError::InvalidBinding)?;
    if head.storage.is_some() {
        return Err(PredicateError::UnsupportedStorage);
    }
    let binding = head.binding.ok_or(PredicateError::MissingAuthority)?;
    if !sealed && parent.opening.is_none() {
        return Err(PredicateError::InvalidBinding);
    }
    let availability = if sealed {
        PermissionAvailability::Consumed
    } else {
        PermissionAvailability::Available
    };
    // A copied consumed permission has the same abstract value but is not the
    // current carrier. Only the ordinary PermissionMove hook can change it.
    if proposed.permission != binding.permission
        || input.value(proposed.pointer) != Some(&AbstractValue::Pointer(head.pointer))
        || input.value(binding.permission)
            != Some(&AbstractValue::Permission(
                head.permission.with_availability(availability),
            ))
    {
        return Err(PredicateError::MissingAuthority);
    }
    if input.inductive_carrier_claims(binding.permission) != 1
        || input.finite_carrier_claims(binding.permission) != 0
    {
        return Err(PredicateError::AliasedAuthority);
    }
    Ok(())
}

impl ResourceState {
    /// Observe an address from the current visible closed carrier. This does
    /// not expose its permission or any interior allocation. Invalid/hidden
    /// carriers fall back to the ordinary authority check, which rejects them.
    pub(in crate::verifier) fn inductive_root_address(
        &self,
        memory: &VirMemorySchema,
        access: VirMemoryAccess,
        binding: PredicateBinding,
    ) -> Option<AbstractPointer> {
        if let Some(pointer) = super::boundary::borrowed::address(self, memory, access, binding) {
            return Some(pointer);
        }
        if let Some(pointer) = self.inductive_borrow_address(memory, access, binding) {
            return Some(pointer);
        }
        let (holder, parent) = self.predicates.inductive.iter().find(|(_, parent)| {
            parent
                .construction
                .carrier()
                .is_some_and(|head| head.binding == Some(binding))
        })?;
        let head = parent.construction.carrier()?;
        if &parent.memory != memory || head.pointer.memory_access() != Some(access) {
            return None;
        }
        check_rebinding(self, *holder, parent, binding, &mut LogicBudget::default()).ok()?;
        Some(head.pointer)
    }

    pub(in crate::verifier) fn inductive_carrier_claims(&self, source: VirValueId) -> usize {
        self.predicates
            .inductive
            .values()
            .chain(self.predicates.sealed_inductive.values())
            .filter(|i| {
                i.construction
                    .carrier()
                    .and_then(|s| s.binding)
                    .is_some_and(|b| b.permission == source)
            })
            .count()
    }

    pub(in crate::verifier::resource) fn inductive_carrier_reserved(
        &self,
        value: VirValueId,
    ) -> bool {
        self.predicates
            .inductive
            .values()
            .chain(self.predicates.sealed_inductive.values())
            .any(|i| {
                i.construction
                    .carrier()
                    .and_then(|s| s.binding)
                    .is_some_and(|b| b.permission == value || b.pointer == value)
            })
    }

    /// Reassign the unique carrier without changing the package/opening IDs or
    /// tail disposition. Runtime transfer consumes the source and uses the
    /// returned mode for the destination. All rejection paths precede mutation.
    pub(in crate::verifier::resource) fn move_inductive_carrier(
        &mut self,
        source: VirValueId,
        destination: VirValueId,
    ) -> Result<PredicateCarrierMove, PredicateError> {
        match self.inductive_carrier_claims(source) {
            0 => return Ok(PredicateCarrierMove::Untracked),
            1 => {}
            _ => return Err(PredicateError::AliasedAuthority),
        }
        let Some((&holder, parent)) = self.predicates.inductive.iter().find(|(_, i)| {
            i.construction
                .carrier()
                .and_then(|s| s.binding)
                .is_some_and(|b| b.permission == source)
        }) else {
            // A hidden child's carrier is not an independent package move.
            return Err(PredicateError::UnsupportedStorage);
        };
        if source == destination
            || self.values.contains_key(&destination)
            || self.inductive_carrier_reserved(destination)
            || self.finite_carrier_claims(destination) != 0
        {
            return Err(PredicateError::HolderOccupied);
        }
        let binding = parent.construction.carrier().unwrap().binding.unwrap();
        let mode = if parent.folded {
            if super::boundary::borrowed::is_borrowed(parent) {
                super::boundary::borrowed::audit(self, holder)?;
            } else {
                check_rebinding(self, holder, parent, binding, &mut LogicBudget::default())?;
            }
            PredicateCarrierMove::Sealed
        } else {
            // Logical snapshots may be stale after editing/freeing a child;
            // they do not remove the live head's independent cleanup duty.
            check_open_carrier(self, holder, parent, binding)?;
            PredicateCarrierMove::Opened
        };
        self.predicates
            .inductive
            .get_mut(&holder)
            .unwrap()
            .construction
            .carrier_mut()
            .unwrap()
            .binding
            .as_mut()
            .unwrap()
            .permission = destination;
        Ok(mode)
    }

    pub(in crate::verifier::resource) fn project_inductive_carriers(
        &self,
        ledger: &mut PredicateLedger,
        remapper: &ExpressionRemapper,
        renames: &[(VirValueId, VirValueId)],
    ) {
        let mut sources = BTreeMap::new();
        let mut targets = BTreeMap::new();
        for &(source, target) in renames {
            sources
                .entry(source)
                .and_modify(|entry| *entry = None)
                .or_insert(Some(target));
            *targets.entry(target).or_insert(0usize) += 1;
        }
        let unique = |source: VirValueId| {
            sources
                .get(&source)
                .copied()
                .flatten()
                .filter(|target| targets.get(target) == Some(&1))
        };
        for parent in ledger
            .inductive
            .values_mut()
            .chain(ledger.sealed_inductive.values_mut())
        {
            super::checked_borrow::open::project(self, parent, unique);
            // Project only the authenticated result SSA, never search for
            // an address-equal replacement. The original binding must still
            // pass all carrier checks below, including unique permission flow.
            let returned = parent.construction.step_mut().and_then(|step| {
                step.returned_root = step
                    .returned_root
                    .filter(|id| self.value(*id) == Some(&AbstractValue::Pointer(step.pointer)))
                    .and_then(unique);
                step.returned_root
            });
            let opened_permission = match &parent.construction {
                instance::Construction::OpaqueOpen(view) => Some(view.permission()),
                _ => None,
            };
            let Some(head) = parent.construction.carrier_mut() else {
                continue;
            };
            // Active closed-package loans do not cross CFG projections yet.
            // Retain the responsibility but prevent a stale SSA reservation
            // from authorizing observation or restoration after renaming.
            parent.stale |= head.borrowing.is_some();
            head.binding = head.binding.and_then(|binding| {
                let Some(AbstractValue::Permission(permission)) =
                    self.value(binding.permission).copied()
                else {
                    return None;
                };
                let expected = if parent.folded {
                    PermissionAvailability::Consumed
                } else {
                    permission.availability()
                };
                if self.inductive_carrier_claims(binding.permission) != 1
                    || self.finite_carrier_claims(binding.permission) != 0
                    || self.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
                    || permission
                        != opened_permission
                            .unwrap_or_else(|| head.permission.with_availability(expected))
                    || expected == PermissionAvailability::MaybeConsumed
                {
                    return None;
                }
                Some(PredicateBinding {
                    pointer: if sources.contains_key(&binding.pointer) {
                        unique(binding.pointer)?
                    } else {
                        returned?
                    },
                    permission: unique(binding.permission)?,
                })
            });
            head.pointer = remapper.pointer(head.pointer);
        }
    }
}

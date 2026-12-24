//! Adapts already admitted predicate guarantees to typed memory cells.
//! Callers establish either an ABI premise or a checked induction premise.
//! No allocation, initialization, permission or scalar identity is created here.
use super::*;

impl PredicateDefinition {
    pub(super) fn plain_link_group(&self) -> bool {
        !self.links.is_empty()
            && self.logic == Default::default()
            && self.logical_prefixes.is_empty()
            && self.initialized_prefixes.is_empty()
            && self.resource_fields.iter().all(Vec::is_empty)
    }
}

impl PredicateInstance {
    // A change of order or declaration is a new proof of the entire group,
    // not a coercion. Exclude hidden witnesses, stored owners, lending and
    // nonuniform layouts. No old facts survive as premises of the new fold.
    pub(super) fn can_relink_to(&self, next: &PredicateDefinition) -> bool {
        let old = &self.definition;
        !self.folded
            && !self.dropping
            && self.borrowed_by.is_empty()
            && old.module == next.module
            && (old.id != next.id || old == next)
            && old.plain_link_group()
            && next.plain_link_group()
            && old.resources == next.resources
            && old.linked_types == next.linked_types
            && old
                .linked_types
                .iter()
                .all(|t| Some(t) == old.linked_types.first())
    }

    pub(super) fn same_owner_group(&self, new: &[SealedResource]) -> bool {
        self.resources.first() == new.first()
            && self.resources.len() == new.len()
            && self.resources.iter().all(|r| {
                r.permission.authority() == PermissionAuthority::Owner
                    && r.carrier.is_some()
                    && r.storage.is_none()
                    && new.contains(r)
            })
    }
}

impl ResourceState {
    // Only a fresh function-entry premise can seed unknown raw cells. The
    // ordinary fold path (including actual call results) must observe them.
    pub(super) fn install_group_links(
        &mut self,
        definition: &PredicateDefinition,
        ids: &[AbstractAllocationId],
    ) -> Result<(), PredicateError> {
        for link in &definition.links {
            let pointer = match link.target {
                None => AbstractPointer::null(),
                Some(index) => AbstractPointer::new(
                    AbstractProvenance::Known(
                        *ids.get(index as usize)
                            .ok_or(PredicateError::InvalidBinding)?,
                    ),
                    U64Interval::exact(0),
                    GuaranteedAlignment::one(),
                )
                .with_domain(crate::VirPointerDomain::Unknown),
            };
            let range = ByteRange::from_start_and_length(link.offset, 8)
                .map_err(|_| PredicateError::InvalidDefinition)?;
            let allocation = self
                .allocations
                .get_mut(
                    ids.get(link.source as usize)
                        .ok_or(PredicateError::InvalidBinding)?,
                )
                .ok_or(PredicateError::MissingAuthority)?;
            if allocation.address_content(range, link.access).is_none() {
                allocation.record_address_content(range, link.access, pointer);
            }
        }
        Ok(())
    }

    pub(super) fn group_links_hold(
        &self,
        definition: &PredicateDefinition,
        resources: &[SealedResource],
    ) -> bool {
        definition.links.is_empty()
            || (resources.len() == definition.resources.len()
                && resources
                    .iter()
                    .all(|r| r.permission.authority() == PermissionAuthority::Owner)
                && definition.links.iter().all(|link| {
                    let Some(source) = resources.get(link.source as usize) else {
                        return false;
                    };
                    let Ok(range) = ByteRange::from_start_and_length(link.offset, 8) else {
                        return false;
                    };
                    let Some(pointer) = self
                        .allocation(source.allocation)
                        .and_then(|a| a.address_content(range, link.access))
                    else {
                        return false;
                    };
                    match link.target {
                        None => pointer.is_exact_null(),
                        Some(index) => resources.get(index as usize).is_some_and(|r| {
                            pointer.provenance() == AbstractProvenance::Known(r.allocation)
                                && pointer.offset_bytes().exact_value() == Some(0)
                        }),
                    }
                }))
    }

    pub(super) fn assume_predicate_scalar_bounds(
        &mut self,
        definition: &PredicateDefinition,
        allocations: &[AbstractAllocationId],
    ) -> Result<(), PredicateError> {
        if allocations.len() != definition.resources.len() {
            return Err(PredicateError::InvalidBinding);
        }
        for bound in &definition.scalar_constraints {
            let range = ByteRange::from_start_and_length(bound.offset_bytes, 8)
                .map_err(|_| PredicateError::InvalidDefinition)?;
            let allocation = self
                .allocations
                .get_mut(
                    allocations
                        .get(bound.resource)
                        .ok_or(PredicateError::InvalidDefinition)?,
                )
                .ok_or(PredicateError::MissingAuthority)?;
            if allocation.liveness() != LivenessState::Live
                || allocation.initialization().classify(range) != InitializationClass::Initialized
                || !allocation.valid_value_bytes().contains(range)
            {
                return Err(PredicateError::UnprovedRepresentation);
            }
            // Clauses on one typed cell are intersected, never overwritten by
            // the last clause. The loop head has already forgotten old values.
            let (lower, upper) = definition
                .scalar_constraints
                .iter()
                .filter(|other| {
                    other.resource == bound.resource
                        && other.offset_bytes == bound.offset_bytes
                        && other.access == bound.access
                })
                .fold((bound.lower, bound.upper), |(lower, upper), other| {
                    (lower.max(other.lower), upper.min(other.upper))
                });
            let declared =
                U64Interval::new(lower, upper).map_err(|_| PredicateError::InvalidDefinition)?;
            let value = match allocation.scalar_content(range, bound.access) {
                Some(AbstractValue::U64(actual)) => actual
                    .intersection(declared)
                    .ok_or(PredicateError::UnprovedRepresentation)?,
                Some(_) => return Err(PredicateError::InvalidBinding),
                None => declared,
            };
            let origin = allocation.scalar_origin(range, bound.access);
            allocation.record_scalar_content(range, bound.access, AbstractValue::U64(value));
            if let Some(origin) = origin {
                allocation.set_scalar_origin(range, bound.access, origin);
            }
        }
        Ok(())
    }
}

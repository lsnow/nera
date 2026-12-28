//! Read folded finite records in declaration order. A reserved payload is
//! checked at its original, typed slot, not by searching the heap for a match.
use super::super::{
    algebra::{self, Carrier, Failure, Owner, ResourceFootprint, Seal},
    whole,
};
use super::*;
use crate::{VirMemorySchema, predicate_logic::LogicBudget};
mod product;
mod regroup;

impl ResourceState {
    pub(in crate::verifier::resource) fn finite_footprint(
        &self,
        memory: &VirMemorySchema,
        out: &mut ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        for (&holder, instance) in &self.predicates.finite {
            algebra::charge(b, 1 + instance.resources.len())?;
            if !instance.folded
                || instance.logic_scope.is_some()
                || instance.resources.is_empty()
                || instance.definition.resources.len() != instance.resources.len()
                || !self.predicate_representation_valid(instance)
            {
                return Err(Failure::Storage);
            }
            for (index, r) in instance.resources.iter().enumerate() {
                let id = r.allocation;
                let (storage, key) = r.storage.ok_or(Failure::Unsupported)?;
                let element = r.pointer.memory_access().ok_or(Failure::Storage)?;
                if whole::check_node_owner(
                    self,
                    memory,
                    element,
                    r.pointer,
                    r.permission,
                    PermissionAvailability::Available,
                ) != Ok(id)
                    || whole::check_exclusive_except_storage(self, id, None, r.pointer, r.storage)
                        .is_err()
                {
                    return Err(Failure::Source(id));
                }
                let AbstractByteRange::Exact(bytes) = r.permission.range() else {
                    return Err(Failure::Range(id));
                };
                out.insert(
                    id,
                    Owner {
                        element,
                        bytes,
                        carrier: Carrier::Stored(storage, key),
                        seal: Seal::Finite {
                            holder,
                            module: instance.definition.module,
                            predicate: instance.definition.id,
                            index,
                        },
                        groups: BTreeMap::new(),
                    },
                )?;
            }
        }
        Ok(())
    }
}

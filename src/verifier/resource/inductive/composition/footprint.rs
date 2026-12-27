//! A closed forest is not a flat bag. Preserve the generation of each
//! attachment, including edges whose two allocations did not move.
use super::*;
use crate::verifier::resource::algebra::{self, Carrier, Failure, Owner, ResourceFootprint, Seal};

impl ResourceState {
    pub(in crate::verifier::resource) fn forest_footprint(
        &self,
        out: &mut ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        let nodes = &self.predicates.compositions;
        if nodes.is_empty() {
            return Ok(());
        }
        factory::check_packed(self, b).map_err(|e| {
            if e == E::Budget {
                Failure::Budget
            } else {
                Failure::Generation
            }
        })?;
        self.forest_rows(out, b)
    }

    /// Project a forest already checked at this exact application boundary.
    /// Not a replacement for `check_packed` on a proposed or edited state.
    pub(in crate::verifier::resource) fn forest_rows(
        &self,
        out: &mut ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        let nodes = &self.predicates.compositions;
        algebra::charge(b, nodes.len())?;
        let parents = nodes
            .values()
            .map(|n| (n.id, n.allocation))
            .collect::<BTreeMap<_, _>>();
        for (&holder, n) in nodes {
            let carrier = match (n.parent, n.storage, n.binding) {
                (Some((generation, field)), None, _) => Carrier::Attached {
                    parent: *parents.get(&generation).ok_or(Failure::Generation)?,
                    generation,
                    field,
                },
                (None, Some((storage, key)), None) => Carrier::Stored(storage, key),
                (None, None, Some(binding)) => Carrier::Direct(binding),
                _ => return Err(Failure::Unsupported),
            };
            let AbstractByteRange::Exact(bytes) = n.permission.range() else {
                return Err(Failure::Range(n.allocation));
            };
            out.insert(
                n.allocation,
                Owner {
                    element: n.pointer.memory_access().ok_or(Failure::Storage)?,
                    bytes,
                    carrier,
                    seal: Seal::Recursive {
                        holder,
                        module: n.declaration.module,
                        predicate: n.declaration.declaration,
                        generation: n.id,
                    },
                    groups: BTreeMap::new(),
                },
            )?;
        }
        Ok(())
    }
}

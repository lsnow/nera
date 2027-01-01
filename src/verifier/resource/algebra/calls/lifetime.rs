//! A stored product with one empty side is not a permutation. Take the
//! difference of the two physical owner domains, keeping the buffer live.
use super::*;
use crate::verifier::summary::{
    self, SummaryValue,
    audit::{ResourceSubstitution, WorldInstantiation},
};
use boundary::{Buffer, Inputs, Role};

#[cfg(test)]
mod tests;

/// Constructed at the matched instruction, not from the audit's substitutions.
pub(crate) struct Lifetime<'a> {
    pub transfer: crate::verifier::cfg::IndirectTransfer<'a>,
    pub arguments: &'a [VirValueId],
    pub results: &'a [VirValue],
    pub site: u64,
    pub abi: &'a crate::VirAbiSignature,
    pub memory: &'a VirMemorySchema,
}

impl Lifetime<'_> {
    pub(crate) fn check(
        &self,
        callee: &crate::FunctionVerification,
        worlds: &[WorldInstantiation],
        b: &mut LogicBudget,
    ) -> Check<()> {
        let (inputs, exits) =
            boundary::project_product(callee.summary(), self.abi, callee.cfg().returns())
                .map_err(E::Boundary)?;
        let [result] = self.abi.results() else {
            return Err(E::Unsupported);
        };
        let create = result.value().is_indirect_aggregate();
        let (binding, role) = match (create, self.abi.parameters()) {
            (true, []) => (result, Role::ResultStorage(0)),
            (false, [arg]) => (arg, Role::ArgumentStorage(0)),
            _ => return Err(E::Unsupported),
        };
        // A stored input can refute a private exit through an entry-cell
        // equation. A no-argument factory has no such input: account for
        // every birth, even when two exits return the same contents.
        if exits
            .iter()
            .any(|o| !o.guard.is_empty() || o.partition != Partition::Ordinary)
        {
            return Err(E::Unsupported);
        }
        let before = self.transfer.before;
        let outcomes = self.transfer.outcomes;
        let selected =
            boundary::selected(&exits, self.transfer.exits, worlds).ok_or(E::Unpaired)?;
        if (create && exits.len() != selected.len())
            || outcomes.len() != selected.len()
            || self.arguments.len() != self.abi.physical().parameters.len()
            || !self
                .results
                .iter()
                .map(|v| v.ty)
                .eq(self.abi.physical().results.iter().copied())
        {
            return Err(E::Unpaired);
        }
        let buffer =
            Buffer::bind(binding, create, self.arguments, before, self.memory).ok_or(E::Storage)?;
        let product =
            boundary::StoredProduct::compile(callee.summary(), self.abi).ok_or(E::Storage)?;
        if !create {
            product.check(&buffer, before).ok_or(E::Storage)?;
        }
        let &[p, q] = binding.parameter_slots() else {
            return Err(E::Storage);
        };
        let port = PredicateBinding {
            pointer: self.arguments[p as usize],
            permission: self.arguments[q as usize],
        };
        let mut input = capture(before, self.memory, b)?;
        input.buffers.insert(buffer.id, port.permission);
        let domain = Domain {
            buffer,
            role,
            port,
            inputs,
            input,
            site: self.site,
        };
        for ((exit, after), observed) in selected.into_iter().zip(outcomes).zip(worlds) {
            let pair = Pair {
                before,
                after,
                args: self.arguments,
                results: self.results,
            };
            if create {
                product.check(&domain.buffer, after).ok_or(E::Storage)?;
            }
            let output = capture(after, self.memory, b)?;
            domain.compare(&pair, exit, output, observed, b)?;
        }
        Ok(())
    }
}

struct Domain<'a> {
    buffer: Buffer,
    role: Role,
    port: PredicateBinding,
    inputs: Inputs<'a>,
    input: ResourceFootprint,
    site: u64,
}

impl Domain<'_> {
    fn compare(
        &self,
        pair: &Pair<'_>,
        o: &Outcome<'_>,
        mut output: ResourceFootprint,
        observed: &WorldInstantiation,
        b: &mut LogicBudget,
    ) -> Check<()> {
        let buf = &self.buffer;
        let create = self.role == Role::ResultStorage(0);
        let mut rows = BTreeMap::new();
        pair.storage(buf, self.role, &self.inputs, o, &mut rows)
            .ok_or(E::Storage)?;
        let (_, returned) = pair.buffer(buf.id, self.port, buf.returned as u32)?;
        output.buffers.insert(buf.id, returned);
        if !self.input.loans.is_empty() || !output.loans.is_empty() {
            return Err(E::Unsupported);
        }
        let (full, empty, ledger) = if create {
            (pair.after, pair.before, &output)
        } else {
            (pair.before, pair.after, &self.input)
        };
        let stored = full.allocation(buf.id).ok_or(E::Storage)?;
        let vacant = empty.allocation(buf.id).ok_or(E::Storage)?;
        let mut pieces = BTreeSet::new();
        let mut released = BTreeSet::new();
        charge(b, 1 + buf.slots.len())?;
        for (index, (&key, &element)) in buf.slots.iter().enumerate() {
            let MovePathState::Available(payload) = stored.resource_payload(key) else {
                return Err(E::Storage);
            };
            let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                return Err(E::Storage);
            };
            let owner = ledger.owners.get(&id).ok_or(E::Source(id))?;
            if vacant.resource_payload(key) != MovePathState::Moved
                || owner.element != element
                || owner.carrier != Carrier::Stored(buf.id, key)
                || !matches!(owner.seal, Seal::Finite { .. })
                || payload.pointer().memory_access() != Some(element)
                || payload.permission().availability() != PermissionAvailability::Consumed
                || !pieces.insert(id)
            {
                return Err(E::Storage);
            }
            let name = if create {
                let name = Name::Fresh(index);
                if pair.before.allocation(id).is_some()
                    || summary::fresh_id(self.site, o.world.return_evidence, index) != Some(id)
                    || o.destinations.get(&name)
                        != Some(&Destination::Stored {
                            buffer: &buf.name(vec![]),
                            key,
                        })
                {
                    return Err(E::Destination(id));
                }
                name
            } else {
                let name = buf.name(vec![key.offset_bytes()]);
                let retired = pair.after.allocation(id).ok_or(E::Release(id))?;
                if self.inputs.get(&name) != Some(&Role::Owner(0))
                    || o.destinations.get(&name) != Some(&Destination::Released)
                    || retired.liveness() != LivenessState::Dead
                    || retired.ownership() != OwnershipState::Unowned
                    || retired.size_bytes() != owner.bytes.end()
                {
                    return Err(E::Release(id));
                }
                released.insert(name.clone());
                name
            };
            if rows.insert(name, id).is_some() {
                return Err(E::Duplicate(id));
            }
        }
        // No extra allocation, surviving retired seal or unrelated changed
        // owner. Check this outside the substitution and visible frame DTO.
        let none = BTreeSet::new();
        let fresh = if create { &pieces } else { &none };
        let (small, large) = if create {
            (&self.input, &output)
        } else {
            (&output, &self.input)
        };
        if small.owners.len() + pieces.len() != large.owners.len()
            || small
                .owners
                .iter()
                .any(|(id, row)| pieces.contains(id) || large.owners.get(id) != Some(row))
        {
            return Err(E::Effect);
        }
        let participants = rows.values().copied().collect();
        pair.frame(&participants, &self.input, &output, fresh)?;
        let resources = Self::resources(pair, o, &rows, &released, b)?;
        let results = pair
            .results
            .iter()
            .map(|v| pair.after.value(v.id).copied().ok_or(E::Storage))
            .collect::<Check<Vec<_>>>()?;
        for (value, mapping) in results.iter().zip(&o.world.values) {
            match (value, &mapping.value) {
                (AbstractValue::Permission(_), SummaryValue::Permission(_)) => {}
                // Entry contents can refine an imprecise formal interval.
                // The exact installed value must still match the audit below.
                (AbstractValue::U64(x), SummaryValue::Word { interval, .. })
                    if !create && interval.contains(x.lower()) && interval.contains(x.upper()) => {}
                _ => return Err(E::Unpaired),
            }
        }
        let actual = WorldInstantiation {
            alternative: o.alternative,
            return_evidence: o.world.return_evidence,
            guard: vec![],
            entry_links: vec![],
            exit_links: o.world.links.clone(),
            effects: o.world.effects.clone(),
            resources,
            results,
        };
        if &actual != observed {
            return Err(E::Unpaired);
        }
        Ok(())
    }

    fn resources(
        pair: &Pair<'_>,
        o: &Outcome<'_>,
        rows: &BTreeMap<Name, Id>,
        released: &BTreeSet<Name>,
        b: &mut LogicBudget,
    ) -> Check<Vec<ResourceSubstitution>> {
        let effects = &o.world.effects;
        let (Known(read), Known(write), Known(free)) =
            (&effects.may_read, &effects.may_write, &effects.may_free)
        else {
            return Err(E::Effect);
        };
        charge(b, rows.len() + read.len() + write.len() + free.len())?;
        if rows.len() != o.destinations.len()
            || free.len() != released.len()
            || free.iter().cloned().collect::<BTreeSet<_>>() != *released
        {
            return Err(E::Effect);
        }
        for access in read.iter().chain(write) {
            let id = *rows.get(&access.resource).ok_or(E::Effect)?;
            let SummaryRange::Exact(range) = access.range else {
                return Err(E::Effect);
            };
            if range.is_empty()
                || range.end() > pair.after.allocation(id).ok_or(E::Effect)?.size_bytes()
            {
                return Err(E::Range(id));
            }
        }
        rows.iter()
            .map(|(name, &allocation)| {
                let a = pair.after.allocation(allocation).ok_or(E::Storage)?;
                let spec = o
                    .world
                    .resources
                    .iter()
                    .find(|r| &r.name == name)
                    .ok_or(E::Storage)?;
                if a.size_bytes() != spec.size
                    || a.ownership() != spec.ownership
                    || a.liveness() != spec.liveness
                    || (matches!(name, Name::Fresh(_))
                        && (a.region() != spec.region
                            || a.alignment().bytes() != spec.alignment
                            || a.initialization() != &spec.initialization
                            || a.valid_value_bytes() != &spec.validity))
                {
                    return Err(E::Storage);
                }
                Ok(ResourceSubstitution {
                    formal: name.clone(),
                    allocation,
                    base: 0,
                    size: a.size_bytes(),
                })
            })
            .collect()
    }
}

//! Reconstruct the transport domain from this call, before consulting the
//! observation. A diagnostic row can disagree with a transfer, not define it.
use super::*;
use crate::verifier::summary::{
    FunctionSummary,
    audit::{ResourceSubstitution, WorldInstantiation},
};
use boundary::{Buffer, Role, Transition};

#[cfg(test)]
mod tests;

/// Derive the next coordinate from the instruction and the installed
/// exits, not from the evidence number or result in a diagnostic row.
pub(super) struct Coverage {
    pending: BTreeMap<VirLocation, std::collections::VecDeque<(usize, usize, usize)>>,
}

impl Coverage {
    pub(super) fn new(
        program: &crate::ResolvedVirUnit<'_>,
        report: &crate::ProgramVerification,
        callee: VirFunctionId,
    ) -> Check<Self> {
        let mut pending = BTreeMap::new();
        for f in program.validated().runtime().functions {
            for block in &f.blocks {
                for (i, inst) in block.instructions.iter().enumerate() {
                    let VirInstruction::Call { target, .. } = &inst.instruction else {
                        continue;
                    };
                    if program.runtime().call_target_id(target) != Some(callee) {
                        continue;
                    }
                    let cfg = report
                        .functions()
                        .get(&f.id)
                        .and_then(|v| v.cfg().block(block.id))
                        .ok_or(E::Unpaired)?;
                    let pre = if i == 0 || !cfg.entry_conditional_state().is_reachable() {
                        cfg.entry_conditional_state()
                    } else {
                        cfg.instruction_conditional_states()
                            .get(i - 1)
                            .ok_or(E::Unpaired)?
                    };
                    if !pre.is_precise() {
                        return Err(E::Unpaired);
                    }
                    let site = VirLocation::Instruction {
                        function: f.id,
                        block: block.id,
                        ordinal: i as u64,
                    };
                    let mut rows = std::collections::VecDeque::new();
                    for case in 0..pre.cases().len() {
                        let exits = cfg.indirect_exits(i, case).ok_or(E::Unpaired)?;
                        rows.extend(
                            exits
                                .iter()
                                .enumerate()
                                .map(|(ordinal, &exit)| (case, ordinal, exit)),
                        );
                    }
                    pending.insert(site, rows);
                }
            }
        }
        Ok(Self { pending })
    }

    pub(super) fn take(&mut self, site: VirLocation, case: usize) -> Check<(usize, usize)> {
        let (expected, ordinal, exit) = self
            .pending
            .get_mut(&site)
            .and_then(|rows| rows.pop_front())
            .ok_or(E::Unpaired)?;
        if case != expected {
            return Err(E::Unpaired);
        }
        Ok((ordinal, exit))
    }
    pub(super) fn finish(self) -> Check<()> {
        if self.pending.values().any(|r| !r.is_empty()) {
            return Err(E::Unpaired);
        }
        Ok(())
    }
}

pub(super) struct Transport<'a> {
    pub rows: Vec<ResourceSubstitution>,
    pub actuals: BTreeMap<&'a Name, Id>,
    pub ports: BTreeMap<usize, PredicateBinding>,
}

impl Pair<'_> {
    pub(super) fn recover<'a>(
        &self,
        t: &Transition<'a>,
        o: &Outcome<'a>,
        body: &FunctionSummary,
        memory: &VirMemorySchema,
        observed: &Application<'_>,
    ) -> Check<Transport<'a>> {
        let abi = t.abi;
        if self.args.len() != abi.physical().parameters.len()
            || !self
                .results
                .iter()
                .map(|v| v.ty)
                .eq(abi.physical().results.iter().copied())
        {
            return Err(E::Storage);
        }
        let mut ports = BTreeMap::new();
        for binding in abi.parameters().iter().chain(abi.results()) {
            let &[p, q] = binding.parameter_slots() else {
                return Err(E::Unsupported);
            };
            let get = |i: u32| self.args.get(i as usize).copied().ok_or(E::Storage);
            let port = PredicateBinding {
                pointer: get(p)?,
                permission: get(q)?,
            };
            if ports.insert(p as usize, port).is_some() {
                return Err(E::Storage);
            }
        }
        let world = match o.partition {
            Partition::Positions { .. } if body.structural_authorized() => {
                boundary::substitute(
                    body,
                    self.before,
                    self.after,
                    self.args,
                    self.results,
                    o.world.return_evidence,
                )
                .ok_or(E::Unpaired)?
                .world
            }
            Partition::Ordinary => {
                let product = boundary::StoredProduct::compile(body, abi).ok_or(E::Storage)?;
                self.stored(t, o, memory, &product).ok_or(E::Storage)?
            }
            _ => return Err(E::Unsupported),
        };
        let mut actuals = BTreeMap::new();
        let mut outside = self
            .before
            .allocations()
            .keys()
            .copied()
            .collect::<BTreeSet<_>>();
        for row in &world.resources {
            if !outside.remove(&row.allocation) {
                return Err(E::Source(row.allocation));
            }
            if matches!(row.formal, Name::InductiveChild { .. }) {
                continue;
            }
            let (&name, _) = t.inputs.get_key_value(&row.formal).ok_or(E::Storage)?;
            if actuals.insert(name, row.allocation).is_some() {
                return Err(E::Storage);
            }
        }
        // Compare the *visible* frame here. Pair::frame separately checks
        // the real allocations, SSA, loan map and closed records for equality.
        if !matches!(&observed.frame, Frame::Compared{unchanged,changed} if unchanged==&outside && changed.is_empty())
            || actuals.len() != t.inputs.len()
            || actuals != observed.actuals
            || &world != observed.instance
        {
            return Err(E::Unpaired);
        }
        Ok(Transport {
            rows: world.resources,
            actuals,
            ports,
        })
    }

    // By-value redistribution only. Follow the typed leaves of each real
    // input buffer. An empty output slot is not a source, even at the same
    // byte offset and with exactly the same pointee layout.
    fn stored(
        &self,
        t: &Transition<'_>,
        o: &Outcome<'_>,
        memory: &VirMemorySchema,
        product: &boundary::StoredProduct,
    ) -> Option<WorldInstantiation> {
        let [result] = t.abi.results() else {
            return None;
        };
        let mut rows = BTreeMap::new();
        let mut originals = BTreeMap::new();
        let output = Buffer::bind(result, true, self.args, self.before, memory)?;
        product.check(&output, self.after)?;
        for (i, binding) in t.abi.parameters().iter().enumerate() {
            let buf = Buffer::bind(binding, false, self.args, self.before, memory)?;
            product.check(&buf, self.before)?;
            self.storage(&buf, Role::ArgumentStorage(i), &t.inputs, o, &mut rows)?;
            let before = self.before.allocation(buf.id)?;
            let after = self.after.allocation(buf.id)?;
            for (&key, &access) in &buf.slots {
                let MovePathState::Available(payload) = before.resource_payload(key) else {
                    return None;
                };
                let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                    return None;
                };
                let name = buf.name(vec![key.offset_bytes()]);
                if t.inputs.get(&name) != Some(&Role::Owner(i))
                    || payload.pointer().memory_access() != Some(access)
                    || after.resource_payload(key) != MovePathState::Moved
                    || rows.insert(name.clone(), id).is_some()
                    || originals.insert(id, (name, payload)).is_some()
                {
                    return None;
                }
            }
        }
        self.storage(&output, Role::ResultStorage(0), &t.inputs, o, &mut rows)?;
        let before = self.before.allocation(output.id)?;
        let after = self.after.allocation(output.id)?;
        for (&key, &access) in &output.slots {
            let MovePathState::Available(payload) = after.resource_payload(key) else {
                return None;
            };
            let AbstractProvenance::Known(id) = payload.pointer().provenance() else {
                return None;
            };
            let (name, original) = originals.remove(&id)?;
            if before.resource_payload(key) != MovePathState::Moved
                || payload.pointer().memory_access() != Some(access)
                || payload != original
                || o.destinations.get(&name)
                    != Some(&Destination::Stored {
                        buffer: &output.name(vec![]),
                        key,
                    })
            {
                return None;
            }
        }
        if !originals.is_empty()
            || rows.len() != t.inputs.len()
            || rows.len() != o.destinations.len()
        {
            return None;
        }
        let resources = rows
            .into_iter()
            .map(|(formal, allocation)| {
                let size = self.before.allocation(allocation)?.size_bytes();
                Some(ResourceSubstitution {
                    formal,
                    allocation,
                    base: 0,
                    size,
                })
            })
            .collect::<Option<_>>()?;
        Some(WorldInstantiation {
            alternative: o.alternative,
            return_evidence: o.world.return_evidence,
            entry_links: vec![],
            exit_links: o.world.links.clone(),
            guard: o.guard.to_vec(),
            resources,
            effects: o.world.effects.clone(),
            results: self
                .results
                .iter()
                .map(|v| self.after.value(v.id).copied())
                .collect::<Option<_>>()?,
        })
    }

    pub(super) fn storage(
        &self,
        buf: &Buffer,
        role: Role,
        inputs: &boundary::Inputs<'_>,
        o: &Outcome<'_>,
        rows: &mut BTreeMap<Name, Id>,
    ) -> Option<()> {
        let name = buf.name(vec![]);
        let Destination::Storage { permission } = o.destinations.get(&name)? else {
            return None;
        };
        if *permission as usize != buf.returned
            || inputs.get(&name) != Some(&role)
            || rows.insert(name, buf.id).is_some()
        {
            return None;
        }
        for state in [self.before, self.after] {
            let storage = state.allocation(buf.id)?;
            let object = storage.object_state();
            if !object.is_precise()
                || !object.resource_payloads().keys().eq(buf.slots.keys())
                || storage.ownership() != OwnershipState::Unowned
            {
                return None;
            }
        }
        Some(())
    }
}

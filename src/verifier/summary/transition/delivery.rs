//! Check the same physical delivery obligations at SCC trials, publication,
//! structural validation and calls. Only the adapter reads constructor labels.
//! The result of the check is not a seal: final recheck and publication remain
//! separate, and a caller still has to instantiate the actual heap.
use super::*;
use crate::VirBlockId;
use Destination as D;

#[cfg(test)]
mod tests;

pub(super) struct Carriage {
    pub carrier: ResourceName,
    pub held: ResourceName,
}

// Validate the operation's equation, then project its observed reservation
// order. No family tags below this boundary in the product checker.
pub(super) fn carriage(
    summary: &FunctionSummary,
    evidence: usize,
    partition: Partition,
    inputs: &Inputs<'_>,
) -> Result<Option<Carriage>, Error> {
    let trace = match partition {
        Partition::Selection { case, .. } => summary
            .extraction_shape
            .as_ref()
            .and_then(|s| s.segment_traces.get(evidence))
            .filter(|t| t.selection() == Some(case))
            .ok_or(Error::Coverage)?,
        Partition::Attachment { occupied, .. } => {
            let trace = summary
                .insertion_shape
                .as_ref()
                .and_then(|s| s.segment_traces.get(evidence))
                .ok_or(Error::Coverage)?;
            let actual = trace.placement(occupied).ok_or(Error::Coverage)?;
            if summary
                .insertion
                .as_ref()
                .and_then(|p| p.plan.placement(evidence, occupied))
                != Some(actual)
            {
                return Err(Error::Coverage);
            }
            trace
        }
        _ => return Ok(None),
    };
    let runtime = summary.binding.unit.implementation.runtime();
    let abi = &runtime
        .abis
        .function(summary.binding.function)
        .ok_or(Error::Entry)?
        .signature;
    let names = trace.envelope(abi).ok_or(Error::Coverage)?;
    if inputs
        .iter()
        .any(|(name, role)| !matches!(role, Role::Owner(_)) || !names.contains(name))
    {
        return Err(Error::Entry);
    }
    match names.as_slice() {
        [only] if inputs.contains_key(only) => Ok(None),
        [carrier, held] if carrier != held && inputs.contains_key(held) => Ok(Some(Carriage {
            carrier: carrier.clone(),
            held: held.clone(),
        })),
        _ => Err(Error::Coverage),
    }
}

pub(super) fn partition(s: &FunctionSummary, i: usize) -> Option<(VirBlockId, Partition)> {
    match (&s.extraction, &s.insertion, &s.graft) {
        (Some(p), None, None) => {
            let &(case, block) = p.exits.get(i)?;
            Some((
                block,
                Partition::Selection {
                    predicate: p.predicate,
                    case,
                },
            ))
        }
        (None, Some(p), None) => Some((
            p.exits.get(i)?.1,
            Partition::Attachment {
                predicate: p.predicate,
                occupied: p.exits.get(i)?.0,
            },
        )),
        (None, None, Some(p)) => Some((
            p.exits.get(i)?.1,
            Partition::Positions {
                predicate: p.predicate,
                positions: p.positions,
                occupied: p.exits.get(i)?.0,
            },
        )),
        _ => None,
    }
}

struct Product<'a> {
    roles: &'static [Role],
    stored: &'a [ResourcePayloadKey],
    exits: &'a [(VirBlockId, usize)],
}

impl FunctionSummary {
    // Keys in input-original order. ABI layout order remains a separate
    // property of the buffer, not a rule for identifying its occupants.
    pub(in crate::verifier) fn root_keys(
        &self,
        evidence: usize,
    ) -> Option<[ResourcePayloadKey; 2]> {
        let keys = self.graft.as_ref()?.keys;
        let roots = self
            .graft_shape
            .as_ref()?
            .position_traces
            .get(evidence)?
            .roots()?;
        Some([keys[roots.destination(0)?], keys[roots.destination(1)?]])
    }

    pub(crate) fn inserts_after_root(&self) -> bool {
        self.insertion.as_ref().is_some_and(|p| p.plan.after_root())
    }

    pub(in crate::verifier::summary) fn has_delivery(&self) -> bool {
        self.extraction.is_some() || self.insertion.is_some() || self.graft.is_some()
    }

    pub(in crate::verifier::summary) fn delivery_bound(&self) -> bool {
        let kinds = [
            self.extraction.is_some(),
            self.insertion.is_some(),
            self.graft.is_some(),
        ];
        kinds.into_iter().filter(|&present| present).count() <= 1
            && self.extraction.is_some() == self.extraction_shape.is_some()
            && self.insertion.is_some() == self.insertion_shape.is_some()
            && self.graft.is_some() == self.graft_shape.is_some()
    }

    pub(in crate::verifier::summary) fn delivery_profile(&self) -> bool {
        check(self).is_some()
    }
}

impl<P: PartialEq> DeliveryShape<P> {
    fn bind(&self, s: &FunctionSummary, proof: &P, count: usize) -> Option<&[(VirBlockId, usize)]> {
        (self.proof == *proof
            && self.calls == s.call_uses
            && self.inputs == s.inputs
            && self.resources == s.input_resources
            && self.exits.len() == count)
            .then_some(&self.exits)
    }
}

fn contract(s: &FunctionSummary) -> Option<Product<'_>> {
    use Role::{Owner, ResultStorage};
    if !s.structural_bound()
        || s.inductive.is_some()
        || s.factory.is_some()
        || s.drain.is_some()
        || s.pool.is_some()
    {
        return None;
    }
    if s.extraction.is_none()
        && (s.recursion.is_some() || !s.call_uses.is_empty() || !s.dependencies.is_empty())
    {
        return None;
    }
    let runtime = s.binding.unit.implementation.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == s.binding.function)?;
    match (&s.extraction, &s.insertion, &s.graft) {
        (Some(p), None, None)
            if s.effects == p.effects
                && p.plan
                    .declared(s.binding.unit.implementation.as_unit(), p.predicate)
                && p.plan.matches(f, &p.exits, &p.effects)
                && p.plan.observed_selection(
                    &s.extraction_shape.as_ref()?.segment_traces,
                    &runtime.abis.function(f.id)?.signature,
                    runtime.memory,
                )
                && extraction::descent(s, p) =>
        {
            Some(Product {
                roles: &[Owner(0)],
                stored: &[],
                exits: s.extraction_shape.as_ref()?.bind(s, p, p.exits.len())?,
            })
        }
        (None, Some(p), None)
            if s.effects == p.effects
                && p.plan
                    .declared(s.binding.unit.implementation.as_unit(), p.predicate)
                && p.plan.matches(f, &p.exits, &p.effects)
                && p.plan
                    .observed_suffix(&s.insertion_shape.as_ref()?.segment_traces)
                && p.covers_suffix() =>
        {
            Some(Product {
                roles: &[Owner(0), Owner(1)],
                stored: &[],
                exits: s.insertion_shape.as_ref()?.bind(s, p, p.exits.len())?,
            })
        }
        (None, None, Some(p))
            if p.bound_to(f, &runtime.abis.function(f.id)?.signature, runtime.memory)
                && p.covers_positions()
                && p.observed(&s.graft_shape.as_ref()?.position_traces)
                && s.graft_shape.as_ref()?.segment_traces.is_empty() =>
        {
            Some(Product {
                roles: &[Owner(0), Owner(1), ResultStorage(0)],
                stored: &p.keys,
                exits: s.graft_shape.as_ref()?.bind(s, p, p.exits.len())?,
            })
        }
        _ => None,
    }
}

fn check(s: &FunctionSummary) -> Option<()> {
    let spec = contract(s)?;
    let runtime = s.binding.unit.implementation.runtime();
    let abi = &runtime.abis.function(s.binding.function)?.signature;
    let Knowledge::Known(alternatives) = &s.normal_returns else {
        return None;
    };
    let [alt] = alternatives.as_slice() else {
        return None;
    };
    if !s.audit_complete
        || !s.link_requirements.is_empty()
        || s.parameters != abi.physical().parameters
        || s.results != abi.physical().results
        || s.effects != s.effects_shape
        || !known(&s.effects)
        || s.effects.may_free != Knowledge::Known(vec![])
        || s.faults.requirements != s.evidence_shape
        || s.faults.requirements.iter().any(|r| !r.status.is_proven())
        || !alt.guard.is_empty()
        || s.return_count != spec.exits.len()
        || alt.worlds.len() != s.return_count
        || alt.worlds != s.world_shapes
        || s.return_guards.len() != s.return_count
        || s.return_guards.iter().any(|g| !g.is_empty())
    {
        return None;
    }
    let inputs = flow::inputs(s, abi)?;
    if inputs.values().copied().ne(spec.roles.iter().copied())
        || inputs
            .keys()
            .copied()
            .ne(s.input_resources.iter().map(|r| &r.name))
    {
        return None;
    }
    let template = s.input_resources.first()?;
    for r in &s.input_resources {
        if !live(r, template, inputs.get(&r.name).copied()?) {
            return None;
        }
    }
    if !spec.effects(s) {
        return None;
    }
    for (i, world) in alt.worlds.iter().enumerate() {
        if world.return_evidence != i || !world.links.is_empty() || world.effects != s.effects {
            return None;
        }
        let (block, partition) = partition(s, i)?;
        let ordinal = spec.exits[..i].iter().filter(|&&(b, _)| b == block).count();
        if spec.exits[i] != (block, ordinal) {
            return None;
        }
        let edge = carriage(s, i, partition, &inputs).ok()?;
        let actual = flow::destinations(abi, &inputs, world, edge.as_ref())?;
        spec.verify(s, &inputs, world, edge.as_ref(), &actual)?;
    }
    Some(())
}

fn live(r: &ResourcePostState, template: &ResourcePostState, role: Role) -> bool {
    r.storage == ResourceStorage::Input
        && r.liveness == LivenessState::Live
        && r.object_precise
        && match role {
            Role::Owner(_) => {
                r.ownership == OwnershipState::Owned
                    && r.size == template.size
                    && r.alignment == template.alignment
                    && r.region == template.region
                    && r.payloads
                        .iter()
                        .all(|p| matches!(p.state, SummaryMovePath::Moved))
            }
            Role::ResultStorage(_) => r.ownership == OwnershipState::Unowned,
            _ => false,
        }
}

impl Product<'_> {
    // Indirect transfer advertises whole regions, including the child
    // footprint and the write-only return storage. Direct effects are the
    // checked constructor's exact (possibly subobject) event projection.
    fn effects(&self, s: &FunctionSummary) -> bool {
        let e = &s.effects;
        let entry = &s.input_resources;
        let (Knowledge::Known(reads), Knowledge::Known(writes)) = (&e.may_read, &e.may_write)
        else {
            return false;
        };
        if self.stored.is_empty() {
            return !reads.is_empty() && !writes.is_empty();
        }
        let covers = |events: &[SummaryFootprint], name: &ResourceName, size| {
            events.iter().any(|x| {
                x.resource == *name && matches!(x.range, SummaryRange::Exact(bytes) if bytes.start() == 0 && bytes.end() == size)
            })
        };
        // Independently bind child effects to the parents actually observed
        // at detach, not the order of parameters or a proposed move table.
        let Some(shape) = &s.graft_shape else {
            return false;
        };
        let mut children = std::collections::BTreeSet::new();
        for source in shape.position_traces.iter().filter_map(|t| t.source()) {
            let Some(ResourcePostState {
                name: ResourceName::Input { parameter, .. },
                size,
                ..
            }) = entry
                .iter()
                .zip(self.roles)
                .find_map(|(r, role)| (*role == Role::Owner(source)).then_some(r))
            else {
                return false;
            };
            let child = ResourceName::InductiveChild {
                parameter: *parameter,
            };
            if !covers(reads, &child, *size) || !covers(writes, &child, *size) {
                return false;
            }
            children.insert(child);
        }
        // These are distinct whole regions. Once every required entry is
        // covered, exact cardinality also excludes extra or duplicate effects.
        let owners = self
            .roles
            .iter()
            .filter(|role| matches!(role, Role::Owner(_)))
            .count();
        reads.len() == owners + children.len()
            && writes.len() == entry.len() + children.len()
            && entry.iter().zip(self.roles).all(|(r, role)| {
                covers(writes, &r.name, r.size)
                    && (!matches!(role, Role::Owner(_)) || covers(reads, &r.name, r.size))
            })
    }

    fn verify(
        &self,
        s: &FunctionSummary,
        inputs: &Inputs<'_>,
        w: &ReturnWorld,
        edge: Option<&Carriage>,
        actual: &flow::Destinations<'_>,
    ) -> Option<()> {
        // The only possible additional original must come from a held
        // subproduct of an existing input, never Fresh or a result buffer.
        let entry = &s.input_resources;
        let exposed = edge.filter(|e| !inputs.contains_key(&e.carrier));
        let expected = exposed
            .map(|e| &e.carrier)
            .into_iter()
            .chain(entry.iter().map(|r| &r.name));
        if w.resources.iter().map(|r| &r.name).ne(expected) {
            return None;
        }
        let mut storage = None;
        for r in &w.resources {
            let role = inputs.get(&r.name).copied().unwrap_or(Role::Owner(0));
            if !live(r, &entry[0], role) {
                return None;
            }
            if let Role::ResultStorage(_) = role {
                let prior = entry.iter().find(|p| p.name == r.name)?;
                if storage.replace(&r.name).is_some()
                    || r.size != prior.size
                    || r.alignment != prior.alignment
                    || r.region != prior.region
                    || r.payloads
                        .iter()
                        .map(|p| ResourcePayloadKey::new(p.offset, p.access))
                        .ne(self.stored.iter().copied())
                    || !matches!(actual.get(&r.name), Some(D::Storage { .. }))
                {
                    return None;
                }
            }
        }
        for (name, role) in inputs {
            let Role::Owner(i) = role else { continue };
            let dest = actual.get(name)?;
            if let Some(buffer) = storage {
                if *dest
                    != (D::Stored {
                        buffer,
                        key: *s.root_keys(w.return_evidence)?.get(*i)?,
                    })
                {
                    return None;
                }
            } else if let Some(e) = edge
                && **name == e.held
            {
                if *dest != (D::Carried { by: &e.carrier }) {
                    return None;
                }
            } else if !matches!(dest, D::Returned { .. }) {
                return None;
            }
        }
        Some(())
    }
}

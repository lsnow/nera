//! Bounded, world-relative equalities between a typed raw slot and null or
//! the base of a live owned resource. Never copy a callee allocation ID,
//! arithmetic domain, access permission, or initialization fact.
use super::*;
use crate::verifier::{
    AbstractAllocationId as Id, AbstractPointer, AbstractProvenance, AbstractValue,
    GuaranteedAlignment, MovePathState, ResourceState,
};
use crate::{VirMemorySchema, VirValueId};
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LinkTarget {
    Null,
    Base(ResourceName),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RawLink {
    pub source: ResourceName,
    pub range: ByteRange,
    pub access: VirMemoryAccess,
    pub target: LinkTarget,
}
pub(crate) type Plan = BTreeMap<VirFunctionId, Vec<RawLink>>;

fn live(state: &ResourceState, id: Id) -> bool {
    state.allocation(id).is_some_and(|a| {
        a.liveness() == LivenessState::Live
            && a.ownership() == OwnershipState::Owned
            && a.size_bytes() > 0
    })
}

pub(super) fn observe(
    state: &ResourceState,
    memory: &VirMemorySchema,
    names: &BTreeMap<Id, ResourceName>,
    limit: usize,
) -> Vec<RawLink> {
    let mut facts = Vec::new();
    for (&id, source) in names {
        if !live(state, id) {
            continue;
        }
        for (range, access, pointer) in state.allocation(id).unwrap().raw_observations(memory) {
            let target = if pointer.is_exact_null() {
                LinkTarget::Null
            } else {
                let AbstractProvenance::Known(target) = pointer.provenance() else {
                    continue;
                };
                let Some(name) = names.get(&target) else {
                    continue;
                };
                if pointer.offset_bytes().exact_value() != Some(0) || !live(state, target) {
                    continue;
                }
                LinkTarget::Base(name.clone())
            };
            if facts.len() >= limit {
                return Vec::new();
            }
            facts.push(RawLink {
                source: source.clone(),
                range,
                access,
                target,
            });
        }
    }
    facts
}

// These paths are proposals only. At the call boundary the regular ABI and
// Substitution::inputs independently authenticate the actual payloads.
fn resolve(state: &ResourceState, arguments: &[VirValueId], name: &ResourceName) -> Option<Id> {
    let ResourceName::Input {
        parameter,
        payload_offsets,
    } = name
    else {
        return None;
    };
    let AbstractValue::Pointer(mut pointer) = *state.value(*arguments.get(*parameter)?)? else {
        return None;
    };
    let base = |p: AbstractPointer| match p.provenance() {
        AbstractProvenance::Known(id) if p.offset_bytes().exact_value() == Some(0) => Some(id),
        _ => None,
    };
    for offset in payload_offsets {
        let mut locations = state
            .allocation(base(pointer)?)?
            .object_state()
            .resource_payloads()
            .iter()
            .filter(|(k, _)| k.offset_bytes() == *offset);
        let (_, MovePathState::Available(payload)) = locations.next()? else {
            return None;
        };
        if locations.next().is_some() {
            return None;
        }
        pointer = payload.pointer();
    }
    base(pointer)
}

pub(in crate::verifier) fn propose(
    state: &ResourceState,
    memory: &VirMemorySchema,
    arguments: &[VirValueId],
    inputs: &[ResourcePostState],
    limit: usize,
) -> Vec<RawLink> {
    let mut names = BTreeMap::new();
    for r in inputs {
        if r.ownership != OwnershipState::Owned {
            continue;
        }
        let Some(id) = resolve(state, arguments, &r.name) else {
            continue;
        };
        if state
            .allocation(id)
            .is_some_and(|a| a.size_bytes() == r.size)
            && names.insert(id, r.name.clone()).is_some()
        {
            return Vec::new();
        }
    }
    observe(state, memory, &names, limit)
}

impl RawLink {
    fn cell(
        &self,
        state: &ResourceState,
        memory: &VirMemorySchema,
        map: &impl Fn(&ResourceName) -> Option<Id>,
    ) -> Option<(Id, AbstractPointer)> {
        let id = map(&self.source)?;
        let a = state.allocation(id)?;
        if !live(state, id)
            || !a.accepts_empty_raw_slot(memory, self.access, self.range)
            || !a.initialization().initialized().contains(self.range)
            || !a.valid_value_bytes().contains(self.range)
        {
            return None;
        }
        let pointer = match &self.target {
            LinkTarget::Null => AbstractPointer::null(),
            LinkTarget::Base(name) => {
                let target = map(name)?;
                if !live(state, target) {
                    return None;
                }
                AbstractPointer::new(
                    AbstractProvenance::Known(target),
                    U64Interval::exact(0),
                    GuaranteedAlignment::one(),
                )
                .with_domain(crate::VirPointerDomain::Unknown)
            }
        };
        Some((id, pointer))
    }
    pub(super) fn holds(
        &self,
        state: &ResourceState,
        memory: &VirMemorySchema,
        map: &impl Fn(&ResourceName) -> Option<Id>,
    ) -> bool {
        let Some((id, expected)) = self.cell(state, memory, map) else {
            return false;
        };
        state
            .allocation(id)
            .and_then(|a| a.address_content(self.range, self.access))
            .is_some_and(|p| {
                p.provenance() == expected.provenance()
                    && p.offset_bytes() == expected.offset_bytes()
            })
    }
    pub(super) fn install(
        &self,
        state: &mut ResourceState,
        memory: &VirMemorySchema,
        map: &impl Fn(&ResourceName) -> Option<Id>,
    ) -> Option<()> {
        let (id, pointer) = self.cell(state, memory, map)?;
        state
            .allocation_mut(id)?
            .record_address_content(self.range, self.access, pointer);
        self.holds(state, memory, map).then_some(())
    }
}

pub(in crate::verifier) fn install_entry(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    arguments: &[VirValueId],
    facts: &[RawLink],
) -> Option<()> {
    let mut names = BTreeMap::new();
    for fact in facts {
        for name in std::iter::once(&fact.source).chain(match &fact.target {
            LinkTarget::Base(name) => Some(name),
            LinkTarget::Null => None,
        }) {
            names.insert(name, resolve(state, arguments, name)?);
        }
    }
    let map = |n: &ResourceName| names.get(n).copied();
    for fact in facts {
        fact.install(state, memory, &map)?;
    }
    facts
        .iter()
        .all(|fact| fact.holds(state, memory, &map))
        .then_some(())
}

impl FunctionSummary {
    pub(in crate::verifier) fn bind_links(&mut self, facts: &[RawLink]) {
        self.link_requirements = facts.to_vec();
        self.link_shape = facts.to_vec();
    }
}

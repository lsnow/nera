//! The predicate applications, not the number of ABI slots, partition the
//! stored leaves. A holder is local to one state; compare its full definition
//! and ordered storage bindings, never its number across the call.
use super::*;
use crate::verifier::PredicateDefinition;

struct Group {
    definition: PredicateDefinition,
    keys: Vec<ResourcePayloadKey>,
}

pub(crate) struct StoredProduct {
    // Physical pointer parameter of each buffer, including result storage.
    groups: BTreeMap<usize, Vec<Group>>,
}

impl StoredProduct {
    pub(in crate::verifier) fn compile(
        body: &FunctionSummary,
        abi: &VirAbiSignature,
    ) -> Option<Self> {
        let unit = body.binding.unit.implementation.as_unit();
        let id = body.binding.function;
        if &unit.runtime.abis.function(id)?.signature != abi {
            return None;
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for usage in unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == id)
        {
            let &(p, q) = usage.bindings.first()?;
            if usage.in_place
                || usage.arguments != Default::default()
                || usage.fields.len() != usage.bindings.len()
                || usage.bindings.iter().any(|&pair| pair != (p, q))
            {
                return None;
            }
            let interface =
                crate::verifier::contract::predicate::Interface::resolve(unit, usage).ok()?;
            let keys = interface
                .projections
                .into_iter()
                .map(|projection| {
                    let (offset, access) = projection?;
                    Some(ResourcePayloadKey::new(offset, access))
                })
                .collect::<Option<Vec<_>>>()?;
            let definition = interface.definition;
            groups
                .entry(p as usize)
                .or_default()
                .push(Group { definition, keys });
        }
        Some(Self { groups })
    }

    /// Compare one real buffer on its occupied side. The ledger and caller
    /// frame can contain unrelated groups, but none can share a leaf here.
    pub(in crate::verifier) fn check(&self, buffer: &Buffer, state: &ResourceState) -> Option<()> {
        let mut remaining = buffer.slots.clone();
        for group in self.groups.get(&buffer.parameter)? {
            for key in &group.keys {
                remaining.remove(key)?;
            }
            state.stored_group(buffer.id, &group.keys, &group.definition)?;
        }
        remaining.is_empty().then_some(())
    }

    /// Interface table order need not match result field order. Compare whole
    /// ordered rows, not the union of their offsets or just their sizes.
    pub(crate) fn agrees(&self, binding: &VirAbiBinding, rows: &[Vec<u64>]) -> Option<()> {
        let p = *binding.parameter_slots().first()? as usize;
        let mut expected = rows
            .iter()
            .map(Vec::as_slice)
            .collect::<std::collections::BTreeSet<_>>();
        if expected.len() != rows.len() {
            return None;
        }
        for group in self.groups.get(&p)? {
            let offsets = group
                .keys
                .iter()
                .map(|k| k.offset_bytes())
                .collect::<Vec<_>>();
            if !expected.remove(offsets.as_slice()) {
                return None;
            }
        }
        expected.is_empty().then_some(())
    }
}

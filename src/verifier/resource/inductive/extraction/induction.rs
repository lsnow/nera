//! Constructor partitions for the CFG. The term interpreter checks the
//! equation and all branch choices. Independently, each path transports typed
//! SSA tokens and runs ordinary memory transfers on the exposed components.
use super::*;
use crate::verifier::summary::ExtractionSummary;
mod frontier;
mod observe;
pub(in crate::verifier) use observe::Trace;

pub(in crate::verifier) struct Path {
    pub case: Option<Case>,
    pub blocks: Vec<VirBlockId>,
    pub state: ResourceState,
    // Only exposed slots. The unobserved suffix remains inside the Rest
    // premise (and, on an IH hit, inside the returned child premise).
    slots: BTreeMap<AbstractAllocationId, AbstractPermission>,
    root: AbstractAllocationId,
    member: AbstractAllocationId,
    boundary: step::Boundary,
    prototype: AbstractAllocation,
    layout: Layout,
    backward: ByteRange,
    forward: ByteRange,
}

// Local proof variables, not allocation sites or fresh summary results.
const CHILD: AbstractAllocationId = AbstractAllocationId::External(u32::MAX);
const REST: AbstractAllocationId = AbstractAllocationId::External(u32::MAX - 1);
const SELECTED: AbstractAllocationId = AbstractAllocationId::External(u32::MAX - 2);

fn owners<const N: usize>(abi: &crate::VirAbiSignature) -> Option<[[usize; 2]; N]> {
    abi.parameters()
        .iter()
        .filter(|b| b.interface().transfer == VirInterfaceTransfer::Move)
        .map(|b| {
            let &[a, p] = b.parameter_slots() else {
                return None;
            };
            Some([a as usize, p as usize])
        })
        .collect::<Option<Vec<_>>>()?
        .try_into()
        .ok()
}

// Bind every physical input before exposing the constructor's hidden
// variables. In particular the detached argument needs its own live token.
fn operands<const N: usize>(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    layout: &Layout,
) -> Option<[(AbstractAllocationId, AbstractPermission); N]> {
    if !entry.loans.is_empty() || entry.allocations.len() != N {
        return None;
    }
    let b = f.blocks.iter().find(|b| b.id == f.entry)?;
    let size = unit.runtime().memory.layout(layout.node.layout)?.size_bytes;
    let mut used = BTreeSet::new();
    let mut bindings = vec![];
    for [a, p] in owners::<N>(&unit.runtime().abis.function(f.id)?.signature)? {
        let AbstractValue::Pointer(pointer) = *entry.value(b.parameters.get(a)?.id)? else {
            return None;
        };
        let AbstractValue::Permission(token) = *entry.value(b.parameters.get(p)?.id)? else {
            return None;
        };
        let alloc = id(pointer.provenance())?;
        let object = entry.allocation(alloc)?;
        let expected = AbstractPermission::new(
            pointer.provenance(),
            crate::AbstractByteRange::Exact(ByteRange::new(0, size).ok()?),
            AccessPermission::Write,
            FreeCapability::Yes,
        );
        if !used.insert(alloc)
            || [CHILD, REST, SELECTED].contains(&alloc)
            || pointer.offset_bytes() != U64Interval::exact(0)
            || pointer.memory_access() != Some(layout.node)
            || token != expected
            || object.size_bytes() != size
            || object.liveness() != LivenessState::Live
            || object.ownership() != OwnershipState::Owned
        {
            return None;
        }
        bindings.push((alloc, token));
    }
    bindings.try_into().ok()
}

fn ranges(unit: &ResolvedVirUnit<'_>, layout: &Layout) -> Option<(ByteRange, ByteRange)> {
    let memory = unit.runtime().memory;
    let fields = &memory.layout(layout.node.layout)?.fields;
    let size = memory.layout(layout.raw.layout)?.size_bytes;
    let field = |id| {
        ByteRange::from_start_and_length(fields.iter().find(|f| f.field == id)?.offset_bytes, size)
            .ok()
    };
    Some((field(layout.forward)?, field(layout.backward)?))
}

pub(in crate::verifier) fn paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
) -> Option<(ExtractionSummary, Vec<Path>)> {
    let vir = unit.as_unit();
    let main = unit.application_entry();
    if !crate::vir::inductive_interface::extraction_candidate(vir, f)
        || !vir.specs.proves().is_empty()
        || !vir.specs.trust_entries().is_empty()
        || !vir.specs.helper_applications.is_empty()
        || !crate::vir::inductive_interface::isolated_extraction(vir, f)
        || !entry.loans.is_empty()
        || entry.allocations.len() != 1
    {
        return None;
    }
    let [decl] = vir.specs.predicates() else {
        return None;
    };
    let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
        return None;
    };
    let module = vir.source_map.source_span_for_origin(decl.origin)?.source;
    let keyed = crate::vir::inductive_interface::keyed_predicate(vir, f) == Some(decl.id);
    // The keyed carrier is checked on the caller side by the atomic package
    // rule. The legacy address protocol stays local to the declaring source.
    let mut external = 0;
    for caller in unit.runtime().functions {
        for block in &caller.blocks {
            for (i, op) in block.instructions.iter().enumerate() {
                let site = VirLocation::Instruction {
                    function: caller.id,
                    block: block.id,
                    ordinal: i as u64,
                };
                if caller.id == f.id && vir.source_map.source_span(site)?.source != module {
                    return None;
                }
                if let I::Call { target, .. } = &op.instruction
                    && unit.runtime().call_target_id(target) == Some(f.id)
                    && caller.id != f.id
                {
                    if (Some(caller.id) != main
                        && !crate::vir::inductive_interface::segment_computation(vir, caller))
                        || (vir.source_map.source_span(site)?.source != module
                            && !(keyed && Some(caller.id) == main))
                    {
                        return None;
                    }
                    external += 1;
                }
            }
        }
    }
    if external == 0 && !(keyed && main.is_none()) {
        return None;
    }
    let mut budget = LogicBudget::default();
    let (checked, plan) = replay(unit, f.id, d, &mut budget, |_, _, _, _| Ok(())).ok()?;
    let mut paths = Vec::new();
    for (case, blocks) in plan.paths() {
        let layout = layout(unit, f, d, &mut budget).ok()?;
        let [(root, token)] = operands(unit, f, entry, &layout)?;
        let (forward, backward) = ranges(unit, &layout)?;
        let mut path = Path {
            case: Some(case),
            boundary: step::Boundary::selection(case),
            member: CHILD,
            blocks: blocks.to_vec(),
            state: entry.clone(),
            slots: BTreeMap::new(),
            root,
            prototype: entry.allocation(root)?.clone(),
            backward,
            forward,
            layout,
        };
        path.expose(token)?;
        paths.push(path);
    }
    let summary = ExtractionSummary {
        plan,
        predicate: decl.id,
        descent: checked.descent,
        effects: checked.effects,
        exits: paths
            .iter()
            .map(|p| (p.case.unwrap(), *p.blocks.last().unwrap()))
            .collect(),
    };
    Some((summary, paths))
}

pub(super) mod insert;

fn id(provenance: AbstractProvenance) -> Option<AbstractAllocationId> {
    if let AbstractProvenance::Known(id) = provenance {
        Some(id)
    } else {
        None
    }
}
impl Path {
    fn address(&self, id: AbstractAllocationId) -> AbstractPointer {
        AbstractPointer::new(
            AbstractProvenance::Known(id),
            U64Interval::exact(0),
            self.prototype.alignment(),
        )
        .with_memory_access(Some(self.layout.node))
    }
    fn cell(
        &mut self,
        node: AbstractAllocationId,
        range: ByteRange,
        value: AbstractPointer,
    ) -> Option<()> {
        let a = self.state.allocation_mut(node)?;
        a.record_address_content(range, self.layout.raw, value);
        (a.address_content(range, self.layout.raw) == Some(value)).then_some(())
    }
    fn permission(&self, v: VirValueId) -> Option<AbstractPermission> {
        let AbstractValue::Permission(p) = *self.state.value(v)? else {
            return None;
        };
        (p.availability() == PermissionAvailability::Available
            && p.authority() == PermissionAuthority::Owner)
            .then_some(p)
    }
    fn take(&mut self, v: VirValueId) -> Option<AbstractPermission> {
        let p = self.permission(v)?;
        *self.state.value_mut(v)? =
            AbstractValue::Permission(p.with_availability(PermissionAvailability::Consumed));
        Some(p)
    }
    pub fn transport(&mut self, op: &I) -> Option<()> {
        match *op {
            I::PermissionAttach { parent, child } => {
                let parent = id(self.permission(parent)?.provenance())?;
                let child = self.take(child)?;
                if parent == id(child.provenance())? || self.slots.insert(parent, child).is_some() {
                    return None;
                }
            }
            I::PermissionDetach {
                result,
                parent,
                pointer,
            } => {
                let parent = id(self.permission(parent)?.provenance())?;
                let child = self.slots.remove(&parent)?;
                if self.state.value(pointer)
                    != Some(&AbstractValue::Pointer(
                        self.address(id(child.provenance())?),
                    ))
                {
                    return None;
                }
                self.state
                    .define_value(result.id, AbstractValue::Permission(child))
                    .ok()?;
            }
            _ => return None,
        }
        Some(())
    }
    pub fn remainder(&self) -> Option<AbstractValue> {
        let rest = id(self.slots.get(&CHILD)?.provenance())?;
        Some(AbstractValue::Pointer(self.address(rest)))
    }
    pub fn descend(&mut self, arguments: &[VirValueId], results: &[VirValue]) -> Option<()> {
        let [a, p, _] = arguments else { return None };
        let [address, permission] = results else {
            return None;
        };
        let token = self.take(*p)?;
        if id(token.provenance())? != CHILD
            || self.state.value(*a) != Some(&AbstractValue::Pointer(self.address(CHILD)))
            || self.slots.len() != 1
            || id(self.slots.get(&CHILD)?.provenance())? != REST
            || !self.linked(self.root, CHILD)?
            || !self.linked(CHILD, REST)?
        {
            return None;
        }
        let returned = match self.case?.child_result()? {
            false => token,
            true => {
                // Eliminate the opaque pre-suffix, including all its old aliases.
                // The existential selected member may be its very first node.
                // It is NOT a fresh heap object and the residual suffix remains
                // attached inside the IH's unopened Child.
                let suffix = self.slots.remove(&CHILD)?;
                self.state.allocations.remove(&REST)?;
                for value in self.state.values.values_mut() {
                    if matches!(value,AbstractValue::Pointer(p) if p.provenance()==AbstractProvenance::Known(REST))
                    {
                        *value = crate::verifier::transfer::unknown_value(VirType::Pointer {
                            access: self.layout.node,
                        });
                    }
                }
                // The IH fixes the first node and its outside predecessor;
                // forget the changed forward cell but preserve that exact edge.
                let back = self
                    .state
                    .allocation(CHILD)?
                    .address_content(self.backward, self.layout.raw)?;
                *self.state.allocation_mut(CHILD)? = self.prototype.clone();
                self.cell(CHILD, self.backward, back)?;
                self.state
                    .define_allocation(SELECTED, self.prototype.clone())
                    .ok()?;
                self.cell(SELECTED, self.forward, AbstractPointer::null())?;
                self.cell(SELECTED, self.backward, AbstractPointer::null())?;
                self.slots.insert(SELECTED, token);
                AbstractPermission::new(
                    AbstractProvenance::Known(SELECTED),
                    suffix.range(),
                    suffix.access(),
                    suffix.free_capability(),
                )
            }
        };
        self.state
            .define_value(
                address.id,
                AbstractValue::Pointer(self.address(id(returned.provenance())?)),
            )
            .ok()?;
        self.state
            .define_value(permission.id, AbstractValue::Permission(returned))
            .ok()?;
        Some(())
    }
    fn linked(&self, parent: AbstractAllocationId, child: AbstractAllocationId) -> Option<bool> {
        let next = self
            .state
            .allocation(parent)?
            .address_content(self.forward, self.layout.raw)?;
        let back = self
            .state
            .allocation(child)?
            .address_content(self.backward, self.layout.raw)?;
        Some(
            next == self.address(child)
                && current_address_equality(&self.state, back, self.address(parent))?,
        )
    }
    #[cfg(test)]
    fn legacy_export(&self, values: &[VirValueId]) -> Option<BTreeSet<AbstractAllocationId>> {
        let [a, p] = values else { return None };
        let mut node = id(self.permission(*p)?.provenance())?;
        let expected = match self.case {
            Some(Case::Here) => CHILD,
            Some(Case::ThereHit) => SELECTED,
            _ => self.root,
        };
        let AbstractValue::Pointer(pointer) = *self.state.value(*a)? else {
            return None;
        };
        if node != expected
            || id(pointer.provenance())? != node
            || pointer.offset_bytes() != U64Interval::exact(0)
        {
            return None;
        }
        let mut hidden = BTreeSet::new();
        if node != self.root {
            for field in [self.forward, self.backward] {
                if !self
                    .state
                    .allocation(node)?
                    .address_content(field, self.layout.raw)?
                    .is_exact_null()
                {
                    return None;
                }
            }
            if id(self.slots.get(&node)?.provenance())? != self.root {
                return None;
            }
        }
        while let Some(p) = self.slots.get(&node) {
            let parent = node;
            node = id(p.provenance())?;
            // The selected owner's slot is an ABI envelope, not a raw edge.
            // Every other exposed edge must still agree in both directions.
            if (node != self.root && !self.linked(parent, node)?) || !hidden.insert(node) {
                return None;
            }
        }
        if (matches!(self.case, Some(Case::Singleton | Case::LastChild))
            || (self.case.is_none() && !hidden.contains(&REST)))
            && !self
                .state
                .allocation(node)?
                .address_content(self.forward, self.layout.raw)?
                .is_exact_null()
        {
            return None;
        }
        (hidden.len() == self.slots.len() && hidden.len() + 1 == self.state.allocations.len())
            .then_some(hidden)
    }
}

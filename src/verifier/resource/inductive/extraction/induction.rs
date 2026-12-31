//! Constructor partitions for the CFG. The term interpreter checks the
//! equation and all branch choices. Independently, each path transports typed
//! SSA tokens and runs ordinary memory transfers on the exposed components.
use super::*;
use crate::predicate_logic::delivery::word::Strict;
use crate::verifier::summary::ExtractionSummary;
mod frontier;
mod observe;
pub(in crate::verifier) use observe::Trace;

pub(in crate::verifier) struct Path {
    inverse: bool,
    #[cfg(test)]
    case: Option<Case>,
    pub blocks: Vec<VirBlockId>,
    pub state: ResourceState,
    // Only exposed slots. The unobserved suffix remains inside the Rest
    // premise (and, on an IH hit, inside the returned child premise).
    slots: BTreeMap<AbstractAllocationId, AbstractPermission>,
    direct: Option<Strict<AbstractAllocationId>>,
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
    let (descent, plan) = replay(unit, f.id, d, &mut budget, |_, _, _, _| Ok(())).ok()?;
    let paths = open_paths(unit, f, entry, &plan, &mut budget)?;
    let exits = plan
        .paths()
        .map(|(case, blocks)| Some((case, *blocks.last()?)))
        .collect::<Option<_>>()?;
    let summary = ExtractionSummary {
        effects: plan.effects().clone(),
        plan,
        predicate: decl.id,
        descent,
        exits,
    };
    Some((summary, paths))
}

// Only the approved plan, not the searcher, may supply answers during
// frozen replay. Rebuild its physical inputs from the actual declaration.
pub(in crate::verifier) fn open_paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    plan: &Plan<Case>,
    budget: &mut LogicBudget,
) -> Option<Vec<Path>> {
    let [decl] = unit.as_unit().specs.predicates() else {
        return None;
    };
    let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
        return None;
    };
    let mut paths = Vec::new();
    for frontier in plan.frontiers() {
        let (route, boundary) = frontier?;
        let layout = layout(unit, f, d, budget).ok()?;
        let [(root, token)] = operands(unit, f, entry, &layout)?;
        let (forward, backward) = ranges(unit, &layout)?;
        let mut path = Path {
            inverse: false,
            #[cfg(test)]
            case: Some(route.guard),
            boundary,
            member: CHILD,
            direct: None,
            blocks: route.blocks.clone(),
            state: entry.clone(),
            slots: BTreeMap::new(),
            root,
            prototype: entry.allocation(root)?.clone(),
            backward,
            forward,
            layout,
        };
        path.expose(unit, &route.questions, token, budget)?;
        paths.push(path);
    }
    Some(paths)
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
    // Each exposed original is reached exactly once, starting at a live
    // SSA owner and following actual reservations (not memory edges).
    // A detached cycle, duplicate owner or spent reservation has no proof.
    fn check_forest(&self) -> Option<()> {
        if !self.state.loans.is_empty() {
            return None;
        }
        let mut reached = BTreeSet::new();
        for value in self.state.values.values() {
            let AbstractValue::Permission(mut token) = *value else {
                continue;
            };
            if token.availability() != PermissionAvailability::Available {
                continue;
            }
            loop {
                let node = id(token.provenance())?;
                if !reached.insert(node) || token != self.expected_token(node)? {
                    return None;
                }
                let Some(next) = self.slots.get(&node) else {
                    break;
                };
                token = *next;
            }
        }
        (reached.len() == self.state.allocations.len()
            && self.slots.keys().all(|node| reached.contains(node)))
        .then_some(())
    }

    pub fn transport(&mut self, op: &I) -> Option<()> {
        self.check_forest()?;
        match *op {
            I::PermissionAttach { parent, child } => {
                let parent = id(self.permission(parent)?.provenance())?;
                if parent == id(self.permission(child)?.provenance())?
                    || self.slots.contains_key(&parent)
                {
                    return None;
                }
                // Both are distinct roots. Commit only after all checks.
                let token = self.take(child)?;
                self.slots.insert(parent, token);
            }
            I::PermissionDetach {
                result,
                parent,
                pointer,
            } => {
                let parent = id(self.permission(parent)?.provenance())?;
                let child = *self.slots.get(&parent)?;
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
                self.slots.remove(&parent);
            }
            _ => return None,
        }
        Some(())
    }
    pub fn remainder(&self) -> Option<AbstractValue> {
        let binding = self.direct?;
        let token = *self.slots.get(&binding.child)?;
        (token == self.expected_token(binding.tail)?)
            .then_some(AbstractValue::Pointer(self.address(binding.tail)))
    }
    pub fn descend(&mut self, arguments: &[VirValueId], results: &[VirValue]) -> Option<()> {
        self.check_forest()?;
        let [a, p, _] = arguments else { return None };
        let [address, permission] = results else {
            return None;
        };
        let Strict {
            parent,
            child,
            tail,
        } = self.direct?;
        let token = self.permission(*p)?;
        let suffix = *self.slots.get(&child)?;
        let framed = self.expected_token(parent)?;
        let mut available = self.state.values.iter().filter_map(|(&k, &v)| match v {
            AbstractValue::Permission(t)
                if t.availability() == PermissionAvailability::Available && k != *p =>
            {
                Some(t)
            }
            _ => None,
        });
        if parent != self.root
            || self.member != child
            || token != self.expected_token(child)?
            || suffix != self.expected_token(tail)?
            || available.next() != Some(framed)
            || available.next().is_some()
            || self.state.value(*a) != Some(&AbstractValue::Pointer(self.address(child)))
            || self.slots.len() != 1
            || !self.linked(parent, child)?
            || !self.linked(child, tail)?
            || !self.state.loans.is_empty()
        {
            return None;
        }
        // Construct the entire substitution in isolation. Even a late SSA
        // collision must leave both the child and its reservation untouched.
        let mut post = self.state.clone();
        let mut slots = self.slots.clone();
        *post.value_mut(*p)? =
            AbstractValue::Permission(token.with_availability(PermissionAvailability::Consumed));
        let returned = match self.boundary.child_detached()? {
            false => token,
            true => {
                // Eliminate the opaque pre-suffix, including all its old aliases.
                // The existential selected member may be its very first node.
                // It is NOT a fresh heap object and the residual suffix remains
                // attached inside the IH's unopened Child.
                slots.remove(&child)?;
                post.allocations.remove(&tail)?;
                for (&key, &value) in &self.state.values {
                    if let AbstractValue::Pointer(ptr) = value
                        && ptr.provenance() == AbstractProvenance::Known(tail)
                    {
                        *post.value_mut(key)? =
                            crate::verifier::transfer::unknown_value(VirType::Pointer {
                                access: ptr.memory_access()?,
                            });
                    }
                }
                // The direct head survives: forget just the changed forward
                // observation. In particular, don't reinstall a prototype
                // over the predecessor, unrelated fields or their revisions.
                post.allocation_mut(child)?
                    .forget_scalar_contents(self.forward);
                let mut selected = self.prototype.clone();
                for range in [self.forward, self.backward] {
                    selected.record_address_content(
                        range,
                        self.layout.raw,
                        AbstractPointer::null(),
                    );
                }
                post.define_allocation(SELECTED, selected).ok()?;
                slots.insert(SELECTED, token);
                AbstractPermission::new(
                    AbstractProvenance::Known(SELECTED),
                    suffix.range(),
                    suffix.access(),
                    suffix.free_capability(),
                )
            }
        };
        post.define_value(
            address.id,
            AbstractValue::Pointer(self.address(id(returned.provenance())?)),
        )
        .ok()?;
        post.define_value(permission.id, AbstractValue::Permission(returned))
            .ok()?;
        if post.allocation(parent)? != self.state.allocation(parent)? {
            return None;
        }
        self.state = post;
        self.slots = slots;
        self.direct = None;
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

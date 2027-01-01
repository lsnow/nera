//! Constructor partitions for the CFG. The term interpreter checks the
//! equation and all branch choices. Independently, each path transports typed
//! SSA tokens and runs ordinary memory transfers on the exposed components.
use super::*;
use crate::predicate_logic::delivery::word::{self, Strict};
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
    spine: Spine<step::Node>,
    bindings: BTreeMap<step::Node, AbstractAllocationId>,
    boundary: step::Boundary,
    prototype: AbstractAllocation,
    layout: Layout,
    backward: ByteRange,
    forward: ByteRange,
}

// Choose local binders outside the actual entry environment. There is no
// allocation or authority here. Both continuations use the same scope;
// their evidence must agree on the actual input, not on a numbering rule.
fn local_names(
    entry: &ResourceState,
    layout: Layout,
    forward: ByteRange,
    backward: ByteRange,
) -> impl Iterator<Item = AbstractAllocationId> + use<> {
    let mut used: BTreeSet<_> = entry.allocations.keys().copied().collect();
    for value in entry.values.values() {
        let provenance = match value {
            AbstractValue::Pointer(p) => p.provenance(),
            AbstractValue::Permission(p) => p.provenance(),
            _ => continue,
        };
        used.extend(id(provenance));
    }
    for object in entry.allocations.values() {
        for range in [forward, backward] {
            if let Some(ptr) = object.address_content(range, layout.raw) {
                used.extend(id(ptr.provenance()));
            }
        }
    }
    (0..=u32::MAX)
        .rev()
        .map(AbstractAllocationId::External)
        .filter(move |name| !used.contains(name))
}

fn bindings(
    entry: &ResourceState,
    layout: Layout,
    forward: ByteRange,
    backward: ByteRange,
    spine: &Spine<step::Node>,
    separate: Option<AbstractAllocationId>,
    root: AbstractAllocationId,
) -> Option<BTreeMap<step::Node, AbstractAllocationId>> {
    let mut ids = local_names(entry, layout, forward, backward);
    let mut bound = BTreeMap::from([(step::Node::Root, root)]);
    if let Some(item) = separate {
        bound.insert(step::ITEM, item);
    }
    for &name in spine.prefix().names().iter().skip(1) {
        if bound.insert(name, ids.next()?).is_some() {
            return None;
        }
    }
    // One potential existential return in the current algorithm, not an
    // input application. Neither its spelling nor its existence pays an IH.
    if separate.is_none() && !spine.prefix().closed() {
        let result = step::Node::fresh(|n| bound.contains_key(&n))?;
        bound.insert(result, ids.next()?);
    }
    Some(bound)
}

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
            bindings: bindings(entry, layout, forward, backward, &route.spine, None, root)?,
            spine: route.spine.clone(),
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
    // No capture of an existing SSA or link observation by an existential
    // binder. A spent token may remember a retired name, never a new one.
    fn outside(&self, state: &ResourceState, name: AbstractAllocationId, retired: bool) -> bool {
        let known = AbstractProvenance::Known(name);
        state.allocation(name).is_none()
            && !state.values.values().any(|v| match v {
                AbstractValue::Pointer(p) => p.provenance() == known,
                AbstractValue::Permission(p) => {
                    p.provenance() == known
                        && !(retired && p.availability() == PermissionAvailability::Consumed)
                }
                _ => false,
            })
            && state.allocations.values().all(|object| {
                [self.forward, self.backward].into_iter().all(|range| {
                    object
                        .address_content(range, self.layout.raw)
                        .is_none_or(|p| p.provenance() != known)
                })
            })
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
        let binding = self.direct?;
        let Strict {
            parent,
            child,
            tail,
        } = binding;
        let formal = self.boundary.application()?;
        if self.spine.child(formal.parent)? != formal.child
            || self.spine.child(formal.child)? != formal.tail
            || self.original(formal.parent)? != parent
            || self.original(formal.child)? != child
            || self.original(formal.tail)? != tail
        {
            return None;
        }
        let handoff = binding.handoff(self.original(self.boundary.child_operand()?)?)?;
        for node in [parent, child, tail] {
            if !self.matches_storage(self.state.allocation(node)?) {
                return None;
            }
        }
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
        // Withdraw the actual whole child and its reservation exactly once.
        // The pure handoff chooses destinations; it never supplies a token.
        let mut paid = BTreeMap::from([(child, token), (tail, slots.remove(&child)?)]);
        if let Some(hidden) = handoff.hidden {
            if !self.outside(&self.state, handoff.carrier, false) {
                return None;
            }
            let premise = paid.remove(&hidden)?;
            post.allocations.remove(&hidden)?;
            for (&key, &value) in &self.state.values {
                if let AbstractValue::Pointer(ptr) = value
                    && ptr.provenance() == AbstractProvenance::Known(hidden)
                {
                    *post.value_mut(key)? =
                        crate::verifier::transfer::unknown_value(VirType::Pointer {
                            access: ptr.memory_access()?,
                        });
                }
            }
            // Keep the surviving head and its incoming incidence intact.
            // Only its former observation of the hidden suffix is lost.
            post.allocation_mut(handoff.reserved)?
                .forget_scalar_contents(self.forward);
            let mut member = self.prototype.clone();
            member.clear_scalar_contents();
            if member != self.prototype {
                return None;
            }
            let mut cells = word::Cells::new();
            word::expose(&mut cells, &[handoff.carrier], false, false)?;
            for ((_, side), target) in cells {
                let value = target.map_or_else(AbstractPointer::null, |n| self.address(n));
                let range = self.range(side);
                member.record_address_content(range, self.layout.raw, value);
                if member.address_content(range, self.layout.raw) != Some(value) {
                    return None;
                }
            }
            // An existential original under the IH, not a fresh allocation
            // or a claim that the old suffix head itself was selected.
            post.define_allocation(handoff.carrier, member).ok()?;
            let exposed = AbstractPermission::new(
                AbstractProvenance::Known(handoff.carrier),
                premise.range(),
                premise.access(),
                premise.free_capability(),
            );
            if paid.insert(handoff.carrier, exposed).is_some() {
                return None;
            }
        }
        let returned = paid.remove(&handoff.carrier)?;
        let held = paid.remove(&handoff.reserved)?;
        if !paid.is_empty() || slots.insert(handoff.carrier, held).is_some() {
            return None;
        }
        post.define_value(
            address.id,
            AbstractValue::Pointer(self.address(id(returned.provenance())?)),
        )
        .ok()?;
        post.define_value(permission.id, AbstractValue::Permission(returned))
            .ok()?;
        if post.allocation(parent)? != self.state.allocation(parent)?
            || handoff
                .hidden
                .is_some_and(|hidden| !self.outside(&post, hidden, true))
        {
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
            Some(Case::Here) => self.original(step::ITEM)?,
            Some(Case::ThereHit) => self.original(step::ANSWER)?,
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
            || (self.case.is_none()
                && !self
                    .original(step::SUFFIX)
                    .is_some_and(|id| hidden.contains(&id))))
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

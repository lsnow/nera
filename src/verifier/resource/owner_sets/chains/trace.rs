//! All scheduling is derived from the checked straight-line program. The
//! caller cannot supply a favorable snapshot or skip a memory operation.
use super::super::cell::Cell;
use super::*;
use crate::VirBasicBlock;

fn target(id: Option<Id>) -> Address {
    id.map_or(Address::Null, |id| Address::Location(id, 0))
}

pub(super) type Links = BTreeMap<(Id, VirFieldId), Option<Id>>;
#[derive(Clone, Copy)]
pub(super) struct Pair {
    pub prev: Cell,
    pub next: Cell,
}
#[derive(Clone)]
pub(super) struct Trace<'a> {
    function: VirFunctionId,
    block: &'a VirBasicBlock,
    pub(super) memory: &'a VirMemorySchema,
    states: &'a [ResourceState],
    cursor: usize,
    links: Links,
    pub(super) claims: BTreeMap<Id, (Place, Claim)>,
    pub(super) changes: Vec<Change>,
    pub(super) requests: Vec<Request>,
}
impl<'a> Trace<'a> {
    pub(super) fn prefix(
        v: &'a VerificationPreview,
        function: VirFunctionId,
        b: &mut LogicBudget,
    ) -> Result<(Self, VirMemoryAccess), F> {
        let LocalTrace {
            memory,
            block,
            states,
            ..
        } = LocalTrace::get(v, function).ok_or(F::Unsupported)?;
        spend(b, block.instructions.len())?;
        let mut claims = BTreeMap::new();
        let mut element = None;
        let mut cursor = 0;
        for op in &block.instructions {
            match op.instruction {
                I::Allocate {
                    pointer_result,
                    permission_result,
                    element: ty,
                    ..
                } => {
                    let binding = PredicateBinding {
                        pointer: pointer_result.id,
                        permission: permission_result.id,
                    };
                    let id = Id::vir_allocation_site(binding.pointer);
                    if *element.get_or_insert(ty) != ty
                        || claims
                            .insert(
                                id,
                                (
                                    Independent,
                                    Claim {
                                        binding,
                                        revision: 0,
                                    },
                                ),
                            )
                            .is_some()
                    {
                        return Err(F::Coverage);
                    }
                }
                I::Initialize { .. }
                | I::FieldAddress { .. }
                | I::Constant { .. }
                | I::RawAddress { .. } => {}
                _ => break,
            }
            cursor += 1;
        }
        let ty = element.ok_or(F::Coverage)?;
        if !matches!(memory.kind(ty.ty), Some(VirMemoryTypeKind::Struct { .. })) {
            return Err(F::Schema);
        }
        Ok((
            Self {
                function,
                block,
                memory,
                states,
                cursor,
                claims,
                links: BTreeMap::new(),
                changes: vec![],
                requests: vec![],
            },
            ty,
        ))
    }
    pub(super) fn pair(
        &self,
        ty: VirMemoryAccess,
        prev: VirFieldId,
        next: VirFieldId,
    ) -> Result<Pair, F> {
        let prev = Cell::resolve(self.memory, ty, prev).ok_or(F::Schema)?;
        let next = Cell::resolve(self.memory, ty, next).ok_or(F::Schema)?;
        if prev.range.overlaps(next.range) {
            return Err(F::Schema);
        }
        Ok(Pair { prev, next })
    }
    pub(super) fn register(
        &mut self,
        pair: Pair,
        initial: &Lists,
        grouping: Grouping,
    ) -> Result<(), F> {
        let mut seen = BTreeSet::new();
        for (&set, nodes) in &initial.chains {
            for (i, &id) in nodes.iter().enumerate() {
                if !seen.insert(id) {
                    return Err(F::Coverage);
                }
                self.initial(
                    pair,
                    id,
                    (nodes[..i].last().copied(), nodes.get(i + 1).copied()),
                )?;
            }
            if matches!(grouping, Grouping::Whole) {
                self.transfer(Independent, Set(set), nodes)?;
            }
        }
        for &id in &initial.detached {
            if !seen.insert(id) {
                return Err(F::Coverage);
            }
            self.initial(pair, id, (None, None))?;
        }
        if seen.len() != self.claims.len() || seen.len() != self.state().allocations().len() {
            return Err(F::Coverage);
        }
        Ok(())
    }
    pub(super) fn size(&self) -> usize {
        self.claims.len()
    }
    fn initial(&mut self, pair: Pair, id: Id, (left, right): Gap) -> Result<(), F> {
        if !self.claims.contains_key(&id) {
            return Err(F::Coverage);
        }
        whole::check_node_initialized(self.state(), id)
            .map_err(|e| F::Partition(Error::Owner(self.site(), id, e)))?;
        for (cell, value) in [(pair.prev, left), (pair.next, right)] {
            if cell.contents(self.state(), id) != Some(target(value)) {
                return Err(F::Initial(id, cell.field));
            }
            self.links.insert((id, cell.field), value);
        }
        Ok(())
    }
    pub(super) fn state(&self) -> &'a ResourceState {
        &self.states[self.cursor - 1]
    }
    pub(super) fn site(&self) -> VirLocation {
        VirLocation::Instruction {
            function: self.function,
            block: self.block.id,
            ordinal: self.cursor as u64,
        }
    }
    // Stop at the next real effect, not a source line or a proposed index.
    fn effect(&mut self, reading: bool) -> Result<&'a I, F> {
        while let Some(op) = self.block.instructions.get(self.cursor) {
            match &op.instruction {
                I::Constant { .. } | I::FieldAddress { .. } => {}
                I::PointerCompare { .. } | I::Check { .. } if reading => {}
                other => return Ok(other),
            }
            self.cursor += 1;
        }
        Err(F::Unsupported)
    }
    pub(super) fn transfer(&mut self, from: Place, to: Place, nodes: &[Id]) -> Result<(), F> {
        if from == to || nodes.is_empty() {
            return Ok(());
        }
        let mut owners = Vec::new();
        for id in nodes {
            let (place, claim) = self.claims.get_mut(id).ok_or(F::Coverage)?;
            if *place != from {
                return Err(F::Coverage);
            }
            owners.push(*claim);
            *place = to;
            claim.revision = claim.revision.checked_add(1).ok_or(F::Budget)?;
        }
        self.changes.push(Change {
            before: self.site(),
            from,
            to,
            owners,
        });
        Ok(())
    }
    fn request(&mut self, id: Id, cell: Cell, mode: Mode, via: Option<VirValueId>) {
        if let (Set(set), claim) = self.claims[&id] {
            self.requests.push(Request {
                site: self.site(),
                member: Member { set, claim },
                range: cell.range,
                mode,
                via,
            });
        }
    }
    pub(super) fn restore(
        &mut self,
        pair: Pair,
        cut: &Cut,
        (left, right): Gap,
    ) -> Result<Vec<VirLocation>, F> {
        // Close the old gap, then open the new one. For an intra-list move
        // a neighbor may occur on both sides; require only the final delta.
        let mut due = Links::new();
        let (a, b) = cut.outside;
        let first = cut.nodes[0];
        let last = cut.nodes[cut.nodes.len() - 1];
        for (x, y) in [(a, b), (left, Some(first)), (Some(last), right)] {
            if let Some(x) = x {
                due.insert((x, pair.next.field), y);
            }
            if let Some(y) = y {
                due.insert((y, pair.prev.field), x);
            }
        }
        self.replay(pair, due)
    }

    // A replacement candidate never edits the live cursor or request stream.
    pub(super) fn candidate(&self, old: &Links, b: &mut LogicBudget) -> Result<Self, F> {
        spend(
            b,
            self.links.len() + self.claims.len() + self.changes.len() + self.requests.len(),
        )?;
        for (key, value) in old {
            if self.links.get(key) != Some(value) {
                return Err(F::Frame(self.site(), key.0));
            }
        }
        Ok(self.clone())
    }

    /// Consume the complete changed-cell set, in actual instruction order.
    /// Both the single-cut and joint rules stop at the next real effect.
    pub(super) fn replay(&mut self, pair: Pair, mut due: Links) -> Result<Vec<VirLocation>, F> {
        due.retain(|k, v| self.links.get(k) != Some(v));
        let frame = self.state();
        let mut touched = BTreeSet::new();
        let mut writes = Vec::new();
        while !due.is_empty() {
            let op = self.effect(false)?;
            let site = self.site();
            let (I::Store { access, .. } | I::Write { access, .. }) = *op else {
                return Err(F::Missing(site));
            };
            let (id, offset, old, new) =
                link(self.memory, op, self.state(), &self.states[self.cursor])
                    .ok_or(F::Write(site))?;
            let cell = [pair.prev, pair.next]
                .into_iter()
                .find(|c| c.access == access && c.range.start() == offset)
                .ok_or(F::Write(site))?;
            let key = (id, cell.field);
            let expected = due.remove(&key).ok_or(F::Write(site))?;
            if old != Some(target(self.links[&key])) || new != target(expected) {
                return Err(F::Write(site));
            }
            self.request(id, cell, Mode::Write, None);
            self.links.insert(key, expected);
            touched.insert(id);
            writes.push(site);
            self.cursor += 1;
        }
        let after = self.state();
        for (&id, (_, claim)) in &self.claims {
            let binding = claim.binding;
            if frame.value(binding.pointer) != after.value(binding.pointer)
                || frame.value(binding.permission) != after.value(binding.permission)
                || (!touched.contains(&id) && frame.allocation(id) != after.allocation(id))
                || (touched.contains(&id)
                    && [pair.prev, pair.next].iter().any(|cell| {
                        cell.contents(after, id) != Some(target(self.links[&(id, cell.field)]))
                    }))
            {
                return Err(F::Frame(self.site(), id));
            }
        }
        Ok(writes)
    }
    pub(super) fn scan(
        &mut self,
        pair: Pair,
        set: u32,
        chain: &[Id],
        direction: Direction,
    ) -> Result<Observation, F> {
        let mut nodes = chain.to_vec();
        let cell = match direction {
            Direction::Forward => pair.next,
            Direction::Backward => {
                nodes.reverse();
                pair.prev
            }
        };
        let mut via = None;
        let mut loads = Vec::new();
        for (i, &id) in nodes.iter().enumerate() {
            let op = self.effect(true)?;
            let site = self.site();
            let I::Load {
                result,
                pointer,
                access,
                ..
            } = *op
            else {
                return Err(F::Missing(site));
            };
            let Some(AbstractValue::Pointer(p)) = self.state().value(pointer) else {
                return Err(F::Read(site));
            };
            let Some(AbstractValue::Pointer(raw)) = self.states[self.cursor].value(result.id)
            else {
                return Err(F::Read(site));
            };
            let expected = target(nodes.get(i + 1).copied());
            if self.claims[&id].0 != Set(set)
                || cell.access != access
                || address(*p) != Some(Address::Location(id, cell.range.start()))
                || cell.contents(self.state(), id) != Some(expected)
                || address(*raw) != Some(expected)
            {
                return Err(F::Read(site));
            }
            self.request(id, cell, Mode::Read, via);
            via = Some(result.id);
            loads.push(site);
            self.cursor += 1;
        }
        // Include trailing assertions before any subsequent edit.
        self.effect(true)?;
        Ok(Observation::Scanned { nodes, loads })
    }
    pub(super) fn pool(&mut self, set: u32) -> Result<Vec<Id>, F> {
        let ids: Vec<_> = self.claims.keys().copied().collect();
        self.transfer(Independent, Set(set), &ids)?;
        Ok(ids)
    }
    // Compare *all* still-live hooks against the last closed link table,
    // including other hooks of a node modified by this very operation.
    pub(super) fn check_fields(&self, cells: &[Cell], budget: &mut LogicBudget) -> Result<(), F> {
        for &id in self.claims.keys() {
            spend(budget, cells.len())?;
            for &cell in cells {
                let link = self.links.get(&(id, cell.field)).ok_or(F::Coverage)?;
                if cell.contents(self.state(), id) != Some(target(*link)) {
                    return Err(F::Frame(self.site(), id));
                }
            }
        }
        Ok(())
    }
    pub(super) fn cleanup_site(&mut self, id: Id) -> Result<VirLocation, F> {
        let op = self.effect(false)?;
        let site = self.site();
        match *op {
            I::ObjectDrop { pointer, .. } | I::Free { pointer, .. }
                if Id::vir_allocation_site(pointer) == id =>
            {
                Ok(site)
            }
            _ => Err(F::Extra(site)),
        }
    }
    pub(super) fn retire(&mut self, set: u32, id: Id, cells: &[Cell]) -> Result<(), F> {
        if self
            .links
            .iter()
            .any(|(&(source, _), &target)| target == Some(id) || (source == id && target.is_some()))
        {
            return Err(F::Frame(self.site(), id));
        }
        self.transfer(Set(set), Independent, &[id])?;
        if matches!(self.effect(false)?, I::ObjectDrop { .. }) {
            self.cursor += 1;
        }
        if !matches!(self.effect(false)?,I::Free{pointer,..} if Id::vir_allocation_site(*pointer)==id)
        {
            return Err(F::Extra(self.site()));
        }
        self.cursor += 1;
        self.claims.remove(&id);
        for cell in cells {
            self.links.remove(&(id, cell.field));
        }
        Ok(())
    }
    pub(super) fn exhausted(&mut self) -> Result<(), F> {
        if !self.claims.is_empty() {
            return Err(F::Missing(self.site()));
        }
        while let Some(op) = self.block.instructions.get(self.cursor) {
            if !matches!(op.instruction, I::Constant { .. }) {
                return Err(F::Extra(self.site()));
            }
            self.cursor += 1;
        }
        Ok(())
    }
    pub(super) fn finish(&mut self, lists: &Lists) -> Result<(), F> {
        if !matches!(self.effect(false)?, I::ObjectDrop { .. } | I::Free { .. }) {
            return Err(F::Extra(self.site()));
        }
        for (&set, chain) in &lists.chains {
            self.transfer(Set(set), Independent, chain)?;
        }
        for op in &self.block.instructions[self.cursor..] {
            if !matches!(
                op.instruction,
                I::Constant { .. } | I::ObjectDrop { .. } | I::Free { .. }
            ) {
                return Err(F::Extra(self.site()));
            }
            self.cursor += 1;
        }
        Ok(())
    }
}

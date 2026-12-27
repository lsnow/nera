//! Actual node authority stays in Partition. Only the protocol can issue or
//! consume a duty; moving it through a handle does not change its identity.
use super::*;
use symbolic::Theorem;
#[cfg(test)]
mod tests;

struct Duty {
    target: Id,
    issuer: Credential,
}
struct External {
    storage: Id,
    duty: Duty,
}
struct Node {
    // Order of actual initial delivery, never an ordering of SSA numbers.
    birth: usize,
    raw: Ssa,
    value: u64,
    edges: BTreeMap<Field, Duty>,
    // Identities expected from issuance minus consumption, independently
    // compared with all current external and internal holders at closure.
    live: BTreeSet<Credential>,
}
#[derive(Default)]
pub(super) struct Ledger {
    nodes: BTreeMap<Id, Node>,
    external: BTreeMap<Handle, External>,
    next: usize,
}
impl Ledger {
    pub fn empty(&self) -> bool {
        self.external.is_empty() && self.nodes.is_empty()
    }
    fn deliver(&mut self, storage: Id, duty: Duty) -> Result<()> {
        if self
            .external
            .insert(self.next, External { storage, duty })
            .is_some()
        {
            return Err(F::Transfer);
        }
        self.next = self.next.checked_add(1).ok_or(F::Overflow)?;
        Ok(())
    }
    fn select(&self, t: &mut Trace<'_>, h: Handle) -> Result<(Ssa, &Duty)> {
        let e = self.external.get(&h).ok_or(F::Inactive(h))?;
        let x = t.load(e.storage, t.spec.slot)?;
        let n = self.nodes.get(&e.duty.target).ok_or(F::Transfer)?;
        t.points_to(x, n.raw)?;
        Ok((x, &e.duty))
    }
    fn consume(&mut self, t: &mut Trace<'_>, h: Handle) -> Result<Duty> {
        let e = self.external.remove(&h).ok_or(F::Inactive(h))?;
        t.clear(e.storage, t.spec.slot)?;
        t.free(e.storage)?;
        Ok(e.duty)
    }
    pub fn create(
        &mut self,
        t: &mut Trace<'_>,
        value: u64,
        children: &[Option<Handle>],
        b: &mut LogicBudget,
    ) -> Result<()> {
        if children.len() != t.spec.links.len() {
            return Err(F::Schema);
        }
        let id = t.alloc(t.node)?;
        let raw = t.raw(id)?;
        t.init(id, t.spec.count, 1)?;
        t.init(id, t.spec.payload, value)?;
        let mut edges = BTreeMap::new();
        for (&field, &child) in t.spec.links.iter().zip(children) {
            if let Some(h) = child {
                let e = self.external.get(&h).ok_or(F::Inactive(h))?;
                let ptr = t.load(e.storage, t.spec.slot)?;
                t.write(id, field, ptr)?;
                edges.insert(field, self.consume(t, h)?);
            } else {
                t.clear(id, field)?;
            }
        }
        let storage = t.alloc(t.handle)?;
        t.write(storage, t.spec.slot, raw)?;
        t.transfer(id, true, b)?;
        if self
            .nodes
            .insert(
                id,
                Node {
                    birth: self.next,
                    raw,
                    value,
                    edges,
                    live: [Credential(storage)].into(),
                },
            )
            .is_some()
        {
            return Err(F::Transfer);
        }
        self.deliver(
            storage,
            Duty {
                target: id,
                issuer: Credential(storage),
            },
        )
    }
    pub fn duplicate(
        &mut self,
        t: &mut Trace<'_>,
        h: Handle,
        limit: u64,
        add: &Theorem<'_, Field>,
        b: &mut LogicBudget,
    ) -> Result<bool> {
        let (ptr, duty) = self.select(t, h)?;
        let id = duty.target;
        let n = self.nodes.get_mut(&id).ok_or(F::Transfer)?;
        if !t.increment(id, n.live.len() as u64, limit, b)? {
            return Ok(false);
        }
        let storage = t.alloc(t.handle)?;
        t.write(storage, t.spec.slot, ptr)?;
        let before = n.live.clone();
        let issuer = Credential(storage);
        if !n.live.insert(issuer) {
            return Err(F::Transfer);
        }
        add.compare(&before, issuer, &n.live, b)?;
        self.deliver(storage, Duty { target: id, issuer })?;
        Ok(true)
    }
    pub fn read(
        &self,
        t: &mut Trace<'_>,
        h: Handle,
        path: &[Field],
        b: &mut LogicBudget,
    ) -> Result<(Read, Ssa)> {
        b.charge(1 + path.len())?;
        let (_, mut duty) = self.select(t, h)?;
        for &f in path {
            let src = duty.target;
            duty = self
                .nodes
                .get(&src)
                .and_then(|n| n.edges.get(&f))
                .ok_or(F::Path)?;
            let p = t.load(src, f)?;
            t.points_to(p, self.nodes.get(&duty.target).ok_or(F::Path)?.raw)?;
        }
        let target = duty.target;
        let (ssa, bytes, site) = t.borrow(target, b)?;
        let value = self.nodes[&target].value;
        if !matches!(t.state().value(ssa),Some(AbstractValue::U64(x)) if x.exact_value()==Some(value))
        {
            return Err(F::Immutable);
        }
        Ok((
            Read {
                target,
                issuer: duty.issuer,
                value,
                bytes,
                site,
            },
            ssa,
        ))
    }
    pub fn release(
        &mut self,
        t: &mut Trace<'_>,
        h: Handle,
        take: &Theorem<'_, Field>,
        b: &mut LogicBudget,
    ) -> Result<Option<Id>> {
        self.select(t, h)?;
        let Duty { target: id, issuer } = self.consume(t, h)?;
        let n = self.nodes.get_mut(&id).ok_or(F::Transfer)?;
        let before = n.live.clone();
        let last = t.decrement(id, before.len() as u64, b)?;
        if !n.live.remove(&issuer) || last != n.live.is_empty() {
            return Err(F::Count);
        }
        take.compare(&n.live, issuer, &before, b)?;
        if !last {
            return Ok(None);
        }
        // No other entry may open this owner. The only work permitted now
        // is to surrender every outgoing duty and consume the original.
        let mut node = self.nodes.remove(&id).ok_or(F::Reclaim)?;
        t.transfer(id, false, b)?;
        for &field in &t.spec.links {
            if let Some(child) = node.edges.remove(&field) {
                let storage = t.alloc(t.handle)?;
                let p = t.load(id, field)?;
                t.write(storage, t.spec.slot, p)?;
                t.clear(id, field)?;
                self.deliver(storage, child)?;
            }
        }
        if !node.edges.is_empty() {
            return Err(F::Outstanding);
        }
        t.free(id)?;
        Ok(Some(id))
    }
    pub fn close(&self, t: &Trace<'_>, b: &mut LogicBudget) -> Result<Snapshot> {
        b.charge(1 + self.external.len() + self.nodes.len() + t.state().allocations().len())?;
        let mut counts = BTreeMap::new();
        let mut obligations = BTreeMap::new();
        let mut seen = BTreeMap::<Id, BTreeSet<Credential>>::new();
        let mut register = |d: &Duty, holder| {
            if obligations.insert(d.issuer, (d.target, holder)).is_some() {
                return Err(F::Transfer);
            }
            seen.entry(d.target).or_default().insert(d.issuer);
            Ok(())
        };
        let mut handles = BTreeSet::new();
        for (&h, e) in &self.external {
            if !handles.insert(e.storage) {
                return Err(F::Transfer);
            }
            t.link(e.storage, t.spec.slot, Some(e.duty.target))?;
            register(&e.duty, Holder::External(h, e.storage))?;
        }
        for (&id, n) in &self.nodes {
            b.charge(2 + t.spec.links.len() + n.live.len())?;
            if t.word(id, t.spec.payload)? != n.value {
                return Err(F::Immutable);
            }
            counts.insert(id, t.word(id, t.spec.count)?);
            for &f in &t.spec.links {
                let edge = n.edges.get(&f);
                t.link(id, f, edge.map(|d| d.target))?;
                if let Some(d) = edge {
                    // Edges are immutable. Each target already existed before
                    // this parent was created, hence all paths strictly descend.
                    if self
                        .nodes
                        .get(&d.target)
                        .is_none_or(|child| child.birth >= n.birth)
                    {
                        return Err(F::Transfer);
                    }
                    register(d, Holder::Edge(id, f))?;
                }
            }
        }
        for (&id, n) in &self.nodes {
            if n.live.is_empty()
                || seen.remove(&id).as_ref() != Some(&n.live)
                || counts[&id] != n.live.len() as u64
            {
                return Err(F::Count);
            }
        }
        if !seen.is_empty() || t.partition.rows().len() != self.nodes.len() + handles.len() {
            return Err(F::Outstanding);
        }
        for (id, place, claim) in t.partition.rows() {
            t.verify(id, claim)?;
            if !match place {
                Place::Independent => handles.contains(&id) && claim.revision == 0,
                Place::Set(0) => self.nodes.contains_key(&id) && claim.revision == 1,
                _ => false,
            } {
                return Err(F::Authority);
            }
        }
        if t.state().allocations().keys().any(|&id| {
            t.partition.element(id).is_none() && !symbolic::induction::dead(t.state(), id)
        }) {
            return Err(F::Authority);
        }
        Ok(Snapshot {
            at: t.last()?,
            counts,
            obligations,
        })
    }
}

//! Linear field responsibilities, separate from the unique whole-owner
//! partition. A hook is a set of disjoint direct link cells, not their convex
//! hull. No field responsibility is a permission, loan or release token.
use super::*;
use super::{
    access::{Mode, Request},
    cell::Cell,
};
use crate::VirFieldId;
#[cfg(test)]
mod tests;

/// `Independent` means this hook is detached, not that the object is free.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stamp {
    pub node: Id,
    pub hook: u32,
    pub place: Place,
    pub revision: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Use {
    pub site: VirLocation,
    pub stamp: Stamp,
    pub field: VirFieldId,
    pub range: ByteRange,
    pub mode: Mode,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Budget,
    Schema,
    Duplicate(VirFieldId),
    Unclaimed(VirFieldId),
    Missing(Id, u32),
    Source(Id, u32),
    Stale { expected: Stamp, actual: Stamp },
    Access(VirLocation, u32),
    Outstanding(VirLocation, Stamp),
}
use self::Failure as F;
fn spend(b: &mut LogicBudget, n: usize) -> Result<(), F> {
    b.charge(n).map_err(|_| F::Budget)
}

// Keys are actual offsets of cells resolved against a single nominal type.
// A hook number has no meaning outside this run.
pub(super) struct Layout {
    fields: BTreeMap<u64, (u32, Cell)>,
    hooks: BTreeSet<u32>,
}
impl Layout {
    pub fn split<const N: usize>(
        memory: &VirMemorySchema,
        element: VirMemoryAccess,
        groups: impl Iterator<Item = (u32, [VirFieldId; N])>,
        budget: &mut LogicBudget,
    ) -> Result<Self, F> {
        Self::groups(memory, element, groups, budget)
    }
    /// Different roles need not have the same number of direct link cells.
    pub fn groups<I: AsRef<[VirFieldId]>>(
        memory: &VirMemorySchema,
        element: VirMemoryAccess,
        groups: impl Iterator<Item = (u32, I)>,
        budget: &mut LogicBudget,
    ) -> Result<Self, F> {
        let mut remaining = Cell::all(memory, element, budget)
            .map_err(|e| if e == E::Budget { F::Budget } else { F::Schema })?;
        let mut fields = BTreeMap::new();
        let mut hooks = BTreeSet::new();
        for (hook, ids) in groups {
            let ids = ids.as_ref();
            spend(budget, ids.len() + 1)?;
            if ids.is_empty() || !hooks.insert(hook) {
                return Err(F::Schema);
            }
            for &field in ids {
                let cell = Cell::resolve(memory, element, field).ok_or(F::Schema)?;
                let offset = cell.range.start();
                let actual = remaining.remove(&offset).ok_or(F::Duplicate(field))?;
                if actual.field != field
                    || actual.range != cell.range
                    || actual.access != cell.access
                {
                    return Err(F::Schema);
                }
                fields.insert(offset, (hook, actual));
            }
        }
        if let Some(cell) = remaining.values().next() {
            return Err(F::Unclaimed(cell.field));
        }
        Ok(Self { fields, hooks })
    }
    pub fn cells(&self) -> Vec<Cell> {
        self.fields.values().map(|&(_, cell)| cell).collect()
    }
    pub fn usage(
        &self,
        hook: u32,
        allowed: [Place; 2],
        r: &Request,
        book: &Book,
    ) -> Result<Use, F> {
        let (owner, cell) = self
            .fields
            .get(&r.range.start())
            .ok_or(F::Access(r.site, hook))?;
        if *owner != hook || r.range != cell.range {
            return Err(F::Access(r.site, hook));
        }
        let id = Id::vir_allocation_site(r.member.claim.binding.pointer);
        let stamp = book.get(id, hook)?;
        if !allowed.contains(&stamp.place) {
            return Err(F::Source(id, hook));
        }
        Ok(Use {
            site: r.site,
            stamp,
            field: cell.field,
            range: r.range,
            mode: r.mode,
        })
    }
    pub fn book(&self, ids: &[Id], b: &mut LogicBudget) -> Result<Book, F> {
        let mut live = BTreeMap::new();
        for &node in ids {
            spend(b, self.hooks.len())?;
            let hooks = self
                .hooks
                .iter()
                .map(|&hook| {
                    (
                        hook,
                        Stamp {
                            node,
                            hook,
                            place: Place::Independent,
                            revision: 0,
                        },
                    )
                })
                .collect();
            if live.insert(node, hooks).is_some() {
                return Err(F::Schema);
            }
        }
        Ok(Book {
            live,
            required: self.hooks.clone(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Book {
    required: BTreeSet<u32>,
    live: BTreeMap<Id, BTreeMap<u32, Stamp>>,
}
impl Book {
    pub(super) fn get(&self, id: Id, hook: u32) -> Result<Stamp, F> {
        self.live
            .get(&id)
            .and_then(|row| row.get(&hook))
            .filter(|s| s.hook == hook && s.node == id)
            .copied()
            .ok_or(F::Missing(id, hook))
    }
    pub fn require(&self, expected: Stamp) -> Result<(), F> {
        let actual = self.get(expected.node, expected.hook)?;
        if actual != expected {
            return Err(F::Stale { expected, actual });
        }
        Ok(())
    }
    // Preflight all changes, including the last revision and commit charge.
    pub fn change(
        &mut self,
        hook: u32,
        from: Place,
        to: Place,
        nodes: &[Id],
        b: &mut LogicBudget,
    ) -> Result<(), F> {
        self.redistribute(hook, nodes.iter().map(|&node| (node, from, to)), b)
    }
    // Every source refers to the same old book, even when the destination
    // of one run is the source of another. Commit all revisions together.
    pub(super) fn redistribute(
        &mut self,
        hook: u32,
        moves: impl ExactSizeIterator<Item = (Id, Place, Place)>,
        b: &mut LogicBudget,
    ) -> Result<(), F> {
        spend(b, moves.len())?;
        let mut updates = BTreeMap::new();
        for (node, from, to) in moves {
            let mut stamp = self.get(node, hook)?;
            if stamp.place != from {
                return Err(F::Source(node, hook));
            }
            if from != to {
                stamp.revision = stamp.revision.checked_add(1).ok_or(F::Budget)?;
                stamp.place = to;
            }
            if updates.insert(node, stamp).is_some() {
                return Err(F::Source(node, hook));
            }
        }
        spend(b, 1)?;
        for (id, stamp) in updates {
            self.live
                .get_mut(&id)
                .expect("preflight")
                .insert(hook, stamp);
        }
        Ok(())
    }
    pub fn reclaim(
        &mut self,
        site: VirLocation,
        node: Id,
        b: &mut LogicBudget,
    ) -> Result<BTreeMap<u32, Stamp>, F> {
        let hooks = self.live.get(&node).ok_or(F::Schema)?;
        spend(b, self.required.len())?;
        if !hooks.keys().eq(self.required.iter()) {
            return Err(F::Schema);
        }
        for &hook in &self.required {
            let stamp = self.get(node, hook)?;
            if stamp.place != Place::Independent {
                return Err(F::Outstanding(site, stamp));
            }
        }
        spend(b, 1)?;
        self.live.remove(&node).ok_or(F::Schema)
    }
}

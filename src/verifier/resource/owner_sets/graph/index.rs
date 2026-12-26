//! Index by original allocation, not key or address bits. An incidence is a
//! particular source field: parallel arcs are distinct even at one source.
use super::*;
#[cfg(test)]
mod tests;

type Incoming = BTreeMap<Id, BTreeSet<Edge>>;
#[derive(Default, Debug, PartialEq, Eq)]
#[cfg_attr(test, derive(Clone))]
pub(super) struct Index {
    incoming: Incoming,
}
impl Index {
    pub fn target(&self, site: VirLocation, edge: Edge, value: Address) -> Result<Option<Id>, F> {
        match value {
            Address::Null => Ok(None),
            Address::Location(id, 0) if self.incoming.contains_key(&id) => Ok(Some(id)),
            _ => Err(F::Target { site, edge, value }),
        }
    }

    fn observe(
        &self,
        state: &ResourceState,
        site: VirLocation,
        source: Id,
        cell: Cell,
    ) -> Result<(Edge, Option<Id>), F> {
        let edge = Edge {
            source,
            field: cell.field,
        };
        let value = cell.contents(state, source).ok_or(F::Unknown(site, edge))?;
        Ok((edge, self.target(site, edge, value)?))
    }

    // Publish a construction batch simultaneously: links within the batch
    // (including self-links) do not depend on initialization order.
    pub fn publish(
        &mut self,
        state: &ResourceState,
        site: VirLocation,
        nodes: &BTreeSet<Id>,
        cells: &Cells,
        budget: &mut LogicBudget,
    ) -> Result<usize, F> {
        spend(budget, nodes.len())?;
        let mut additions = Vec::new();
        for &id in nodes {
            if self.incoming.contains_key(&id) {
                return Err(F::Coverage(site));
            }
            spend(budget, cells.len())?;
            for cell in cells.values() {
                let edge = Edge {
                    source: id,
                    field: cell.field,
                };
                let value = cell.contents(state, id).ok_or(F::Unknown(site, edge))?;
                match value {
                    Address::Null => {}
                    Address::Location(target, 0)
                        if nodes.contains(&target) || self.incoming.contains_key(&target) =>
                    {
                        additions.push((target, edge));
                    }
                    _ => return Err(F::Target { site, edge, value }),
                }
            }
        }
        spend(budget, 1)?;
        for &id in nodes {
            self.incoming.insert(id, BTreeSet::new());
        }
        for &(target, edge) in &additions {
            self.incoming
                .get_mut(&target)
                .expect("checked member or batch")
                .insert(edge);
        }
        Ok(additions.len())
    }
    pub fn redirect(
        &mut self,
        site: VirLocation,
        edge: Edge,
        old: Option<Id>,
        new: Option<Id>,
    ) -> Result<(), F> {
        if let Some(id) = old
            && !self
                .incoming
                .get(&id)
                .is_some_and(|edges| edges.contains(&edge))
        {
            return Err(F::Index(site));
        }
        if old == new {
            return Ok(());
        }
        if let Some(id) = new
            && !self
                .incoming
                .get(&id)
                .is_some_and(|edges| !edges.contains(&edge))
        {
            return Err(F::Index(site));
        }
        if let Some(id) = old {
            self.incoming
                .get_mut(&id)
                .expect("checked old")
                .remove(&edge);
        }
        if let Some(id) = new {
            self.incoming
                .get_mut(&id)
                .expect("checked new")
                .insert(edge);
        }
        Ok(())
    }

    /// The full pre-drop heap, not an indegree counter, certifies absence.
    /// Exclude only the departing source: its outgoing edges, including any
    /// loops to itself, disappear together. Nothing commits on a late error.
    pub fn remove(
        &mut self,
        state: &ResourceState,
        site: VirLocation,
        id: Id,
        cells: &Cells,
        budget: &mut LogicBudget,
    ) -> Result<Observation, F> {
        spend(budget, state.allocations().len())?;
        let mut actual = Incoming::new();
        for (&node, allocation) in state.allocations() {
            match (allocation.liveness(), allocation.ownership()) {
                (LivenessState::Live, OwnershipState::Owned) => {
                    actual.insert(node, BTreeSet::new());
                }
                (LivenessState::Dead, OwnershipState::Unowned) => {}
                _ => return Err(F::Coverage(site)),
            }
        }
        if !actual.contains_key(&id) || !actual.keys().eq(self.incoming.keys()) {
            return Err(F::Coverage(site));
        }
        let mut outgoing = Vec::new();
        for &source in self.incoming.keys() {
            spend(budget, cells.len())?;
            for &cell in cells.values() {
                let (edge, target) = self.observe(state, site, source, cell)?;
                if let Some(target) = target {
                    actual.get_mut(&target).ok_or(F::Index(site))?.insert(edge);
                    if source == id {
                        outgoing.push((edge, target));
                    }
                }
            }
        }
        if self.incoming != actual {
            return Err(F::Index(site));
        }
        if let Some(&edge) = actual[&id].iter().find(|edge| edge.source != id) {
            return Err(F::Incoming {
                site,
                target: id,
                edge,
            });
        }
        let checked_cells = actual.len() * cells.len();
        spend(budget, outgoing.len() + 1)?;
        actual.remove(&id);
        for &(edge, target) in &outgoing {
            if target != id
                && !actual
                    .get_mut(&target)
                    .is_some_and(|edges| edges.remove(&edge))
            {
                return Err(F::Index(site));
            }
        }
        self.incoming = actual;
        Ok(Observation::Removed {
            vertex: id,
            checked_cells,
            outgoing,
        })
    }
}

//! Finite authoritative partial maps. The open state is local to one update:
//! there is no continuation, callback or alias carrying an open invariant.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Manager {
    id: Id,
    key: Authority,
    registrations: BTreeMap<usize, Ticket>,
}
impl Manager {
    /// Exact complement on *indices*, independent of the locations or
    /// partition of all external fragments. This is not a list supplied
    /// by the holder of the fragment being consumed.
    fn preserve(&self, keep: &[Ticket]) -> Result<(), R> {
        let mut rest = self.registrations.clone();
        for &ticket in keep {
            if rest.remove(&ticket.index) != Some(ticket) {
                return Err(R::Frame);
            }
        }
        if !rest.is_empty() {
            return Err(R::Frame);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct World {
    // A raw original must pass through the representation and be extracted
    // again before cleanup. Nothing in this table is a physical capability.
    raw: BTreeMap<Id, bool>,
    managers: BTreeMap<Place, Manager>,
    held: BTreeMap<Place, Held>,
}
impl World {
    pub fn initial(event: &Event) -> Self {
        Self {
            raw: event.before.keys().map(|&id| (id, false)).collect(),
            managers: BTreeMap::new(),
            held: BTreeMap::new(),
        }
    }
    pub fn weight(&self) -> usize {
        self.raw.len() + self.managers.len() + self.held.len()
    }
    /// Only the current revision is abstracted at a cut. The actual instance,
    /// every registration, issuance and most recent move must still agree.
    pub fn at_cut(mut self, revision: usize, moves: &[(Place, Place)]) -> Result<Self, R> {
        let mut old = std::mem::take(&mut self.held);
        for &(from, to) in moves {
            self.vacant(to)?;
            self.held.insert(to, old.remove(&from).ok_or(R::Missing)?);
        }
        if !old.is_empty() {
            return Err(R::Outstanding);
        }
        for m in self.managers.values_mut() {
            m.key.revision = revision;
        }
        Ok(self)
    }
    fn vacant(&self, at: Place) -> Result<(), R> {
        if self.held.contains_key(&at) || self.managers.contains_key(&at) {
            Err(R::Occupied)
        } else {
            Ok(())
        }
    }
    fn open(&mut self, at: Place, key: Authority) -> Result<Manager, R> {
        let m = self.managers.remove(&at).ok_or(R::Authority)?;
        if key.instance != m.key.instance {
            return Err(R::Instance);
        }
        if key.revision != m.key.revision {
            return Err(R::Stale);
        }
        Ok(m)
    }
    fn consume(&mut self, from: Place, take: Held) -> Result<(), R> {
        let actual = self.held.remove(&from).ok_or(R::Missing)?;
        if actual.ticket.instance != take.ticket.instance {
            return Err(R::Instance);
        }
        if actual != take {
            return Err(R::Stale);
        }
        Ok(())
    }
    /// Check the separating product and the instance-indexed bijection at
    /// every boundary, including after an SSA renaming on a control edge.
    fn invariant(&self, rows: &trace::Rows, slots: &[Slot]) -> Result<(), R> {
        let mut remaining: BTreeSet<_> = rows.keys().copied().collect();
        let mut owed = BTreeSet::new();
        for &id in self.raw.keys() {
            if !remaining.remove(&id) {
                return Err(R::Owner);
            }
        }
        for m in self.managers.values() {
            if !remaining.remove(&m.id) {
                return Err(R::Owner);
            }
            for (i, slot) in slots.iter().enumerate() {
                let expected = match m.registrations.get(&i) {
                    Some(t) if t.instance == m.key.instance && t.index == i && owed.insert(*t) => {
                        slot.full
                    }
                    Some(_) => return Err(R::Frame),
                    None => slot.empty,
                };
                if rows[&m.id].words[i] != expected {
                    return Err(R::Representation);
                }
            }
        }
        if !remaining.is_empty() {
            return Err(R::Owner);
        }
        for (place, h) in &self.held {
            if self.managers.contains_key(place) || !owed.remove(&h.ticket) {
                return Err(R::Frame);
            }
        }
        if !owed.is_empty() {
            return Err(R::Outstanding);
        }
        Ok(())
    }
    /// Consume this continuation. Late failure drops the entire private world.
    pub fn apply(
        mut self,
        step: usize,
        s: &Step,
        event: &Event,
        slots: &[Slot],
    ) -> Result<Self, R> {
        self.invariant(&event.before, slots)?;
        let mut end = &event.before;
        match (s.objective.action, &s.rule) {
            (
                a @ (Action::Pack { into, .. } | Action::PackReturned { into, .. }),
                Rule::Seal(binding),
            ) => {
                self.vacant(into)?;
                let id = match a {
                    Action::Pack { allocation, .. } => Id::vir_allocation_site(allocation),
                    Action::PackReturned { owner, .. } => owner,
                    _ => return Err(R::Rule),
                };
                self.raw.remove(&id).ok_or(R::Owner)?;
                if event.before[&id].binding != *binding {
                    return Err(R::Owner);
                }
                self.managers.insert(
                    into,
                    Manager {
                        id,
                        key: Authority {
                            instance: step,
                            revision: step,
                        },
                        registrations: BTreeMap::new(),
                    },
                );
            }
            (Action::Unpack { manager }, Rule::Extract(key)) => {
                let m = self.open(manager, *key)?;
                if !m.registrations.is_empty() {
                    return Err(R::Outstanding);
                }
                if self.raw.insert(m.id, true).is_some() {
                    return Err(R::Owner);
                }
            }
            (Action::Pass { from, to }, Rule::Move(h)) => {
                self.vacant(to)?;
                self.consume(from, *h)?;
                self.held.insert(
                    to,
                    Held {
                        ticket: h.ticket,
                        bound: step,
                    },
                );
            }
            (
                Action::Issue {
                    manager,
                    index,
                    into: holder,
                },
                Rule::Insert { open, .. },
            )
            | (
                Action::Recall {
                    manager,
                    index,
                    from: holder,
                },
                Rule::Remove { open, .. },
            ) => {
                let mut m = self.open(manager, *open)?;
                let Effect::Write {
                    id,
                    index: actual,
                    word,
                } = event.effect
                else {
                    return Err(R::Effect);
                };
                if m.id != id {
                    return Err(R::Owner);
                }
                if actual != index {
                    return Err(R::Index);
                }
                let slot = slots.get(index).ok_or(R::Index)?;
                match &s.rule {
                    Rule::Insert { keep, .. } => {
                        if manager == holder || m.registrations.contains_key(&index) {
                            return Err(R::Occupied);
                        }
                        self.vacant(holder)?;
                        m.preserve(keep)?;
                        if word != slot.full {
                            return Err(R::Representation);
                        }
                        let ticket = Ticket {
                            instance: m.key.instance,
                            index,
                            issued: step,
                        };
                        m.registrations.insert(index, ticket);
                        self.held.insert(
                            holder,
                            Held {
                                ticket,
                                bound: step,
                            },
                        );
                    }
                    Rule::Remove { take, keep, .. } => {
                        self.consume(holder, *take)?;
                        if take.ticket.instance != m.key.instance {
                            return Err(R::Instance);
                        }
                        if take.ticket.index != index {
                            return Err(R::Index);
                        }
                        if m.registrations.remove(&index) != Some(take.ticket) {
                            return Err(R::Stale);
                        }
                        m.preserve(keep)?;
                        if word != slot.empty {
                            return Err(R::Representation);
                        }
                    }
                    _ => return Err(R::Rule),
                }
                m.key.revision = step;
                self.managers.insert(manager, m);
                end = event.after.as_ref().ok_or(R::Effect)?;
            }
            (Action::Free, Rule::Release(binding)) => {
                let Effect::Free(id) = event.effect else {
                    return Err(R::Effect);
                };
                if self.raw.remove(&id) != Some(true) {
                    return Err(R::Outstanding);
                }
                if event.before[&id].binding != *binding {
                    return Err(R::Owner);
                }
                end = event.after.as_ref().ok_or(R::Effect)?;
            }
            (Action::Control, Rule::Control) => {
                if matches!(event.effect, Effect::Return) && self.weight() != 0 {
                    return Err(R::Outstanding);
                }
            }
            _ => return Err(R::Rule),
        }
        self.invariant(end, slots)?;
        Ok(self)
    }
}

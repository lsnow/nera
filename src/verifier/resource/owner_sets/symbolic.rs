//! Conditional pool laws and their checked instances. In the optional finite
//! audit identities annotate partition rows, never raw links. Production CFG
//! induction separately requires real permission slots for a sealed suffix.
use super::*;
use crate::predicate_logic::{LogicError, sets::Scope};
use std::collections::BTreeSet;
pub(in crate::verifier) mod induction;
pub use induction::{Incoming, PoolEvent, PoolProof, Record};
mod law;
pub use law::{Derivation, Direction, Law, Regroup, Responsibility, Theorem};
#[cfg(test)]
mod tests;

/// Qualified occurrence in one replay world. Not an SSA index, runtime
/// address, allocation slot, membership revision or permission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Identity(Scope, u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Birth {
    pub site: VirLocation,
    pub allocation: Id,
    pub object: Identity,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer {
    pub site: VirLocation,
    pub object: Identity,
    pub from: Place,
    pub to: Place,
    pub before: Claim,
    pub revision: usize,
    /// Cardinalities of the two residual pools; None means independent.
    pub source_rest: Option<usize>,
    pub target_rest: Option<usize>,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Witnesses {
    pub births: Vec<Birth>,
    pub transfers: Vec<Transfer>,
    pub retired: Vec<(VirLocation, Identity)>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    /// Includes the symbolic work: both checks share one traversal.
    pub partition: Report,
    pub witnesses: Witnesses,
}

/// Retain the original preview and function, not a caller-supplied scope.
/// Rechecking the same world reconstructs the same allocation occurrences.
#[derive(Debug)]
pub struct World<'a> {
    v: &'a VerificationPreview,
    f: VirFunctionId,
    scope: Scope,
}
impl<'a> World<'a> {
    pub fn new(v: &'a VerificationPreview, f: VirFunctionId) -> Result<Self, E> {
        Ok(Self {
            v,
            f,
            scope: Scope::new().map_err(error)?,
        })
    }
    pub fn check(
        &self,
        plan: &Plan,
        changes: &[Change],
        b: &mut LogicBudget,
    ) -> Result<Checked, E> {
        let mut audit = Audit::new(self.scope);
        let partition = walk(self.v, self.f, plan, changes, None, Some(&mut audit), b)?;
        if !audit.ids.live.is_empty() {
            return Err(E::Unsupported);
        }
        Ok(Checked {
            partition,
            witnesses: audit.witnesses,
        })
    }
    /// Never accepts a witness in lieu of replaying the original plan.
    pub fn replay(
        &self,
        plan: &Plan,
        changes: &[Change],
        expected: &Witnesses,
        b: &mut LogicBudget,
    ) -> Result<Checked, E> {
        let mut actual = self.check(plan, changes, b)?;
        let n = actual.witnesses.births.len()
            + actual.witnesses.transfers.len()
            + actual.witnesses.retired.len();
        charge(b, n)?;
        if &actual.witnesses != expected {
            return Err(E::Symbolic(LogicError::StaleInstance));
        }
        actual.partition.logic_steps += n;
        Ok(actual)
    }
}
fn error(e: LogicError) -> E {
    match e {
        LogicError::Budget => E::Budget,
        e => E::Symbolic(e),
    }
}

struct Identities {
    scope: Scope,
    next: u64,
    live: BTreeMap<Id, Identity>,
}
impl Identities {
    /// Called only for an acquisition already checked by Partition::step.
    fn acquire(&mut self, id: Id) -> Result<Identity, E> {
        let next = self
            .next
            .checked_add(1)
            .ok_or(E::Symbolic(LogicError::Overflow))?;
        if self.live.contains_key(&id) {
            return Err(E::Symbolic(LogicError::StaleInstance));
        }
        let x = Identity(self.scope, self.next);
        self.live.insert(id, x);
        self.next = next;
        Ok(x)
    }
    fn current(&self, id: Id) -> Result<Identity, E> {
        self.live
            .get(&id)
            .copied()
            .ok_or(E::Symbolic(LogicError::MissingWitness))
    }
}

pub(super) struct Audit {
    ids: Identities,
    witnesses: Witnesses,
}
impl Audit {
    fn new(scope: Scope) -> Self {
        Self {
            ids: Identities {
                scope,
                next: 0,
                live: BTreeMap::new(),
            },
            witnesses: Witnesses::default(),
        }
    }
    pub(super) fn observe(
        &mut self,
        site: VirLocation,
        op: &I,
        event: &Event,
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        charge(b, 1)?;
        match *event {
            Event::Acquired { id, binding } => {
                if !matches!(op, I::Allocate { pointer_result, permission_result, .. }
                    if pointer_result.id == binding.pointer
                    && permission_result.id == binding.permission
                    && Id::vir_allocation_site(binding.pointer) == id)
                {
                    return Err(E::Binding(site, id));
                }
                let object = self.ids.acquire(id)?;
                self.witnesses.births.push(Birth {
                    site,
                    allocation: id,
                    object,
                });
            }
            Event::Released { id, .. } => {
                let x = self.ids.live.remove(&id).ok_or(E::Release(site, id))?;
                self.witnesses.retired.push((site, x));
            }
            Event::Rebound { id, .. } => {
                self.ids.current(id)?;
            }
            Event::Link { .. } => {}
            Event::Changed { .. } => return Err(E::Unsupported),
        }
        Ok(())
    }
    /// Compare both exact projections, including the frame. The candidate
    /// must first pass the *real* all-owner preflight. A batch is then
    /// factored into singleton laws without publishing intermediate places.
    pub(super) fn change(
        &mut self,
        p: &mut Partition,
        state: &ResourceState,
        memory: &VirMemorySchema,
        c: &Change,
        b: &mut LogicBudget,
    ) -> Result<Event, E> {
        charge(b, p.rows().len())?;
        charge(b, p.type_count())?;
        let mut candidate = p.clone();
        let event = candidate.change(state, memory, c, b)?;
        let mut rows: BTreeMap<_, _> = p
            .rows()
            .map(|(id, place, claim)| (id, (place, claim)))
            .collect();
        if self.ids.live.keys().ne(rows.keys()) {
            return Err(E::Unsupported);
        }
        let mut source = BTreeSet::new();
        let mut target = BTreeSet::new();
        for (&id, &(place, _)) in &rows {
            charge(b, 1)?;
            if place == c.from {
                source.insert(self.ids.current(id)?);
            }
            if place == c.to {
                target.insert(self.ids.current(id)?);
            }
        }
        let mut batch = vec![];
        for &before in &c.owners {
            let id = Id::vir_allocation_site(before.binding.pointer);
            let element = p.element(id).ok_or(E::Binding(c.before, id))?;
            let object = self.ids.current(id)?;
            let row = rows.get_mut(&id).ok_or(E::Binding(c.before, id))?;
            if *row != (c.from, before) {
                return Err(E::Stale(c.before, id));
            }
            let mut regroup = |direction: Direction,
                               values: &mut BTreeSet<Identity>,
                               place: Place|
             -> Result<Option<usize>, E> {
                if place == Place::Independent {
                    return Ok(None);
                }
                let (law, d) = Law::propose(element, direction, b).map_err(error)?;
                let proof = law.replay(&d, b).map_err(error)?;
                charge(b, values.len())?;
                let old = values.clone();
                let (rest, whole) = match direction {
                    Direction::Take if values.remove(&object) => (&*values, &old),
                    Direction::Insert if values.insert(object) => (&old, &*values),
                    _ => return Err(E::Source(c.before, id)),
                };
                proof.compare(rest, object, whole, b).map_err(error)?;
                Ok(Some(rest.len()))
            };
            let source_rest = regroup(Direction::Take, &mut source, c.from)?;
            let target_rest = regroup(Direction::Insert, &mut target, c.to)?;
            let revision = before.revision.checked_add(1).ok_or(E::Budget)?;
            *row = (c.to, Claim { revision, ..before });
            batch.push(Transfer {
                site: c.before,
                object,
                from: c.from,
                to: c.to,
                before,
                revision,
                source_rest,
                target_rest,
            });
        }
        charge(b, rows.len())?;
        if candidate.rows().ne(rows
            .into_iter()
            .map(|(id, (place, claim))| (id, place, claim)))
        {
            return Err(E::Unsupported);
        }
        charge(b, 1)?;
        *p = candidate;
        self.witnesses.transfers.extend(batch);
        Ok(event)
    }
}

//! Expand a change of parent into the two incidence changes required by
//! the declaration. The child remains a single opaque subproduct throughout.
use super::*;
use crate::predicate_logic::delivery::{
    slots,
    word::{Cells, Side, expose},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Event {
    Read(usize, u32),
    Take(usize, u32),
    Store(usize, u32, Option<usize>),
    Put(usize, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct At {
    pub(super) block: VirBlockId,
    pub(super) index: usize,
    pub(super) event: Event,
}

// The CFG checks the complete event sequence against the implementation.
// Callers may select the checked route but may not construct a new one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Frontier {
    evidence: usize,
    pub(super) occupied: [bool; 2],
    pub(super) blocks: Vec<VirBlockId>,
    positions: [u32; 2],
    parent: u32,
    change: Option<slots::Move<usize>>,
    pub(super) events: Vec<At>,
    pub(super) destination: [Option<usize>; 2],
}

// A position and its backlink are one exposed two-component word. Neither
// the predecessor of the parent nor successors of the child are exposed.
// Project the two endpoints against the disconnected product, not against
// each other: tearing down and establishing the backlink are separate writes.
fn incidence(
    events: &mut Vec<Event>,
    proof: &GraftSummary,
    root: usize,
    child: usize,
    attach: bool,
) -> Option<()> {
    let mut coupled = Cells::new();
    let mut separate = Cells::new();
    expose(&mut coupled, &[root, child], true, true)?;
    expose(&mut separate, &[root], true, false)?;
    expose(&mut separate, &[child], false, true)?;
    let (before, after) = if attach {
        (&separate, &coupled)
    } else {
        (&coupled, &separate)
    };
    // Drop the forward incidence before unlinking its reverse. Publish
    // the forward incidence last when rebuilding the separated product.
    let mut order = [(root, Side::Next), (child, Side::Previous)];
    if attach {
        order.reverse();
    }
    for (node, side) in order {
        let address = *after.get(&(node, side))?;
        if before.get(&(node, side))? != &address {
            let field = match side {
                Side::Next => *proof.positions.get(node)?,
                Side::Previous => proof.parent,
            };
            events.push(Event::Store(node, field, address));
        }
    }
    Some(())
}

impl Frontier {
    pub(in crate::verifier) fn matches(
        &self,
        proof: &GraftSummary,
        evidence: usize,
        occupied: [bool; 2],
    ) -> bool {
        self.evidence == evidence
            && self.occupied == occupied
            && self.positions == proof.positions
            && self.parent == proof.parent
            && self.blocks.first() == Some(&proof.body.entry)
            && self.blocks.last() == proof.exits.get(evidence).map(|e| &e.1)
            && self.destinations() == Some(self.destination)
            && self.change.is_none_or(|m| {
                m.from != m.to && m.from < self.positions.len() && m.to < self.positions.len()
            })
            && self
                .events
                .iter()
                .filter_map(|at| match at.event {
                    e @ (Event::Take(..) | Event::Put(..)) => Some(e),
                    _ => None,
                })
                .eq(self.change.into_iter().flat_map(|m| {
                    [
                        Event::Take(m.from, self.positions[m.from]),
                        Event::Put(m.to, self.positions[m.to]),
                    ]
                }))
    }

    #[cfg(test)]
    pub(in crate::verifier) fn relabel_unchanged(&mut self, occupied: [bool; 2]) {
        assert!(self.change.is_none());
        self.occupied = occupied;
        self.destination = self.destinations().unwrap();
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt(&mut self, fault: usize) {
        let i = self
            .events
            .iter()
            .position(|e| matches!(e.event, Event::Store(..)))
            .unwrap();
        match fault {
            0 => self.events.swap(i + 1, i + 2),
            1 => self.events[i].index += 1,
            2 => {
                self.events.remove(i + 1);
            }
            3 => self.events[i].event = Event::Store(0, self.parent, None),
            4 => self.events[0].event = Event::Read(1, self.positions[1]),
            5 => self.change = None,
            _ => self.destination.swap(0, 1),
        }
    }

    pub(in crate::verifier) fn relocation(&self) -> Option<slots::Move<usize>> {
        self.change
    }

    fn destinations(&self) -> Option<[Option<usize>; 2]> {
        let input = self
            .occupied
            .into_iter()
            .enumerate()
            .filter_map(|(i, present)| present.then_some((i, i)))
            .collect();
        let output = slots::Move::substitute(self.change.as_slice(), input)?;
        Some([0, 1].map(|i| output.get(&i).copied()))
    }

    // Infer the change from actual transport endpoints. Both orientations
    // have the same physical obligations, including the two backlink writes.
    pub(super) fn movement(
        proof: &GraftSummary,
        events: &[At],
    ) -> Option<Option<slots::Move<usize>>> {
        let writes = events
            .iter()
            .skip_while(|at| matches!(at.event, Event::Read(..)))
            .map(|at| at.event)
            .collect::<Vec<_>>();
        let change = match writes.as_slice() {
            [] => None,
            [Event::Take(from, src), stores @ .., Event::Put(to, dst)]
                if from != to
                    && proof.positions.get(*from) == Some(src)
                    && proof.positions.get(*to) == Some(dst) =>
            {
                let mut required = vec![];
                let child = proof.positions.len();
                incidence(&mut required, proof, *from, child, false)?;
                incidence(&mut required, proof, *to, child, true)?;
                if required != stores {
                    return None;
                }
                Some(slots::Move {
                    from: *from,
                    to: *to,
                })
            }
            _ => return None,
        };
        Some(change)
    }

    pub(super) fn check(
        proof: &GraftSummary,
        occupied: [bool; 2],
        blocks: &[VirBlockId],
        events: Vec<At>,
    ) -> Option<Self> {
        let change = Self::movement(proof, &events)?;
        let mut result = Self {
            evidence: proof.exits.len(),
            occupied,
            blocks: blocks.to_vec(),
            positions: proof.positions,
            parent: proof.parent,
            change,
            events,
            destination: [None; 2],
        };
        result.destination = result.destinations()?;
        Some(result)
    }
}

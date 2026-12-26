//! Optional ordered refinement of the finite owner partition. Cuts refer to
//! original allocations, never keys or raw coordinates. The only effects of a
//! splice are its changed boundary cells and one possible membership change.
use super::*;
use crate::VirFieldId;
use Place::{Independent, Set};
use access::{Member, Mode, Request};
pub mod multi;
mod trace;
use trace::{Pair, Trace};

/// A list either groups whole cleanup duties, or uses a disjoint hook
/// while every complete owner stays in one common pool.
#[derive(Clone, Copy)]
enum Grouping {
    Whole,
    Fields(u32),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lists {
    pub chains: BTreeMap<u32, Vec<Id>>,
    /// Independent nodes with both links null, not a shared extra list.
    pub detached: BTreeSet<Id>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Forward,
    Backward,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Inclusive `[first,last]`. The insertion gap is in the remaining target
    /// (None means append). A loose source or destination is a singleton.
    Splice {
        from: Place,
        first: Id,
        last: Id,
        to: Place,
        before: Option<Id>,
    },
    /// One real link load per node, including the terminal null.
    Scan { set: u32, direction: Direction },
}
/// The initial chains and detached nodes must cover all local allocations
/// exactly once. Actions consume the complete sequence of post-construction
/// link stores and loads up to cleanup, in order. Empty sets must be named.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub prev: VirFieldId,
    pub next: VirFieldId,
    pub initial: Lists,
    pub actions: Vec<Action>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Observation {
    Spliced {
        nodes: Vec<Id>,
        writes: Vec<VirLocation>,
    },
    Scanned {
        nodes: Vec<Id>,
        loads: Vec<VirLocation>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    /// Last closed representation, immediately before dismantling all lists.
    pub final_lists: Lists,
    pub observations: Vec<Observation>,
    pub partition: Report,
    pub logic_steps: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Partition(Error),
    Unsupported,
    Schema,
    Coverage,
    Budget,
    Cut(usize),
    Gap(usize),
    Initial(Id, VirFieldId),
    Write(VirLocation),
    Read(VirLocation),
    Missing(VirLocation),
    Extra(VirLocation),
    Frame(VirLocation, Id),
}
use Failure as F;
fn spend(b: &mut LogicBudget, n: usize) -> Result<(), F> {
    b.charge(n).map_err(|_| F::Budget)
}

/// Check the complete action sequence and all original releases. The spec
/// selects obligations, not memory facts, permissions, or execution sites.
/// Restricted to one block, one nominal element type and stable owner SSA.
/// A whole-chain transfer to an empty set may be purely logical, without
/// pointer writes. No scan, write or release is inserted in the program.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    spec: &Spec,
    budget: &mut LogicBudget,
) -> Result<Checked, F> {
    let start = budget.remaining();
    spend(budget, spec.actions.len())?;
    spec.initial.charge(budget)?;
    let (mut trace, element) = Trace::prefix(preview, function, budget)?;
    let pair = trace.pair(element, spec.prev, spec.next)?;
    trace.register(pair, &spec.initial, Grouping::Whole)?;
    let mut lists = spec.initial.clone();
    let mut observations = Vec::new();
    for (index, &action) in spec.actions.iter().enumerate() {
        spend(budget, trace.size())?;
        observations.push(lists.apply(&mut trace, pair, Grouping::Whole, index, action)?);
    }
    trace.finish(&lists)?;
    // Reconstruct the real partition and verify each access, its exact token
    // and (for subsequent hops) the preceding Load. No editable report input.
    let partition = access::check(
        preview,
        function,
        plan,
        &trace.changes,
        &trace.requests,
        budget,
    )
    .map_err(F::Partition)?;
    Ok(Checked {
        final_lists: lists,
        observations,
        partition,
        logic_steps: start - budget.remaining(),
    })
}

type Gap = (Option<Id>, Option<Id>);
/// Private, one-shot context. Boundary identities are taken before removal;
/// subsequent writes to the heap cannot redefine either side of the hole.
struct Cut {
    outside: Gap,
    nodes: Vec<Id>,
}
impl Lists {
    fn charge(&self, budget: &mut LogicBudget) -> Result<(), F> {
        spend(budget, self.chains.len())?;
        spend(budget, self.detached.len())?;
        for nodes in self.chains.values() {
            spend(budget, nodes.len())?;
        }
        Ok(())
    }
    fn apply(
        &mut self,
        trace: &mut Trace<'_>,
        pair: Pair,
        grouping: Grouping,
        index: usize,
        action: Action,
    ) -> Result<Observation, F> {
        match action {
            Action::Splice {
                from,
                first,
                last,
                to,
                before,
            } => {
                let cut = self.cut(from, first, last).ok_or(F::Cut(index))?;
                let gap = self.insert(&cut, to, before).ok_or(F::Gap(index))?;
                if from == to && gap == cut.outside {
                    return Err(F::Gap(index));
                }
                let writes = trace.restore(pair, &cut, gap)?;
                if matches!(grouping, Grouping::Whole) {
                    trace.transfer(from, to, &cut.nodes)?;
                }
                Ok(Observation::Spliced {
                    nodes: cut.nodes,
                    writes,
                })
            }
            Action::Scan { set, direction } => {
                let nodes = self.chains.get(&set).ok_or(F::Cut(index))?;
                let owner_set = match grouping {
                    Grouping::Whole => set,
                    Grouping::Fields(pool) => pool,
                };
                trace.scan(pair, owner_set, nodes, direction)
            }
        }
    }
    fn cut(&mut self, from: Place, first: Id, last: Id) -> Option<Cut> {
        match from {
            Independent if first == last && self.detached.remove(&first) => Some(Cut {
                outside: (None, None),
                nodes: vec![first],
            }),
            Independent => None,
            Set(set) => {
                let chain = self.chains.get_mut(&set)?;
                let lo = chain.iter().position(|&id| id == first)?;
                let hi = chain.iter().position(|&id| id == last)?;
                if lo > hi {
                    return None;
                }
                let outside = (chain[..lo].last().copied(), chain.get(hi + 1).copied());
                Some(Cut {
                    outside,
                    nodes: chain.drain(lo..=hi).collect(),
                })
            }
        }
    }
    fn insert(&mut self, cut: &Cut, to: Place, before: Option<Id>) -> Option<Gap> {
        match to {
            Independent => {
                let [node] = cut.nodes.as_slice() else {
                    return None;
                };
                (before.is_none() && self.detached.insert(*node)).then_some((None, None))
            }
            Set(set) => {
                let chain = self.chains.get_mut(&set)?;
                let pos = match before {
                    None => chain.len(),
                    Some(at) => chain.iter().position(|&id| id == at)?,
                };
                let gap = (chain[..pos].last().copied(), before);
                chain.splice(pos..pos, cut.nodes.iter().copied());
                Some(gap)
            }
        }
    }
}

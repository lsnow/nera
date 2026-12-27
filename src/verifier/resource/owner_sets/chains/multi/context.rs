//! Simultaneous replacement in a finite family of orders. A hole names an
//! original run, not a raw address to follow after the first write.
use super::super::trace::Links;
use super::*;
#[cfg(test)]
mod tests;

/// Inclusive endpoints with their current hook, membership and revision.
/// `fill` names the first original allocation of another captured run (or
/// this run). The relation must be a permutation, not a list of moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hole {
    pub first: Stamp,
    pub last: Stamp,
    pub fill: Id,
}

// Private, non-Clone, and consumed by fill(). Every range is a slice of
// the same immutable order, not the result of the preceding cut.
struct LinearContext<'a> {
    lists: &'a Lists,
    positions: BTreeMap<Id, (u32, usize)>,
    holes: BTreeMap<(u32, usize), (usize, Id)>,
    runs: BTreeMap<Id, (u32, &'a [Id])>,
    old: Links,
    pair: Pair,
    index: usize,
}
struct Target {
    lists: Lists,
    positions: BTreeMap<Id, (u32, usize)>,
    old: Links,
    new: Links,
    moves: Vec<(Id, Place, Place)>,
}

// Adjacent holes share the same two cells. Repeating the same requirement
// is fine, overwriting an earlier requirement with a different one is not.
fn boundary(
    links: &mut Links,
    pair: Pair,
    nodes: &[Id],
    lo: usize,
    hi: usize,
    index: usize,
) -> Result<(), Failure> {
    for edge in [lo, hi] {
        let left = nodes[..edge].last().copied();
        let right = nodes.get(edge).copied();
        for (src, field, dst) in [
            (left, pair.next.field, right),
            (right, pair.prev.field, left),
        ] {
            if let Some(id) = src
                && links
                    .insert((id, field), dst)
                    .is_some_and(|prior| prior != dst)
            {
                return Err(Failure::Context(index));
            }
        }
    }
    Ok(())
}

impl<'a> LinearContext<'a> {
    fn capture(
        lists: &'a Lists,
        specs: &[Hole],
        pair: Pair,
        index: usize,
        b: &mut LogicBudget,
    ) -> Result<Self, Failure> {
        let bad = Failure::Context(index);
        spend(b, specs.len())?;
        if specs.is_empty() {
            return Err(bad);
        }
        lists.charge(b)?;
        let mut positions = BTreeMap::new();
        for (&set, chain) in &lists.chains {
            for (pos, &id) in chain.iter().enumerate() {
                if positions.insert(id, (set, pos)).is_some() {
                    return Err(bad);
                }
            }
        }
        let mut holes = BTreeMap::new();
        let mut runs = BTreeMap::new();
        let mut old = Links::new();
        for h in specs {
            let &(set, lo) = positions.get(&h.first.node).ok_or(bad)?;
            let &(end, last) = positions.get(&h.last.node).ok_or(bad)?;
            if set != end || lo > last || h.first.place != Set(set) || h.last.place != Set(set) {
                return Err(bad);
            }
            let hi = last + 1;
            if holes.insert((set, lo), (hi, h.fill)).is_some() {
                return Err(bad);
            }
            let chain = &lists.chains[&set];
            runs.insert(h.first.node, (set, &chain[lo..hi]));
            boundary(&mut old, pair, chain, lo, hi, index)?;
        }
        let mut previous = None;
        for (&(set, lo), &(hi, _)) in &holes {
            if previous.is_some_and(|(s, stop)| set == s && lo < stop) {
                return Err(bad);
            }
            previous = Some((set, hi));
        }
        spend(b, old.len())?;
        Ok(Self {
            lists,
            positions,
            holes,
            runs,
            old,
            pair,
            index,
        })
    }

    fn fill(mut self, b: &mut LogicBudget) -> Result<Target, Failure> {
        let bad = Failure::Context(self.index);
        self.lists.charge(b)?;
        let mut lists = Lists {
            detached: self.lists.detached.clone(),
            ..Default::default()
        };
        let mut moves = vec![];
        let mut new = Links::new();
        for (&set, original) in &self.lists.chains {
            let mut order = vec![];
            let mut spans = vec![];
            let mut cursor = 0;
            for (&(_, lo), &(hi, source)) in self.holes.range((set, 0)..=(set, usize::MAX)) {
                order.extend_from_slice(&original[cursor..lo]);
                let (from, run) = self.runs.remove(&source).ok_or(bad)?;
                let start = order.len();
                order.extend_from_slice(run);
                spans.push((start, order.len()));
                moves.extend(run.iter().map(|&id| (id, Set(from), Set(set))));
                cursor = hi;
            }
            order.extend_from_slice(&original[cursor..]);
            // Resolve neighbors only after all adjacent holes have been filled.
            for (lo, hi) in spans {
                boundary(&mut new, self.pair, &order, lo, hi, self.index)?;
            }
            lists.chains.insert(set, order);
        }
        if !self.runs.is_empty() || !new.keys().eq(self.old.keys()) || lists == *self.lists {
            return Err(bad);
        }
        spend(b, new.len())?;
        Ok(Target {
            lists,
            positions: self.positions,
            old: self.old,
            new,
            moves,
        })
    }
}

/// Rebind an order to the original allocation identities at a joint cut.
/// This checks only the linear substitution. Its caller must still match
/// the original stamps, the exact write footprint and the restored heap.
pub(in crate::verifier::resource::owner_sets) fn reorder(
    before: &[Id],
    fields: [super::super::super::cell::Cell; 2],
    holes: &[Hole],
    b: &mut LogicBudget,
) -> Result<Vec<Id>, Failure> {
    let [prev, next] = fields;
    let lists = Lists {
        chains: [(0, before.to_vec())].into(),
        ..Default::default()
    };
    let mut target = LinearContext::capture(&lists, holes, Pair { prev, next }, 0, b)?.fill(b)?;
    target.lists.chains.remove(&0).ok_or(Failure::Context(0))
}

pub(super) struct Edit<'a> {
    pub index: usize,
    pub hook: u32,
    pub pair: Pair,
    pub element: VirMemoryAccess,
    pub layout: &'a Layout,
    pub spec: &'a Spec,
}
impl Edit<'_> {
    pub(super) fn replace(
        &self,
        holes: &[Hole],
        lists: &mut Lists,
        trace: &mut Trace<'_>,
        book: &mut fields::Book,
        b: &mut LogicBudget,
    ) -> Result<(algebra::Step, Vec<fields::Use>), Failure> {
        let Self {
            index,
            hook,
            pair,
            element,
            layout,
            spec,
        } = *self;
        let cells = layout.cells();
        trace.check_fields(&cells, b)?;
        let input = footprint::capture(trace, element, spec, book, b)?;
        let context = LinearContext::capture(lists, holes, pair, index, b)?;
        for hole in holes {
            for stamp in [hole.first, hole.last] {
                if stamp.hook != hook {
                    return Err(Failure::Context(index));
                }
                book.require(stamp)?;
            }
        }
        let target = context.fill(b)?;
        let mut next = trace.candidate(&target.old, b)?;
        let start = next.requests.len();
        let writes = next.replay(pair, target.new)?;
        let requests = &next.requests[start..];
        if requests.len() != writes.len() {
            return Err(Failure::Context(index));
        }
        spend(b, requests.len())?;
        let mut uses = Vec::with_capacity(requests.len());
        for (r, site) in requests.iter().zip(writes) {
            if r.mode != Mode::Write || r.site != site {
                return Err(Failure::Context(index));
            }
            let id = Id::vir_allocation_site(r.member.claim.binding.pointer);
            let &(set, _) = target.positions.get(&id).ok_or(Failure::Context(index))?;
            uses.push(layout.usage(hook, [Set(set); 2], r, book)?);
        }
        next.check_fields(&cells, b)?;
        let mut updated = book.clone();
        updated.redistribute(hook, target.moves.iter().copied(), b)?;
        let output = footprint::capture(&next, element, spec, &updated, b)?;
        let proof = algebra::replacement(index, hook, input, &output, &target.moves, &uses, b)
            .map_err(|e| {
                if e == algebra::Failure::Budget {
                    Failure::Chain(super::super::Failure::Budget)
                } else {
                    Failure::Conservation(index)
                }
            })?;
        // No fallible operation between these updates. Nothing leaves walk
        // until the real CFG, permissions, accesses and releases replay too.
        *trace = next;
        *book = updated;
        *lists = target.lists;
        Ok((proof, uses))
    }
}

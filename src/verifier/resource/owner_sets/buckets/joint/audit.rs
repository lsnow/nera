//! Independent closure witness: follow the *current heap*, not the predicted
//! links. The physical domain comes from live verified bindings, never from
//! either traversal. A retirement point is before ObjectDrop erases the bytes.
use super::{Report, Spec, *};
use crate::verifier::resource::owner_sets::{Address as Addr, address};
use Place::{Independent, Set};
#[cfg(test)]
mod tests;

fn target(a: Option<Addr>) -> Result<Option<Id>> {
    match a {
        Some(Addr::Null) => Ok(None),
        Some(Addr::Location(id, 0)) => Ok(Some(id)),
        _ => Err(F::Link),
    }
}
fn field(e: fields::Failure) -> F {
    if e == fields::Failure::Budget {
        F::Budget
    } else {
        F::Membership
    }
}

struct Layout<'a> {
    memory: &'a VirMemorySchema,
    spec: &'a Spec,
    element: VirMemoryAccess,
    pair: [Link; 2],
    index: Link,
    groups: fields::Layout,
}
impl<'a> Layout<'a> {
    fn new(
        memory: &'a VirMemorySchema,
        s: &'a Spec,
        p: &Point,
        b: &mut LogicBudget,
    ) -> Result<Self> {
        let access = p.holders.get(&HEADS).ok_or(F::Schema)?.1;
        let Some(VirMemoryTypeKind::Array { element, .. }) = memory.kind(access.ty) else {
            return Err(F::Schema);
        };
        let Some(VirMemoryTypeKind::Pointer { pointee, .. }) = memory.kind(*element) else {
            return Err(F::Schema);
        };
        let element = memory.access(*pointee).ok_or(F::Schema)?;
        let groups = fields::Layout::groups(
            memory,
            element,
            [(INDEX, &[s.index.link][..]), (ORDER, &[s.prev, s.next][..])].into_iter(),
            b,
        )
        .map_err(|e| {
            if e == fields::Failure::Budget {
                F::Budget
            } else {
                F::Schema
            }
        })?;
        let link = |id| Link::resolve(memory, element, id).ok_or(F::Schema);
        Ok(Self {
            memory,
            spec: s,
            element,
            pair: [link(s.prev)?, link(s.next)?],
            index: link(s.index.link)?,
            groups,
        })
    }
    fn word(&self, state: &ResourceState, id: Id, field: VirFieldId) -> Result<u64> {
        let m = self.memory;
        let offset = m
            .layout(self.element.layout)
            .and_then(|l| l.fields.iter().find(|f| f.field == field))
            .ok_or(F::Schema)?
            .offset_bytes;
        let access = m
            .access(m.field(field).ok_or(F::Schema)?.ty)
            .ok_or(F::Schema)?;
        let bytes = ByteRange::from_start_and_length(
            offset,
            m.object_shape(access).map_err(|_| F::Schema)?.size_bytes(),
        )
        .map_err(|_| F::Schema)?;
        let Some(AbstractValue::U64(v)) = state
            .allocation(id)
            .and_then(|a| a.scalar_content(bytes, access))
        else {
            return Err(F::Map);
        };
        v.exact_value().ok_or(F::Map)
    }
    fn snapshot(&self, p: &Point, state: &ResourceState, b: &mut LogicBudget) -> Result<Delivery> {
        let s = self.spec;
        b.charge(1 + state.allocations().len() + p.holders.len() + s.buckets as usize)?;
        let mut all = BTreeSet::new();
        let mut pool = BTreeSet::new();
        for (&pos, &(id, element, binding)) in &p.holders {
            if !all.insert(id)
                || whole::check_head_owner(state, self.memory, element, binding) != Ok(id)
                || whole::check_node_initialized(state, id).is_err()
            {
                return Err(F::Authority);
            }
            if pos != HEADS && pos != ENDS {
                if element != self.element {
                    return Err(F::Schema);
                }
                if Some(pos) == p.retiring {
                    for link in [self.index, self.pair[0], self.pair[1]] {
                        if target(link.contents(state, id))?.is_some() {
                            return Err(F::Membership);
                        }
                    }
                } else {
                    pool.insert(id);
                }
            }
        }
        if state.allocations().iter().any(|(id, a)| {
            !all.contains(id)
                && (a.liveness() != LivenessState::Dead || a.ownership() != OwnershipState::Unowned)
        }) {
            return Err(F::Authority);
        }
        let slot = |pos: Pos, i: u64| {
            let &(id, array, _) = p.holders.get(&pos).ok_or(F::Authority)?;
            let Some(VirMemoryTypeKind::Array { element, length }) = self.memory.kind(array.ty)
            else {
                return Err(F::Schema);
            };
            if i >= *length {
                return Err(F::Capacity);
            }
            let access = self.memory.access(*element).ok_or(F::Schema)?;
            let size = self
                .memory
                .object_shape(access)
                .map_err(|_| F::Schema)?
                .size_bytes();
            let bytes =
                ByteRange::from_start_and_length(i.checked_mul(size).ok_or(F::Overflow)?, size)
                    .map_err(|_| F::Schema)?;
            target(
                state
                    .allocation(id)
                    .and_then(|a| a.address_content(bytes, access))
                    .and_then(address),
            )
        };
        let mut indexed = BTreeSet::new();
        let mut entries = BTreeMap::new();
        let width = Range {
            min: s.buckets,
            max: s.buckets,
        };
        for i in 0..s.buckets {
            let mut current = slot(HEADS, i)?;
            while let Some(x) = current {
                b.charge(3)?;
                if !pool.contains(&x) || !indexed.insert(x) {
                    return Err(F::Membership);
                }
                let key = self.word(state, x, s.index.key)?;
                let value = self.word(state, x, s.index.value)?;
                if width.route(key, 1)? != i || entries.insert(key, (x, value)).is_some() {
                    return Err(F::Map);
                }
                current = target(self.index.contents(state, x))?;
            }
        }
        let mut current = slot(ENDS, 0)?;
        let mut order = vec![];
        let mut listed = BTreeSet::new();
        while let Some(x) = current {
            b.charge(2)?;
            if !pool.contains(&x)
                || !listed.insert(x)
                || target(self.pair[0].contents(state, x))? != order.last().copied()
            {
                return Err(F::Order);
            }
            order.push(x);
            current = target(self.pair[1].contents(state, x))?;
        }
        if slot(ENDS, 1)? != order.last().copied() {
            return Err(F::Order);
        }
        if listed != pool
            || indexed != pool
            || order.len() != entries.len()
            || order.len() as u64 > s.limit
        {
            return Err(F::Membership);
        }
        Ok(Delivery {
            site: p.site,
            order,
            entries,
            pool,
        })
    }
}

type Books = BTreeMap<Id, fields::Book>;
fn compare_order(
    before: &[Id],
    after: &[Id],
    x: Id,
    pair: [Link; 2],
    books: &Books,
    b: &mut LogicBudget,
) -> Result<()> {
    let i = before.iter().position(|v| *v == x).ok_or(F::Order)?;
    if i == 0 {
        return Err(F::Order);
    }
    let stamp = |id| {
        books
            .get(&id)
            .ok_or(F::Membership)?
            .get(id, ORDER)
            .map_err(field)
    };
    let a = stamp(before[0])?;
    let focus = stamp(x)?;
    let holes = [
        multi::Hole {
            first: a,
            last: stamp(before[i - 1])?,
            fill: x,
        },
        multi::Hole {
            first: focus,
            last: focus,
            fill: a.node,
        },
    ];
    let filled = multi::reorder(before, pair, &holes, b).map_err(|e| match e {
        multi::Failure::Chain(chains::Failure::Budget) => F::Budget,
        _ => F::Order,
    })?;
    if after != filled {
        return Err(F::Order);
    }
    Ok(())
}

pub(super) fn compare(
    program: &replay::Program<'_>,
    s: &Spec,
    points: &[Point],
    goals: &[Goal],
    out: &mut Report,
    b: &mut LogicBudget,
) -> Result<()> {
    if points.len() != goals.len() {
        return Err(F::Boundary);
    }
    let Some(first) = points.first() else {
        return Ok(());
    };
    let layout = Layout::new(program.memory, s, first, b)?;
    out.links = layout
        .groups
        .cells()
        .into_iter()
        .map(|c| (c.field, c.range))
        .collect();
    let mut books = Books::new();
    let (insert, add) = Law::propose(s.index, Direction::Insert, b)?;
    let (take, remove) = Law::propose(s.index, Direction::Take, b)?;
    let insert = insert.replay(&add, b)?;
    let take = take.replay(&remove, b)?;
    let width = Range {
        min: s.buckets,
        max: s.buckets,
    };
    let mut order = vec![];
    for (p, g) in points.iter().zip(goals) {
        let VirLocation::Instruction { block, ordinal, .. } = p.site else {
            return Err(F::Boundary);
        };
        if p.retiring != g.retiring {
            return Err(F::Release);
        }
        let block = program.cfg.block(block).ok_or(F::Boundary)?;
        let cursor = ordinal as usize + usize::from(p.retiring.is_none());
        let cases = if cursor == 0 {
            block.entry_conditional_state()
        } else {
            &block.instruction_conditional_states()[cursor - 1]
        };
        let mut actual = None;
        for state in cases.cases() {
            let view = layout.snapshot(p, state, b)?;
            if actual.as_ref().is_some_and(|prev| *prev != view) {
                return Err(F::Boundary);
            }
            actual = Some(view);
        }
        let view = actual.ok_or(F::Boundary)?;
        let id = |pos: Pos| p.holders.get(&pos).map(|v| v.0).ok_or(F::Authority);
        // Apply a linear split/join to the actual original identities. Neither
        // the predicted order nor the count of holders proves conservation.
        b.charge(1 + books.len() + view.pool.len())?;
        let prior: BTreeSet<_> = books.keys().copied().collect();
        if let Some(pos) = p.retiring {
            let node = id(pos)?;
            take.compare(&view.pool, node, &prior, b)?;
            let mut book = books.remove(&node).ok_or(F::Membership)?;
            // Only after exclusion from both traversals and a null detached
            // representation have been proved may each role be surrendered.
            for hook in [INDEX, ORDER] {
                let source = book.get(node, hook).map_err(field)?.place;
                if !matches!(source, Set(_)) {
                    return Err(F::Membership);
                }
                book.change(hook, source, Independent, &[node], b)
                    .map_err(field)?;
            }
            let hooks = book.reclaim(p.site, node, b).map_err(field)?;
            out.reclaimed.push(multi::Reclaimed {
                site: p.site,
                node,
                hooks,
            });
        } else if let Some(&node) = view.pool.difference(&prior).next() {
            insert.compare(&prior, node, &view.pool, b)?;
        } else if prior != view.pool {
            return Err(F::Membership);
        }
        for (&key, &(pos, value)) in &g.entries {
            let x = id(pos)?;
            if view.entries.get(&key) != Some(&(x, value)) {
                return Err(F::Map);
            }
            let bucket = width.route(key, 1)? as u32;
            if let std::collections::btree_map::Entry::Vacant(v) = books.entry(x) {
                let mut book = layout.groups.book(&[x], b).map_err(field)?;
                book.change(INDEX, Independent, Set(bucket), &[x], b)
                    .map_err(field)?;
                book.change(ORDER, Independent, Set(0), &[x], b)
                    .map_err(field)?;
                v.insert(book);
            }
            if books[&x].get(x, INDEX).map_err(field)?.place != Set(bucket)
                || books[&x].get(x, ORDER).map_err(field)?.place != Set(0)
            {
                return Err(F::Membership);
            }
        }
        if view.entries.len() != g.entries.len() || !books.keys().eq(view.pool.iter()) {
            return Err(F::Membership);
        }
        if view.order
            != g.order
                .iter()
                .copied()
                .map(id)
                .collect::<Result<Vec<_>>>()?
        {
            return Err(F::Order);
        }
        if let Some(pos) = g.promoted {
            compare_order(&order, &view.order, id(pos)?, layout.pair, &books, b)?;
            out.promotions += 1;
        }
        order.clone_from(&view.order);
        if p.retiring.is_none() {
            out.closed.push(view);
        }
    }
    if !books.is_empty() {
        return Err(F::Release);
    }
    Ok(())
}

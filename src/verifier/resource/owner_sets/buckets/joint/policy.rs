//! Derive a specification from operations, not from the implementation's
//! victims. Deletion on a full put is part of that operation; it does not
//! expose a closed intermediate cache to a caller.
use super::{Spec, *};

struct Policy<'a> {
    spec: &'a Spec,
    input: Input,
    index: Index,
    order: Vec<Pos>,
    next: Pos,
    tape: Tape,
    goals: Vec<Goal>,
}
impl Policy<'_> {
    fn cut(
        &mut self,
        retiring: Option<Pos>,
        promoted: Option<Pos>,
        b: &mut LogicBudget,
    ) -> Result<()> {
        self.index.check(self.input.capacity, b)?;
        b.charge(1 + self.order.len() + self.index.entries.len())?;
        let ids: BTreeSet<_> = self.index.entries.values().map(|v| v.0).collect();
        if ids.len() != self.index.entries.len()
            || ids.len() != self.order.len()
            || ids != self.order.iter().copied().collect()
            || ids.len() as u64 > self.spec.limit
        {
            return Err(F::Membership);
        }
        self.tape.push_back(retiring.map_or(Seal(ENDS), Free));
        self.goals.push(Goal {
            entries: self.index.entries.clone(),
            order: self.order.clone(),
            retiring,
            promoted,
        });
        Ok(())
    }
    // Only the changed endpoints and node cells. A freshly allocated node
    // needs both initializations even if their values happen to be null.
    fn patch(&mut self, prior: &[Pos], b: &mut LogicBudget) -> Result<()> {
        b.charge(2 + prior.len() + self.order.len())?;
        let mut cells = vec![];
        let mut add = |c, old, new| {
            if old != Some(new) {
                cells.push((c, Raw(new)))
            }
        };
        for (i, a, z) in [
            (0, prior.first(), self.order.first()),
            (1, prior.last(), self.order.last()),
        ] {
            add(Head(ENDS, Lit(i)), Some(a.copied()), z.copied());
        }
        let links = |xs: &[Pos]| {
            xs.iter()
                .enumerate()
                .map(|(i, &p)| (p, (xs[..i].last().copied(), xs.get(i + 1).copied())))
                .collect::<BTreeMap<_, _>>()
        };
        let mut old = links(prior);
        for (p, (left, right)) in links(&self.order) {
            let was = old.remove(&p);
            add(Field(p, self.spec.prev), was.map(|x| x.0), left);
            add(Field(p, self.spec.next), was.map(|x| x.1), right);
        }
        for (p, (left, right)) in old {
            add(Field(p, self.spec.prev), Some(left), None);
            add(Field(p, self.spec.next), Some(right), None);
        }
        if !cells.is_empty() {
            self.tape.push_back(Patch(cells));
        }
        Ok(())
    }
    fn promote(&mut self, p: Pos, b: &mut LogicBudget) -> Result<Option<Pos>> {
        let i = self.order.iter().position(|x| *x == p).ok_or(F::Missing)?;
        if i == 0 {
            return Ok(None);
        }
        let old = self.order.clone();
        self.order[..=i].rotate_right(1);
        self.patch(&old, b)?;
        Ok(Some(p))
    }
    fn remove(&mut self, key: u64, b: &mut LogicBudget) -> Result<()> {
        let (p, clear) = self.index.unlink(&self.input, key, &mut self.tape, b)?;
        if clear {
            self.tape
                .push_back(Write(Field(p, self.spec.index.link), Raw(None)));
        }
        let old = self.order.clone();
        self.order.retain(|x| *x != p);
        self.patch(&old, b)?;
        self.cut(Some(p), None, b)
    }
    fn evict(&mut self, b: &mut LogicBudget) -> Result<()> {
        let victim = self.order.last().copied();
        self.tape.push_back(Read(Head(ENDS, Lit(1)), Raw(victim)));
        if let Some(p) = victim {
            let k = self
                .index
                .entries
                .iter()
                .find_map(|(&k, &(id, _))| (p == id).then_some(k))
                .ok_or(F::Membership)?;
            self.remove(k, b)?;
        }
        Ok(())
    }
    fn put(&mut self, k: u64, v: u64, b: &mut LogicBudget) -> Result<Option<Pos>> {
        if let Some((p, _)) = self.index.search(&self.input, Lit(k), &mut self.tape, b)? {
            self.tape
                .push_back(Write(Field(p, self.spec.index.value), Word(Lit(v))));
            self.index.edit(k, Some((p, v)), b)?;
            return self.promote(p, b);
        }
        if self.order.len() as u64 == self.spec.limit {
            self.evict(b)?;
        }
        let p = self.next;
        self.next += 1;
        self.index
            .insert(&self.input, p, (k, v), &mut self.tape, b)?;
        let old = self.order.clone();
        self.order.insert(0, p);
        self.patch(&old, b)?;
        Ok(None)
    }
}

pub(super) fn derive(s: &Spec, b: &mut LogicBudget) -> Result<(Tape, Value, Vec<Goal>)> {
    use Operation::*;
    let mut tape = Tape::new();
    b.charge(1 + s.operations.len())?;
    if s.limit == 0 && s.operations.is_empty() {
        return Ok((tape, Word(Lit(0)), vec![]));
    }
    let [steps @ .., Destroy] = s.operations.as_slice() else {
        return Err(F::Boundary);
    };
    if s.limit == 0 {
        return Err(F::Capacity);
    }
    model::slab(HEADS, s.buckets, &mut tape, b)?;
    model::slab(ENDS, 2, &mut tape, b)?;
    let input = Input {
        columns: s.index,
        capacity: Range {
            min: s.buckets,
            max: s.buckets,
        },
        query: s.query,
        actions: vec![],
    };
    let mut p = Policy {
        spec: s,
        input,
        index: Index::empty(),
        order: vec![],
        next: 2,
        tape,
        goals: vec![],
    };
    p.cut(None, None, b)?;
    let mut answer = None;
    for &op in steps {
        let mut promoted = None;
        match op {
            Put(k, v) => promoted = p.put(k, v, b)?,
            Get(_) | Query | Touch(_) => {
                let key = if let Get(k) | Touch(k) = op {
                    Lit(k)
                } else {
                    s.query.lookup()
                };
                let mut found = Word(Lit(0));
                if let Some((id, v)) = p.index.search(&p.input, key, &mut p.tape, b)? {
                    if !matches!(op, Touch(_)) {
                        found = Payload(id, v);
                        p.tape.push_back(Read(Field(id, s.index.value), found));
                    }
                    promoted = p.promote(id, b)?;
                }
                if op == Query && answer.replace(found).is_some() {
                    return Err(F::Duplicate);
                }
            }
            Evict => p.evict(b)?,
            Remove(k) => p.remove(k, b)?,
            Clear => {
                while !p.order.is_empty() {
                    p.evict(b)?
                }
            }
            Destroy => return Err(F::Boundary),
        }
        p.cut(None, promoted, b)?;
    }
    if !p.order.is_empty() {
        return Err(F::Release);
    }
    p.tape.extend([Free(ENDS), Free(HEADS)]);
    Ok((p.tape, answer.unwrap_or(Word(Lit(0))), p.goals))
}

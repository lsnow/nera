//! Build access obligations from an initially empty map, independently of
//! the code under test. The lookup walks links; it cannot consult the map
//! instead. Chains are indexed by original allocation, never by payload.
use super::*;

type Entries = BTreeMap<u64, (Pos, u64)>;
#[derive(Default)]
pub(super) struct Index {
    table: Pos,
    width: u64,
    pub(super) entries: Entries,
    chains: BTreeMap<u64, Vec<Pos>>,
    keys: BTreeMap<Pos, u64>,
}
impl Index {
    pub(super) fn empty() -> Self {
        Self {
            width: 1,
            ..Self::default()
        }
    }
    pub(super) fn check(&self, n: Range, b: &mut LogicBudget) -> Result<()> {
        b.charge(1 + self.keys.len() + self.chains.len())?;
        let mut seen = BTreeSet::new();
        for (&j, chain) in &self.chains {
            for &p in chain {
                b.charge(1)?;
                let k = *self.keys.get(&p).ok_or(F::Link)?;
                if !seen.insert(p)
                    || n.route(k, self.width)? != j
                    || self.entries.get(&k).map(|e| e.0) != Some(p)
                {
                    return Err(F::Link);
                }
            }
        }
        if seen.len() != self.entries.len() || seen.len() != self.keys.len() {
            return Err(F::Map);
        }
        Ok(())
    }
    pub(super) fn edit(
        &mut self,
        key: u64,
        value: Option<(Pos, u64)>,
        b: &mut LogicBudget,
    ) -> Result<()> {
        let mut keys = Arena::new(())?;
        let mut values = Arena::new(())?;
        let k = keys.input(0, b)?;
        let v = values.input(0, b)?;
        let (edit, answer) = if value.is_some() {
            (maps::Edit::Put(k, v), maps::Answer::Value(v))
        } else {
            (maps::Edit::Delete(k), maps::Answer::Missing)
        };
        let query = maps::Query {
            key: k,
            edits: vec![edit],
            distinct: vec![],
        };
        let proof = maps::Proof {
            rules: vec![maps::Rule::Same],
            answer,
        };
        let checked = query.replay(&keys, &values, &proof, b)?;
        let out = checked.instantiate(
            &self.entries,
            &[(k, key)].into(),
            &value.map(|x| (v, x)).into_iter().collect(),
            b,
        )?;
        if let Some(x) = value {
            self.entries.insert(key, x);
        } else {
            self.entries.remove(&key);
        }
        if out.domain(b)?.len() != self.entries.len()
            || self.entries.iter().any(|(&k, &x)| out.get(k) != Some(x))
        {
            return Err(F::Map);
        }
        Ok(())
    }
    pub(super) fn search(
        &self,
        s: &Spec,
        key: Term,
        t: &mut Tape,
        b: &mut LogicBudget,
    ) -> Result<Option<(Pos, u64)>> {
        let range = s.capacity.bounds(key)?;
        if range.min != range.max && self.entries.range(range.min..=range.max).next().is_some() {
            return Err(F::Split);
        }
        let j = if s.capacity.compare(key, Width(self.width), Cmp::LessThan)? {
            key
        } else {
            Lit(0)
        };
        let chain = match j {
            Lit(i) => self.chains.get(&i).map_or(&[][..], Vec::as_slice),
            Lookup(r) => {
                // An interval of different indices has one observation only
                // if every possible bucket is empty (not just the bounds).
                if self
                    .chains
                    .range(r.min..=r.max)
                    .any(|(_, xs)| !xs.is_empty())
                {
                    return Err(F::Split);
                }
                &[]
            }
            _ => return Err(F::Guard),
        };
        t.push_back(Read(Head(self.table, j), Raw(chain.first().copied())));
        let mut found = None;
        for (i, &p) in chain.iter().enumerate() {
            b.charge(1)?;
            let k = self.keys[&p];
            t.push_back(Read(Field(p, s.columns.key), Word(Lit(k))));
            if s.capacity.compare(Lit(k), key, Cmp::Equal)? {
                found = Some((p, self.entries[&k].1));
                break;
            }
            t.push_back(Read(
                Field(p, s.columns.link),
                Raw(chain.get(i + 1).copied()),
            ));
        }
        if found != self.entries.get(&range.min).copied() {
            return Err(F::Map);
        }
        Ok(found)
    }
    pub(super) fn insert(
        &mut self,
        s: &Spec,
        p: Pos,
        (k, v): (u64, u64),
        t: &mut Tape,
        b: &mut LogicBudget,
    ) -> Result<()> {
        if self.entries.contains_key(&k) || self.keys.contains_key(&p) {
            return Err(F::Duplicate);
        }
        let j = s.capacity.route(k, self.width)?;
        let head = Head(self.table, Lit(j));
        let chain = self.chains.entry(j).or_default();
        let tail = Raw(chain.first().copied());
        let c = s.columns;
        t.extend([
            Allocate(p, None),
            Write(Field(p, c.key), Word(Lit(k))),
            Write(Field(p, c.value), Word(Lit(v))),
            Read(head, tail),
            Write(Field(p, c.link), tail),
            Write(head, Raw(Some(p))),
        ]);
        chain.insert(0, p);
        self.keys.insert(p, k);
        self.edit(k, Some((p, v)), b)
    }
    /// Unlink the original member. The caller decides when all its other
    /// roles have been surrendered; unlinking never supplies a release.
    pub(super) fn unlink(
        &mut self,
        s: &Spec,
        k: u64,
        t: &mut Tape,
        b: &mut LogicBudget,
    ) -> Result<(Pos, bool)> {
        let (p, _) = self.search(s, Lit(k), t, b)?.ok_or(F::Missing)?;
        let j = s.capacity.route(k, self.width)?;
        let chain = self.chains.get_mut(&j).ok_or(F::Missing)?;
        let i = chain.iter().position(|&item| item == p).ok_or(F::Link)?;
        let incoming = match i.checked_sub(1) {
            None => Head(self.table, Lit(j)),
            Some(prev) => Field(chain[prev], s.columns.link),
        };
        chain.remove(i);
        let tail = Raw(chain.get(i).copied());
        t.extend([Read(Field(p, s.columns.link), tail), Write(incoming, tail)]);
        self.keys.remove(&p);
        self.edit(k, None, b)?;
        Ok((p, tail != Raw(None)))
    }
    fn migrate(
        &mut self,
        s: &Spec,
        new: Pos,
        physical: u64,
        t: &mut Tape,
        b: &mut LogicBudget,
    ) -> Result<()> {
        let before = self.width;
        let active = s.capacity.times(before)?;
        let bound = Nat(active.max.into());
        let end = bound.apply(Operation::Add, bound, b)?.word()?;
        let width = before.checked_mul(2).ok_or(F::Overflow)?;
        if end > physical {
            return Err(F::Capacity);
        }
        slab(new, physical, t, b)?;
        let (remove, r) = Law::propose(s.columns, Direction::Take, b)?;
        let (add, a) = Law::propose(s.columns, Direction::Insert, b)?;
        let take = remove.replay(&r, b)?;
        let insert = add.replay(&a, b)?;
        let mut old: BTreeSet<_> = self.keys.keys().copied().collect();
        let mut placed = BTreeSet::new();
        let mut moved = vec![];
        // A skipped empty prefix contributes nothing. Ascending bucket, then
        // head first; each destination is prepended, not appended.
        for p in std::mem::take(&mut self.chains).into_values().flatten() {
            b.charge(1 + old.len() + placed.len())?;
            let remaining = old.clone();
            if !old.remove(&p) {
                return Err(F::Duplicate);
            }
            take.compare(&old, p, &remaining, b)?;
            let pending = placed.clone();
            let j = s.capacity.route(self.keys[&p], width)?;
            if !placed.insert(p) {
                return Err(F::Duplicate);
            }
            insert.compare(&pending, p, &placed, b)?;
            self.chains.entry(j).or_default().insert(0, p);
            moved.push(p);
        }
        if !old.is_empty() || placed.len() != self.entries.len() {
            return Err(F::Missing);
        }
        t.push_back(Cycle(Cut {
            old: self.table,
            new,
            width: before,
            physical,
            entries: self.entries.clone(),
            chains: self.chains.clone(),
            moved,
        }));
        t.push_back(Free(self.table));
        self.width = width;
        self.table = new;
        Ok(())
    }
}

pub(super) fn slab(p: Pos, size: u64, t: &mut Tape, b: &mut LogicBudget) -> Result<()> {
    if !(1..=512).contains(&size) {
        return Err(F::Capacity);
    }
    b.charge(size as usize)?;
    t.push_back(Allocate(p, Some(size)));
    t.extend((0..size).map(|i| Init(p, i)));
    Ok(())
}

pub(super) fn derive(s: &Spec, b: &mut LogicBudget) -> Result<(Tape, Value)> {
    use Action::*;
    let n = s.capacity;
    b.charge(s.actions.len())?;
    if n.min > n.max || s.query.min > s.query.max {
        return Err(F::Capacity);
    }
    let mut t = Tape::new();
    if s.actions.is_empty() {
        return Ok((t, Word(Lit(0))));
    }
    let [Create(size), actions @ .., Destroy] = s.actions.as_slice() else {
        return Err(F::Unsupported);
    };
    if n.min == 0 || n.max > *size {
        return Err(F::Capacity);
    }
    slab(0, *size, &mut t, b)?;
    let mut index = Index::empty();
    let mut next = 1;
    let mut answer = None;
    let c = s.columns;
    for action in actions {
        match *action {
            Create(_) | Destroy => return Err(F::Unsupported),
            Insert(k, v) => {
                index.insert(s, next, (k, v), &mut t, b)?;
                next += 1;
            }
            Query => {
                if answer.is_some() {
                    return Err(F::Duplicate);
                }
                answer = Some(
                    if let Some((p, v)) = index.search(s, s.query.lookup(), &mut t, b)? {
                        t.push_back(Read(Field(p, c.value), Payload(p, v)));
                        Payload(p, v)
                    } else {
                        Word(Lit(0))
                    },
                );
            }
            Update(k, v) => {
                let (p, _) = index.search(s, Lit(k), &mut t, b)?.ok_or(F::Missing)?;
                t.push_back(Write(Field(p, c.value), Word(Lit(v))));
                index.edit(k, Some((p, v)), b)?;
            }
            Miss(k) => {
                if index.search(s, Lit(k), &mut t, b)?.is_some() {
                    return Err(F::Map);
                }
            }
            Remove(k) => {
                let (p, _) = index.unlink(s, k, &mut t, b)?;
                t.push_back(Free(p));
            }
            Grow(size) => {
                index.migrate(s, next, size, &mut t, b)?;
                next += 1;
            }
        }
        index.check(n, b)?;
    }
    if !index.entries.is_empty() {
        return Err(F::Release);
    }
    t.push_back(Free(index.table));
    Ok((t, answer.unwrap_or(Word(Lit(0)))))
}

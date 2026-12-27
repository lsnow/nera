//! Induction on (remaining buckets, remaining old members), lexicographic.
//! At cursor i, earlier buckets are empty. The untouched remainder and
//! destination chains are arbitrary: no reads outside the opened cells.
use super::{replay::Machine, *};

impl Machine<'_> {
    fn holders(&self, header: VirBlockId, b: &mut LogicBudget) -> Result<()> {
        let cases = self
            .program
            .cfg
            .block(header)
            .ok_or(F::Authority)?
            .entry_conditional_state()
            .cases();
        if cases.is_empty() {
            return Err(F::Authority);
        }
        for (p, obj) in self.objects.iter().enumerate().filter(|(_, o)| o.live) {
            let find = |want| {
                self.env
                    .iter()
                    .find_map(|(&id, &v)| (v == want).then_some(id))
                    .ok_or(F::Authority)
            };
            let binding = PredicateBinding {
                pointer: find(Root(p))?,
                permission: find(Token(p))?,
            };
            for state in cases {
                b.charge(1)?;
                if whole::check_head_owner(state, self.program.memory, obj.access, binding)
                    != Ok(obj.id)
                {
                    return Err(F::Authority);
                }
            }
        }
        Ok(())
    }
    pub fn induct(
        &mut self,
        l: &VirLoopBoundary,
        cut: &Cut,
        b: &mut LogicBudget,
    ) -> Result<Migration> {
        let head = self.program.block(l.header)?;
        let [test] = head.instructions.as_slice() else {
            return Err(F::Guard);
        };
        let I::Compare {
            result,
            left,
            right,
            predicate: Cmp::LessThan,
        } = test.instruction
        else {
            return Err(F::Guard);
        };
        let VirTerminator::Branch {
            condition,
            ref then_target,
            ref else_target,
        } = head.terminator.terminator
        else {
            return Err(F::Guard);
        };
        if condition != result.id
            || self.read(left)? != Word(Lit(0))
            || self.read(right)? != Word(Width(cut.width))
            || !l.blocks.contains(&then_target.block)
            || !matches!(l.exits.as_slice(),[exit] if exit.source==else_target.block || exit.source==l.header && exit.arm==1)
        {
            return Err(F::Guard);
        }
        // Even when the old table is empty and no key comparison is needed,
        // the new active extent must have been computed on this incoming path.
        if !self.doubled.remove(&cut.width) {
            return Err(F::Capacity);
        }
        self.holders(l.header, b)?;
        let active = self
            .program
            .spec
            .capacity
            .times(cut.width.checked_mul(2).ok_or(F::Overflow)?)?;
        let c = self.program.spec.columns;
        let mut cases = 0;
        let mut step = |p: Option<Pos>, inside: bool| -> Result<()> {
            b.charge(1 + self.objects.len())?;
            // Read x from the current chain. The old head and destination
            // have disjoint tails by the cut invariant. Neither is assumed
            // empty, even for a one-element test input.
            let src = Head(cut.old, Cursor);
            let mut tape = Tape::from([Read(src, Raw(p))]);
            let next = if let Some(x) = p {
                let link = Field(x, c.link);
                let dest = Head(cut.new, if inside { Key } else { Lit(0) });
                tape.extend([
                    Read(link, Tail),
                    Write(src, Tail),
                    Read(Field(x, c.key), Word(Key)),
                    Read(dest, Rest),
                    Write(link, Rest),
                    Write(dest, Raw(Some(x))),
                ]);
                Cursor
            } else {
                Successor
            };
            let mut branch = self.fork(tape, (cut.width, inside));
            branch.env.insert(left, Word(Cursor));
            let mut block = head;
            let mut seen = BTreeSet::new();
            loop {
                if !seen.insert(block.id) {
                    return Err(F::Backedge);
                }
                let id = branch.block(block, b)?.ok_or(F::Backedge)?;
                if id == head.id {
                    break;
                }
                if !l.blocks.contains(&id) {
                    return Err(F::Backedge);
                }
                block = self.program.block(id)?;
            }
            // All other arguments (including every permission) are a frame.
            if !branch.tape.is_empty()
                || branch.env.remove(&left) != Some(Word(next))
                || branch.env.len() + 1 != self.env.len()
                || branch.env.iter().any(|(k, v)| self.env.get(k) != Some(v))
            {
                return Err(F::Backedge);
            }
            cases += 1;
            Ok(())
        };
        step(None, false)?;
        for &p in &cut.moved {
            step(Some(p), true)?;
            step(Some(p), false)?;
        }
        // i <= width and !(i < width) force equality. Index/next updates
        // were checked above for both sides of the key test, independent
        // of which side any current key happens to take.
        self.env.insert(left, Word(Width(cut.width)));
        let id = |p: Pos| self.objects[p].id;
        Ok(Migration {
            header: l.header,
            old: id(cut.old),
            new: id(cut.new),
            active,
            physical: cut.physical,
            entries: cut
                .entries
                .iter()
                .map(|(&k, &(p, v))| (k, (id(p), v)))
                .collect(),
            chains: cut
                .chains
                .iter()
                .map(|(&j, ps)| (j, ps.iter().copied().map(id).collect()))
                .collect(),
            moved: cut.moved.iter().copied().map(id).collect(),
            backedge_cases: cases,
        })
    }
}

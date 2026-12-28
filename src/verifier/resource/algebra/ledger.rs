//! One conservation rule for packaging and field edits. The adapter supplies
//! an independently observed endpoint and evidence of actual retirements.
use super::*;

impl ResourceFootprint {
    pub(in crate::verifier::resource) fn loans_from(
        &mut self,
        state: &ResourceState,
        b: &mut LogicBudget,
    ) -> Check<()> {
        if !state.loan_precision_losses.is_empty() {
            return Err(E::Unsupported);
        }
        charge(b, state.loans().len())?;
        for (&key, loan) in state.loans() {
            if loan.activity() == LoanActivity::Ended && loan.authorities().is_empty() {
                continue;
            }
            let (AbstractProvenance::Known(id), AbstractByteRange::Exact(range)) =
                (loan.provenance(), loan.actual_range())
            else {
                return Err(E::Unsupported);
            };
            if loan.activity() != LoanActivity::Active
                || loan.authorities().is_empty()
                || range.is_empty()
                || !self
                    .owners
                    .get(&id)
                    .is_some_and(|o| o.bytes.contains(range))
            {
                return Err(E::Borrowed(id));
            }
            charge(b, loan.authorities().len())?;
            for authority in loan.authorities() {
                let AbstractLoanAuthority::Value(ssa) = authority else {
                    return Err(E::Unsupported);
                };
                let Some(AbstractValue::Permission(p)) = state.value(*ssa) else {
                    return Err(E::Borrowed(id));
                };
                let strength = match loan.kind() {
                    VirLoanKind::Mutable => AccessPermission::Write,
                    VirLoanKind::Shared => AccessPermission::Read,
                };
                if p.access() != strength
                    || p.authority() != PermissionAuthority::Loan(key)
                    || p.provenance() != loan.provenance()
                    || p.availability() != PermissionAvailability::Available
                    || p.range() != loan.actual_range()
                    || p.free_capability() != FreeCapability::No
                {
                    return Err(E::Borrowed(id));
                }
            }
            if self
                .loans
                .insert(
                    key,
                    Borrow {
                        allocation: id,
                        range,
                        kind: loan.kind(),
                    },
                )
                .is_some()
            {
                return Err(E::Duplicate(id));
            }
        }
        Ok(())
    }

    pub(super) fn separated(&self, b: &mut LogicBudget) -> Check<()> {
        charge(b, self.owners.len() + self.buffers.len())?;
        let mut tokens = BTreeSet::new();
        let mut slots = BTreeSet::new();
        let mut children = BTreeSet::new();
        let mut generations = BTreeSet::new();
        for (&id, &ssa) in &self.buffers {
            if self.owners.contains_key(&id) || !tokens.insert(ssa) {
                return Err(E::Storage);
            }
        }
        for (&id, owner) in &self.owners {
            let unique = match owner.carrier {
                Carrier::Direct(binding) => tokens.insert(binding.permission),
                Carrier::Stored(storage, key) => slots.insert((storage, key.offset_bytes())),
                Carrier::Attached {
                    parent,
                    generation,
                    field,
                } => {
                    let Seal::Recursive {
                        generation: child, ..
                    } = owner.seal
                    else {
                        return Err(E::Generation);
                    };
                    let Some(Seal::Recursive {
                        generation: actual, ..
                    }) = self.owners.get(&parent).map(|p| p.seal)
                    else {
                        return Err(E::Generation);
                    };
                    if actual != generation || child >= actual {
                        return Err(E::Generation);
                    }
                    children.insert((parent, field))
                }
            };
            if !unique {
                return Err(E::Duplicate(id));
            }
            if let Seal::Recursive { generation, .. } = owner.seal
                && !generations.insert(generation)
            {
                return Err(E::Generation);
            }
            let mut cells = BTreeSet::new();
            let mut names = BTreeSet::new();
            charge(b, owner.groups.len())?;
            for (&hook, group) in &owner.groups {
                if group.stamp.node != id || group.stamp.hook != hook {
                    return Err(E::Source(id));
                }
                charge(b, group.cells.len())?;
                if group.cells.is_empty() {
                    return Err(E::Range(id));
                }
                for &(field, range) in &group.cells {
                    if range.is_empty()
                        || !owner.bytes.contains(range)
                        || !names.insert(field)
                        || !cells.insert(range)
                    {
                        return Err(E::Range(id));
                    }
                }
            }
            if cells
                .iter()
                .zip(cells.iter().skip(1))
                .any(|(a, c)| a.overlaps(*c))
            {
                return Err(E::Range(id));
            }
        }
        for (i, loan) in self.loans.values().enumerate() {
            charge(b, i + 1)?;
            if !self
                .owners
                .get(&loan.allocation)
                .is_some_and(|o| o.bytes.contains(loan.range))
                || self.loans.values().take(i).any(|other| {
                    other.allocation == loan.allocation
                        && other.range.overlaps(loan.range)
                        && (loan.kind == VirLoanKind::Mutable || other.kind == VirLoanKind::Mutable)
                })
            {
                return Err(E::Borrowed(loan.allocation));
            }
        }
        Ok(())
    }

    pub(super) fn access(&self, a: &Access) -> Check<()> {
        let id = a.allocation;
        let Some(owner) = self.owners.get(&id) else {
            return if a.field.is_none() && self.buffers.contains_key(&id) {
                Ok(())
            } else {
                Err(E::Source(id))
            };
        };
        if (a.field.is_none() && !owner.groups.is_empty())
            || a.range.is_empty()
            || !owner.bytes.contains(a.range)
        {
            return Err(E::Range(id));
        }
        if let Some((stamp, field, _)) = a.field {
            let group = owner.groups.get(&stamp.hook).ok_or(E::Source(id))?;
            if group.stamp != stamp {
                return Err(E::Generation);
            }
            if !group.cells.contains(&(field, a.range)) {
                return Err(E::Range(id));
            }
        }
        if self.loans.values().any(|l| {
            l.allocation == id
                && l.range.overlaps(a.range)
                && (a.mode == Mode::Write || l.kind == VirLoanKind::Mutable)
        }) {
            return Err(E::Borrowed(id));
        }
        Ok(())
    }

    fn facts_after(
        &self,
        delta: &ResourceDelta,
        next: &mut Self,
        expected: &Self,
        b: &mut LogicBudget,
    ) -> Check<()> {
        charge(b, self.facts.len() + expected.facts.len())?;
        let mut invalidated = BTreeSet::new();
        for (&key @ (id, field), fact) in &self.facts {
            charge(b, delta.accesses.len())?;
            let overwritten = delta.accesses.iter().any(|a| {
                a.allocation == id && a.mode == Mode::Write && a.range.overlaps(fact.range)
            });
            let current = next
                .owners
                .get(&id)
                .and_then(|o| o.groups.get(&fact.stamp.hook));
            if overwritten
                || !current.is_some_and(|g| {
                    g.stamp == fact.stamp && g.cells.contains(&(field, fact.range))
                })
            {
                invalidated.insert(key);
            }
            // A revision alone invalidates the old evidence but cannot
            // explain a content change without a real overlapping write.
            if !overwritten
                && current.is_some()
                && expected.facts.get(&key).map(|f| f.value) != Some(fact.value)
            {
                return Err(E::Frame(id));
            }
        }
        if invalidated != delta.invalidated {
            return Err(E::Effect);
        }
        for (&key @ (id, field), &fact) in &expected.facts {
            if !next
                .owners
                .get(&id)
                .and_then(|o| o.groups.get(&fact.stamp.hook))
                .is_some_and(|g| g.stamp == fact.stamp && g.cells.contains(&(field, fact.range)))
            {
                return Err(E::Frame(id));
            }
            next.facts.insert(key, fact);
        }
        Ok(())
    }

    pub(super) fn commit(
        &mut self,
        delta: &ResourceDelta,
        expected: &Self,
        released: &BTreeSet<Id>,
        b: &mut LogicBudget,
    ) -> Check<()> {
        self.commit_checked(delta, expected, released, b, |_, _| Ok(()))
    }

    /// Run any additional binding checks on the private successor. Neither
    /// they nor the last charge can fail after the only publication point.
    pub(super) fn commit_checked(
        &mut self,
        delta: &ResourceDelta,
        expected: &Self,
        released: &BTreeSet<Id>,
        b: &mut LogicBudget,
        check: impl FnOnce(&Self, &mut LogicBudget) -> Check<()>,
    ) -> Check<()> {
        transition::publish(self, |old| {
            old.separated(b)?;
            charge(
                b,
                delta.accesses.len() + delta.flows.len() + delta.frame.len(),
            )?;
            for a in &delta.accesses {
                if delta.frame.contains(&a.allocation) {
                    return Err(E::Frame(a.allocation));
                }
                charge(b, old.loans.len())?;
                old.access(a)?;
            }
            let mut next = Self {
                buffers: delta.returned_buffers.clone(),
                loans: old.loans.clone(),
                ..Default::default()
            };
            if !next.buffers.keys().eq(old.buffers.keys()) || next.buffers != expected.buffers {
                return Err(E::Storage);
            }
            let mut remaining = old.owners.clone();
            for &id in &delta.frame {
                let row = remaining.remove(&id).ok_or(E::Frame(id))?;
                if expected.owners.get(&id) != Some(&row) {
                    return Err(E::Frame(id));
                }
                next.insert(id, row)?;
            }
            let mut freed = BTreeSet::new();
            for flow in &delta.flows {
                let id = flow.source;
                let Some(row) = remaining.remove(&id) else {
                    return Err(if old.owners.contains_key(&id) {
                        E::Duplicate(id)
                    } else {
                        E::Source(id)
                    });
                };
                charge(b, old.loans.len())?;
                if flow.destination.as_ref() != Some(&row)
                    && old.loans.values().any(|l| l.allocation == id)
                {
                    return Err(E::Borrowed(id));
                }
                if let Some(new) = &flow.destination {
                    let compatible = match (row.seal, new.seal) {
                        (Seal::Local, Seal::Local) => {
                            row.carrier == new.carrier
                                && row.groups.len() == new.groups.len()
                                && row.groups.iter().all(|(k, g)| {
                                    new.groups
                                        .get(k)
                                        .is_some_and(|other| g.cells == other.cells)
                                })
                        }
                        (Seal::Finite { module: x, .. }, Seal::Finite { module: y, .. }) => x == y,
                        (
                            Seal::Recursive {
                                module: m,
                                holder: x,
                                predicate: p,
                                generation: g,
                            },
                            Seal::Recursive {
                                module: n,
                                holder: y,
                                predicate: q,
                                generation: h,
                            },
                        ) => m == n && x == y && p == q && g <= h,
                        _ => false,
                    };
                    if !compatible
                        || new.element != row.element
                        || new.bytes != row.bytes
                        || expected.owners.get(&id) != Some(new)
                    {
                        return Err(E::Destination(id));
                    }
                    next.insert(id, new.clone())?;
                } else {
                    if !released.contains(&id)
                        || row
                            .groups
                            .values()
                            .any(|g| g.stamp.place != owner_sets::Place::Independent)
                    {
                        return Err(E::Release(id));
                    }
                    freed.insert(id);
                }
            }
            if let Some(&id) = remaining.keys().next() {
                return Err(E::Source(id));
            }
            if let Some(&id) = released.symmetric_difference(&freed).next() {
                return Err(E::Release(id));
            }
            old.facts_after(delta, &mut next, expected, b)?;
            next.separated(b)?;
            if next != *expected {
                return Err(E::Effect);
            }
            check(&next, b)?;
            charge(b, 1)?;
            Ok(next)
        })
    }
}

/// The same adapters can feed the existing ledger or expose *uncommitted*
/// physical premises to the check-only proof path. Never mix both modes.
pub(super) enum Sink<'a> {
    Record(&'a mut Vec<Step>),
    Gather(&'a mut Vec<physical::Premise>),
}

pub(super) fn record(
    sink: &mut Sink<'_>,
    at: Boundary,
    current: &mut ResourceFootprint,
    expected: &ResourceFootprint,
    delta: ResourceDelta,
    released: &BTreeSet<Id>,
    b: &mut LogicBudget,
) -> Check<()> {
    match sink {
        Sink::Record(steps) => {
            let input = current.clone();
            current.commit(&delta, expected, released, b)?;
            steps.push(Step { at, input, delta });
        }
        Sink::Gather(premises) => {
            // This cursor only traverses independently observed snapshots.
            // No proposed output or delta has entered it.
            charge(b, 1 + expected.owners.len() + expected.facts.len())?;
            premises.push(physical::Premise {
                at,
                input: std::mem::replace(current, expected.clone()),
                output: expected.clone(),
                required: delta,
                released: released.clone(),
            });
        }
    }
    Ok(())
}

//! Eliminate a cut on actual reserved originals. The input and output spines
//! have been audited separately, including the predecessor links and Base.
//! No selector, key, raw pointer or diagnostic substitution supplies a leaf.
use super::*;
use crate::predicate_logic::delivery::{Equation, word::Cut};

type Spine<'a> = &'a [&'a InductiveInstance];

#[derive(Clone, Copy)]
pub(super) struct Product<'a> {
    pub scope: u64,
    pub terminal: &'a InductiveInstance,
    pub spine: Spine<'a>,
    pub separate: Option<&'a InductiveInstance>,
}

impl<'a> Product<'a> {
    pub(super) fn bind(
        state: &'a ResourceState,
        spine: Spine<'a>,
        separate: Option<&'a InductiveInstance>,
    ) -> Result<Self, Error> {
        let tail = step_of(spine.last().ok_or(Error::Profile)?)?.tail;
        Ok(Self {
            scope: state.next_predicate_scope,
            terminal: state
                .predicates
                .sealed_inductive
                .get(&tail)
                .ok_or(Error::Profile)?,
            spine,
            separate,
        })
    }

    pub(super) fn equation(self, at: Option<usize>, detach: bool) -> Result<Equation, Error> {
        let n = self.spine.len();
        if n == 0 {
            return Err(Error::Profile);
        }
        Ok(match (at, self.separate, detach) {
            (Some(i), None, true) if i > 0 && i < n - 1 => Cut {
                left: i,
                middle: 1,
                right: n - i - 1,
            }
            .split(),
            (Some(i), Some(_), false) if i > 0 && i <= n => Cut {
                left: i,
                middle: 1,
                right: n - i,
            }
            .join(),
            (None, None, false) => Equation {
                sources: (0..n).map(|j| (0, j)).collect(),
            },
            _ => return Err(Error::Profile),
        })
    }

    pub(super) fn base(self) -> Result<&'a InductiveInstance, Error> {
        let last = self.spine.last().ok_or(Error::Profile)?;
        let tail = step_of(last)?.tail;
        let profile = traversal_shape(&last.definition.body).ok_or(Error::Profile)?;
        let prior = profile.before.ok_or(Error::Profile)?;
        let previous = last.arguments.get(profile.root).ok_or(Error::Profile)?;
        Some(self.terminal)
            .filter(|b| {
                b.id == tail
                    && b.branch() == Some(BranchId::Base)
                    && b.arguments.len() == last.definition.body.parameters.len()
                    && b.arguments.get(prior) == Some(previous)
                    && b.arguments[profile.root] == b.arguments[profile.end]
                    && b.definition == last.definition
                    && b.memory == last.memory
                    && b.opening.is_none()
                    && b.witnesses.is_empty()
                    && b.folded
                    && !b.stale
                    && tail.0 < self.scope
            })
            .ok_or(Error::Profile)
    }

    // Only the edited imported root may issue a replacement order. It is
    // evidence about every actual edge, never a source of those edges.
    fn check_order(self, edited: bool) -> Result<(), Error> {
        let head = step_of(self.spine.first().ok_or(Error::Profile)?)?;
        let imported = matches!(
            head.allocation,
            AbstractAllocationId::SummaryInstance { .. }
        );
        if !imported && head.residual.is_some() || imported && edited && head.residual.is_none() {
            return Err(Error::Profile);
        }
        for (i, n) in self.spine.iter().enumerate() {
            let s = step_of(n)?;
            if i != 0 && s.residual.is_some()
                || head
                    .residual
                    .as_ref()
                    .is_some_and(|r| !r.matches(i, self.spine.len(), n.id, s))
            {
                return Err(Error::Profile);
            }
        }
        Ok(())
    }

    fn ids(self) -> Result<Vec<AbstractAllocationId>, Error> {
        self.spine
            .iter()
            .map(|r| Ok(step_of(r)?.allocation))
            .collect()
    }

    // Recover the cut from the actual sealed originals, never the builder's
    // position or the order of resources in a call observation.
    pub(super) fn placement(self, after: Product<'_>) -> Result<Cut, Error> {
        let moved = step_of(self.separate.ok_or(Error::Profile)?)?;
        if after.separate.is_some() {
            return Err(Error::Profile);
        }
        Cut::recover(&self.ids()?, &[moved.allocation], &after.ids()?).ok_or(Error::Profile)
    }

    pub(super) fn verify(
        self,
        after: Product<'_>,
        at: Option<usize>,
        budget: &mut LogicBudget,
    ) -> Result<(), Error> {
        let eq = self.equation(at, after.separate.is_some())?;
        if after.spine.is_empty() || self.spine[0].arguments != after.spine[0].arguments {
            return Err(Error::Profile);
        }
        self.check_order(false)?;
        after.check_order(at.is_some())?;
        let main = self.ids()?;
        let extra = self
            .separate
            .map(|r| step_of(r).map(|s| s.allocation))
            .transpose()?;
        let mut groups = vec![main.as_slice()];
        if extra.is_some() {
            groups.push(extra.as_slice());
        }
        let mut output = after.ids()?;
        if let Some(n) = after.separate {
            output.push(step_of(n)?.allocation);
        }
        eq.verify(&groups, &output, budget)
            .map_err(|_| Error::Budget)?
            .ok_or(Error::Profile)?;

        // Check local dependencies independently of the builder's common
        // suffix calculation. A change of parent stamp alone is not a change
        // of predecessor. No unaccounted fresh slot, even on a miss.
        let start = self.scope;
        let end = after.scope;
        let mut used = BTreeSet::new();
        let mut issued = 0u64;
        let mut check_id = |old: InductiveInstanceId, new: InductiveInstanceId, changed: bool| {
            if old.0 >= start || !used.insert(new) {
                return Err(Error::Profile);
            }
            if changed {
                if !(start..end).contains(&new.0) {
                    return Err(Error::Profile);
                }
                issued += 1;
            } else if old != new {
                return Err(Error::Profile);
            }
            Ok(())
        };
        let old_base = self.base()?;
        let new_base = after.base()?;
        let last = after.spine.last().ok_or(Error::Profile)?;
        let last_changed = main.last() != output.get(after.spine.len() - 1);
        check_id(old_base.id, new_base.id, last_changed)?;
        let profile = traversal_shape(&self.spine[0].definition.body).ok_or(Error::Profile)?;
        let prior = profile.before.ok_or(Error::Profile)?;
        if old_base.definition != self.spine[0].definition
            || new_base.definition != old_base.definition
        {
            return Err(Error::Profile);
        }
        let mut expected = old_base.clone();
        expected.id = new_base.id;
        // Both Base predecessors have already been checked against the last
        // Step. All other coordinates, including the endpoint, are framed.
        expected.arguments[prior] = last
            .arguments
            .get(profile.root)
            .ok_or(Error::Profile)?
            .clone();
        if expected != *new_base {
            return Err(Error::Profile);
        }
        for (i, &(group, j)) in eq.sources.iter().enumerate().rev() {
            let new = after
                .spine
                .get(i)
                .copied()
                .or(after.separate)
                .ok_or(Error::Profile)?;
            let old = if group == 0 {
                self.spine[j]
            } else {
                self.separate.ok_or(Error::Profile)?
            };
            let (a, b) = (step_of(old)?, step_of(new)?);
            let predecessor =
                |word: &[AbstractAllocationId], k: usize| k.checked_sub(1).map(|p| word[p]);
            let detached = i == after.spine.len();
            let changed = detached
                || group != 0
                || a.tail != b.tail
                || predecessor(&main, j) != predecessor(&output, i);
            check_id(old.id, new.id, changed)?;
            if a.pointer != b.pointer
                || a.permission != b.permission
                || a.borrowing != b.borrowing
                || a.storage != b.storage
                || a.retired_predecessor != b.retired_predecessor
                || a.returned_root != b.returned_root
                || new.definition != old.definition
                || new.definition != old_base.definition
                || new.opaque_origin != old.opaque_origin
                || new.memory != old.memory
                || new.arguments.len() != new.definition.body.parameters.len()
                || new.stale
            {
                return Err(Error::Profile);
            }
            if detached {
                let opening = new.opening.as_ref().ok_or(Error::Profile)?;
                if new.folded
                    || b.attached_to.is_some()
                    || b.tail != a.tail
                    || b.residual.is_some()
                    || b.binding.is_none()
                    || new.arguments != old.arguments
                    || !new.witnesses.is_empty()
                    || opening.source_action.is_some()
                    || opening.tail != cleanup::TailReceipt::Reassigned
                    || new.id.0.checked_add(1) != Some(opening.id.0)
                {
                    return Err(Error::Profile);
                }
                check_id(old.id, InductiveInstanceId(opening.id.0), true)?;
            } else {
                let parent = i.checked_sub(1).map(|k| after.spine[k]);
                let child = after.spine.get(i + 1).copied().unwrap_or(new_base);
                if !new.folded
                    || new.opening.is_some()
                    || b.tail != child.id
                    || b.attached_to != parent.map(|r| r.id)
                    || b.binding.is_some() != parent.is_none()
                    || new.arguments.get(profile.root) != old.arguments.get(profile.root)
                    || new.arguments[profile.end] != new_base.arguments[profile.end]
                    || profile
                        .last
                        .is_some_and(|k| new.arguments[k] != new_base.arguments[k])
                    || parent
                        .is_some_and(|p| new.arguments.get(prior) != p.arguments.get(profile.root))
                    || new.witnesses.len() != new.definition.body.step.witnesses.len()
                    || new
                        .witnesses
                        .first()
                        .is_some_and(|w| Some(w) != child.arguments.get(profile.root))
                {
                    return Err(Error::Profile);
                }
                if !changed {
                    let mut retained = old.clone();
                    let s = retained.construction.step_mut().ok_or(Error::Profile)?;
                    s.attached_to = b.attached_to;
                    s.binding = b.binding;
                    if retained != *new {
                        return Err(Error::Profile);
                    }
                }
            }
        }
        if end.checked_sub(start) != Some(issued) {
            return Err(Error::Profile);
        }
        Ok(())
    }
}

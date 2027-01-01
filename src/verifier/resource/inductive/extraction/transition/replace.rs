//! Reconstruct a closed word from the cut's ordered sources. All changes
//! are private to the transition candidate, including the empty constructor.
use super::*;
use crate::predicate_logic::delivery::word::renewed_prefix;
use product::Product;

type Destination = (PredicateHolder, PredicateBinding);

impl Product<'_> {
    // The cut cannot borrow a record from another chain. Withdraw the exact
    // original and every sealed edge, including Base, before projecting SSA.
    pub(super) fn withdraw(
        self,
        out: &mut ResourceState,
        holder: PredicateHolder,
    ) -> Result<Vec<InductiveInstance>, Error> {
        let (root, rest) = self.spine.split_first().ok_or(Error::Profile)?;
        let mut records = Vec::with_capacity(self.spine.len() + 1);
        let first = out
            .predicates
            .inductive
            .remove(&holder)
            .ok_or(Error::Profile)?;
        if &first != *root {
            return Err(Error::Profile);
        }
        records.push(first);
        for record in rest.iter().copied().chain([self.base()?]) {
            let actual = out
                .predicates
                .sealed_inductive
                .remove(&record.id)
                .ok_or(Error::Profile)?;
            if &actual != record {
                return Err(Error::Profile);
            }
            records.push(actual);
        }
        Ok(records)
    }

    pub(super) fn install(
        self,
        out: &mut ResourceState,
        delivery: Delivery,
        (holder, binding): Destination,
        detached: Option<Destination>,
        budget: &mut LogicBudget,
    ) -> Result<InductiveInstanceId, Error> {
        if self.separate.is_none() {
            if delivery
                .envelope(self.spine.len())
                .ok_or(Error::Profile)?
                .is_some()
                != detached.is_some()
            {
                return Err(Error::Profile);
            }
        } else if detached.is_some() {
            return Err(Error::Profile);
        }
        let eq = delivery
            .equation(self.spine.len(), self.separate.as_slice().len())
            .ok_or(Error::Profile)?;
        charge(budget, eq.sources.len())?;
        let mut sources = eq
            .instantiate(&[self.spine, self.separate.as_slice()])
            .ok_or(Error::Profile)?;
        let receipt = if let Some(dest) = detached {
            Some((sources.pop().ok_or(Error::Profile)?, dest))
        } else {
            None
        };
        let old_ids = self.spine.iter().map(|r| r.id).collect::<Vec<_>>();
        let new_ids = sources.iter().map(|r| r.id).collect::<Vec<_>>();
        let renew = renewed_prefix(&old_ids, &new_ids);
        let root = *self.spine.first().ok_or(Error::Profile)?;
        let profile = traversal_shape(&root.definition.body).ok_or(Error::Profile)?;
        let prior = profile.before.ok_or(Error::Profile)?;
        let base = self.base()?;
        #[cfg(test)]
        let mut frame = out.clone();
        let mut chain = Vec::with_capacity(sources.len() + 1);
        for (i, old) in sources.iter().copied().chain([base]).enumerate() {
            // Keep the deterministic scope allocation order of the input
            // traversal. The separate opening is not a child in the new word.
            if let Some((item, (h, b))) = receipt
                && self.spine.get(i).is_some_and(|r| r.id == item.id)
            {
                let mut member = item.clone();
                let step = member.construction.step_mut().ok_or(Error::Profile)?;
                step.attached_to = None;
                step.binding = Some(b);
                member.folded = false;
                relink::record_reassignment(out, h, member).map_err(resource)?;
            }
            let mut record = old.clone();
            if i < renew {
                record.id = out.fresh_inductive_id().map_err(resource)?;
                if !old.folded {
                    // A separate member moves into the destination context.
                    // Never use its retired edge or source segment's endpoint.
                    if self.separate.is_none_or(|s| s.id != old.id) {
                        return Err(Error::Profile);
                    }
                    record.opening = None;
                    record.folded = true;
                    record.arguments = root.arguments.clone();
                    record.arguments[profile.root] = old.arguments[profile.root].clone();
                    record.witnesses = root.witnesses.clone();
                }
                if i > 0 {
                    record.arguments[prior] = sources[i - 1].arguments[profile.root].clone();
                }
                if let [w] = record.witnesses.as_mut_slice() {
                    *w =
                        sources.get(i + 1).copied().unwrap_or(base).arguments[profile.root].clone();
                }
            }
            chain.push(record);
        }
        let mut order = Vec::with_capacity(sources.len());
        for (i, old) in sources.iter().enumerate() {
            let parent = i.checked_sub(1).map(|j| chain[j].id);
            let tail = chain[i + 1].id;
            let record = &mut chain[i];
            let step = record.construction.step_mut().ok_or(Error::Profile)?;
            step.binding = parent.is_none().then_some(binding);
            step.attached_to = parent;
            step.tail = tail;
            order.push((record.id, step_of(old)?.allocation, tail));
        }
        if renew != 0
            && matches!(
                step_of(root)?.allocation,
                AbstractAllocationId::SummaryInstance { .. }
            )
        {
            chain[0]
                .construction
                .step_mut()
                .ok_or(Error::Profile)?
                .residual = Some(std::sync::Arc::new(Residual(order)));
        }
        let mut records = chain.into_iter();
        let first = records.next().ok_or(Error::Profile)?;
        let id = first.id;
        if out.predicates.inductive.insert(holder, first).is_some() {
            return Err(Error::Profile);
        }
        for r in records {
            if out.predicates.sealed_inductive.insert(r.id, r).is_some() {
                return Err(Error::Profile);
            }
        }
        #[cfg(test)]
        {
            // Strip the observed product rather than building another one.
            // Installation may change no other ledger, heap or SSA value.
            let mut rest = out.clone();
            let mut node = rest.predicates.inductive.remove(&holder).unwrap();
            assert_eq!(node.id, id);
            assert_eq!(node.construction.step().unwrap().binding, Some(binding));
            for source in sources {
                let step = node.construction.step().unwrap();
                let original = source.construction.step().unwrap();
                assert_eq!(step.allocation, original.allocation);
                assert_eq!(step.permission, original.permission);
                node = rest.predicates.sealed_inductive.remove(&step.tail).unwrap();
            }
            assert_eq!(node.branch(), Some(BranchId::Base));
            if let Some((source, (h, b))) = receipt {
                let item = rest.predicates.inductive.remove(&h).unwrap();
                let step = item.construction.step().unwrap();
                assert_eq!(step.binding, Some(b));
                assert_eq!(
                    step.permission,
                    source.construction.step().unwrap().permission
                );
            }
            frame.next_predicate_scope = rest.next_predicate_scope;
            assert_eq!(frame, rest);
        }
        Ok(id)
    }
}

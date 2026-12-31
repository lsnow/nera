//! Link replay on frozen pre/post states, without invoking the search,
//! extraction transfer, insertion transfer, or the sequence report. Bind the
//! observed substitution only *after* finding the actual physical originals.
use super::*;
#[cfg(test)]
mod tests;
use crate::verifier::summary::{audit::WorldInstantiation, transition::Partition};

// These records are already checked by the production CFG. Walk their closed
// edges, never a raw link or the order of a diagnostic substitution.
fn word(
    state: &ResourceState,
    holder: PredicateHolder,
    mut visit: impl FnMut() -> Result<(), Error>,
) -> Result<Vec<&InductiveInstance>, Error> {
    let mut node = state
        .inductive_predicate_instance(holder)
        .ok_or(Error::Profile)?;
    let mut parent = None;
    let mut seen = BTreeSet::new();
    let mut out = vec![];
    loop {
        visit()?;
        if !seen.insert(node.id)
            || !node.folded
            || node.stale
            || node.id.0 >= state.next_predicate_scope
        {
            return Err(Error::Profile);
        }
        if node.branch() == Some(BranchId::Base) && !out.is_empty() {
            return Ok(out);
        }
        let head = step_of(node)?;
        if head.attached_to != parent || head.binding.is_some() != parent.is_none() {
            return Err(Error::Profile);
        }
        out.push(node);
        parent = Some(node.id);
        node = state
            .predicates
            .sealed_inductive
            .get(&head.tail)
            .filter(|n| n.id == head.tail)
            .ok_or(Error::Profile)?;
    }
}

fn separate(state: &ResourceState) -> Result<Option<&InductiveInstance>, Error> {
    match state.predicates.extraction {
        Some(Obligation::Detached(holder, generation)) => {
            let node = state
                .inductive_predicate_instance(holder)
                .ok_or(Error::Profile)?;
            let receipt = node.opening.as_ref().ok_or(Error::Profile)?;
            if node.id != generation
                || receipt.source_action.is_some()
                || receipt.tail != cleanup::TailReceipt::Reassigned
                || node.id.0.checked_add(1) != Some(receipt.id.0)
                || receipt.id.0 >= state.next_predicate_scope
                || node.folded
                || node.stale
                || step_of(node)?.attached_to.is_some()
            {
                return Err(Error::Profile);
            }
            Ok(Some(node))
        }
        None => Ok(None),
        _ => Err(Error::Profile),
    }
}

impl ResourceState {
    // Compare the raw call boundary, not the contract view in which the
    // reserved root looks available. The only old SSA value that changes
    // is the independent member's owner. Even a correctly rebuilt spine
    // cannot account for a second usable copy of that token.
    pub(in crate::verifier) fn spends_receipt(
        &self,
        root: PredicateBinding,
        item: PredicateBinding,
        after: &Self,
        result: PredicateBinding,
    ) -> Option<()> {
        let Some(Obligation::Detached(holder, generation)) = self.predicates.extraction else {
            return None;
        };
        let moved = step_of(separate(self).ok()??).ok()?;
        let AbstractValue::Permission(reserved) = *self.value(root.permission)? else {
            return None;
        };
        let AbstractValue::Pointer(address) = *self.value(root.pointer)? else {
            return None;
        };
        let spent = moved
            .permission
            .with_availability(PermissionAvailability::Consumed);
        if moved.binding != Some(item)
            || moved.permission.availability() != PermissionAvailability::Available
            || moved.permission.provenance() != AbstractProvenance::Known(moved.allocation)
            || reserved.availability() != PermissionAvailability::Consumed
            || reserved.provenance() != address.provenance()
            || reserved.provenance() == moved.permission.provenance()
            || after.predicates.inductive.contains_key(&holder)
            || after.predicates.sealed_inductive.contains_key(&generation)
            || self.value(item.pointer) != Some(&AbstractValue::Pointer(moved.pointer))
            || self.value(item.permission) != Some(&AbstractValue::Permission(moved.permission))
            || separate(after).ok()?.is_some()
            || !self.loans.is_empty()
            || !after.loans.is_empty()
            || self.value(result.pointer).is_some()
            || self.value(result.permission).is_some()
            || self.values().len().checked_add(2)? != after.values().len()
            || after.value(result.pointer)? != &AbstractValue::Pointer(address)
            || after.value(result.permission)? != &AbstractValue::Permission(reserved)
        {
            return None;
        }
        for (&id, &old) in self.values() {
            let expected = if id == item.permission {
                AbstractValue::Permission(spent)
            } else {
                if let AbstractValue::Permission(token) = old
                    && token.availability() == PermissionAvailability::Available
                    && [reserved.provenance(), moved.permission.provenance()]
                        .contains(&token.provenance())
                {
                    return None;
                }
                old
            };
            if after.value(id)? != &expected {
                return None;
            }
        }
        Some(())
    }

    // A read-only projection of an already audited boundary. Follow only
    // closed records (or the current detached receipt), never raw fields.
    pub(in crate::verifier) fn delivery_originals(
        &self,
        binding: PredicateBinding,
    ) -> Option<Vec<(AbstractPointer, AbstractPermission)>> {
        let mut roots = self.predicates.inductive.iter().filter(|(_, n)| {
            n.construction
                .step()
                .is_some_and(|s| s.binding == Some(binding))
        });
        let (members, reserved) = if let Some((&holder, root)) = roots.next() {
            if roots.next().is_some() || self.forest_originals(binding).is_some() {
                return None;
            }
            let nodes = if root.folded {
                word(self, holder, || Ok(())).ok()?
            } else {
                if !matches!(self.predicates.extraction, Some(Obligation::Detached(h, _)) if h == holder)
                    || separate(self).ok()??.id != root.id
                {
                    return None;
                }
                vec![root]
            };
            let members = nodes
                .into_iter()
                .map(|n| {
                    let s = n.construction.step()?;
                    Some((s.pointer, s.permission))
                })
                .collect::<Option<Vec<_>>>()?;
            (members, root.folded)
        } else {
            (self.forest_originals(binding)?, true)
        };
        let &(p, token) = members.first()?;
        let actual = if reserved {
            token.with_availability(PermissionAvailability::Consumed)
        } else {
            token
        };
        (self.value(binding.pointer) == Some(&AbstractValue::Pointer(p))
            && self.value(binding.permission) == Some(&AbstractValue::Permission(actual)))
        .then_some(members)
    }
}

pub(crate) fn check_delivery(
    before: &ResourceState,
    after: &ResourceState,
    args: &[VirValueId],
    results: &[VirValue],
    (body, partition): (&crate::verifier::summary::FunctionSummary, Partition),
    observed: &WorldInstantiation,
    budget: &mut LogicBudget,
) -> Result<(), Error> {
    let ([pointer, permission, rest @ ..], [out, token]) = (args, results) else {
        return Err(Error::Profile);
    };
    if crate::verifier::summary::transition::direct_world(body, observed) != Some(partition) {
        return Err(Error::Profile);
    }
    let binding = PredicateBinding {
        pointer: *pointer,
        permission: *permission,
    };
    charge(
        budget,
        1 + before.predicates.inductive.len() + observed.resources.len(),
    )?;
    let mut roots = before.predicates.inductive.iter().filter(|(_, n)| {
        n.construction
            .step()
            .is_some_and(|s| s.binding == Some(binding))
    });
    let (&holder, root) = roots.next().ok_or(Error::Profile)?;
    if roots.next().is_some() {
        return Err(Error::Profile);
    }
    let input = word(before, holder, || charge(budget, 1))?;
    let item = separate(before)?;
    // Check the unspent frame at the actual instruction, before any CFG
    // renaming on the elimination arm. Include empty terminal constructors.
    charge(
        budget,
        before.allocations.len() + before.predicates.sealed_inductive.len(),
    )?;
    let mut spent = BTreeSet::new();
    let mut tails = BTreeSet::new();
    for n in &input {
        let s = step_of(n)?;
        spent.insert(s.allocation);
        tails.insert(s.tail);
    }
    if let Some(n) = item {
        spent.insert(step_of(n)?.allocation);
    }
    if before.allocations.len() != after.allocations.len()
        || before
            .allocations
            .iter()
            .any(|(id, a)| !spent.contains(id) && after.allocations.get(id) != Some(a))
        || before.predicates.inductive.iter().any(|(h, n)| {
            *h != holder
                && item.is_none_or(|x| n.id != x.id)
                && after.predicates.inductive.get(h) != Some(n)
        })
        || before.predicates.sealed_inductive.iter().any(|(id, n)| {
            !tails.contains(id) && after.predicates.sealed_inductive.get(id) != Some(n)
        })
    {
        return Err(Error::Profile);
    }
    // The result of a conditional transfer is inaccessible until the checked
    // discriminator and exact unpack. Inspect its sealed continuation, not a
    // second live copy and not the state of an arbitrary successor block.
    let post = match partition {
        Partition::Selection { predicate, .. }
            if predicate == root.declaration() && item.is_none() && rest.len() == 1 =>
        {
            after.delivery_continuation(holder).ok_or(Error::Profile)?
        }
        Partition::Attachment {
            predicate,
            occupied,
        } if predicate == root.declaration() && occupied == (input.len() > 1) => {
            let [x, q] = rest else {
                return Err(Error::Profile);
            };
            let moved = item.ok_or(Error::Profile)?;
            let member = PredicateBinding {
                pointer: *x,
                permission: *q,
            };
            let result = PredicateBinding {
                pointer: out.id,
                permission: token.id,
            };
            if moved.definition != root.definition
                || before
                    .spends_receipt(binding, member, after, result)
                    .is_none()
            {
                return Err(Error::Profile);
            }
            after
        }
        _ => return Err(Error::Profile),
    };
    let output = word(post, holder, || charge(budget, 1))?;
    let detached = separate(post)?;
    // An extra copy of a retired constructor cannot survive outside the
    // traversed word. The suspended state contains only the unspent frame.
    let holders = before
        .predicates
        .inductive
        .len()
        .checked_sub(1 + usize::from(item.is_some()))
        .ok_or(Error::Profile)?;
    let sealed = before
        .predicates
        .sealed_inductive
        .len()
        .checked_sub(input.len())
        .ok_or(Error::Profile)?;
    if post.predicates.inductive.len() != holders + 1 + usize::from(detached.is_some())
        || post.predicates.sealed_inductive.len() != sealed + output.len()
        || matches!(partition, Partition::Selection { .. })
            && (after.predicates.inductive.len() != holders
                || after.predicates.sealed_inductive.len() != sealed)
    {
        return Err(Error::Profile);
    }
    let returned = step_of(detached.unwrap_or(output[0]))?;
    let originals = product::Product::bind(before, &input, item)?;
    let delivered = product::Product::bind(post, &output, detached)?;
    let at = if let Partition::Selection { .. } = partition {
        let selected = if detached.is_some() {
            Some(
                input
                    .iter()
                    .position(|n| {
                        n.construction
                            .step()
                            .is_some_and(|s| s.allocation == returned.allocation)
                    })
                    .ok_or(Error::Profile)?,
            )
        } else {
            None
        };
        // Recheck the particular cell against the actual closed spine.
        // Neither a diagnostic substitution nor the outer case identifies
        // a deeper original, even if every public effect agrees.
        let proof = body.extraction.as_ref().ok_or(Error::Profile)?;
        let [selector] = rest else {
            return Err(Error::Profile);
        };
        let answer = PredicateBinding {
            pointer: out.id,
            permission: token.id,
        };
        if before.suspends_result(binding, after, answer, selected.unwrap_or(0)) != Some(holder)
            || before.value(*selector) != after.value(*selector)
            || !proof.plan.covers_cases(&proof.exits)
        {
            return Err(Error::Profile);
        }
        let members = input
            .iter()
            .map(|n| Ok(step_of(n)?.pointer))
            .collect::<Result<Vec<_>, Error>>()?;
        proof
            .plan
            .confirms(
                before,
                *before.value(*selector).ok_or(Error::Profile)?,
                members.into_iter(),
                selected.unwrap_or(0),
                observed.return_evidence,
            )
            .ok_or(Error::Profile)?;
        selected
    } else {
        if detached.is_some()
            || returned.binding
                != Some(PredicateBinding {
                    pointer: out.id,
                    permission: token.id,
                })
        {
            return Err(Error::Profile);
        }
        let actual = originals.placement(delivered)?;
        let proof = body.insertion.as_ref().ok_or(Error::Profile)?;
        if !proof.covers_suffix()
            || proof.plan.expand(observed.return_evidence, input.len()) != Some(actual)
        {
            return Err(Error::Profile);
        }
        Some(actual.left)
    };
    originals.verify(delivered, at, budget)?;
    let reservation = if item.is_some() {
        returned
            .permission
            .with_availability(PermissionAvailability::Consumed)
    } else {
        returned.permission
    };
    let ptr = AbstractValue::Pointer(returned.pointer);
    if after.value(out.id) != Some(&ptr)
        || after.value(token.id) != Some(&AbstractValue::Permission(reservation))
        || observed.results != [ptr, AbstractValue::Permission(returned.permission)]
        || observed.resources.len() != input.len() + usize::from(item.is_some())
    {
        return Err(Error::Profile);
    }
    for (i, n) in input.iter().copied().chain(item).enumerate() {
        let s = step_of(n)?;
        let actual = &observed.resources[i];
        let position = |binding: PredicateBinding| {
            args.iter()
                .position(|&id| id == binding.pointer)
                .ok_or(Error::Profile)
        };
        let formal = match s.binding {
            Some(b) => ResourceName::Input {
                parameter: position(b)?,
                payload_offsets: vec![],
            },
            None => ResourceName::InductiveChild {
                parameter: position(binding)?,
            },
        };
        if actual.formal != formal
            || actual.allocation != s.allocation
            || actual.base != 0
            || before
                .allocation(s.allocation)
                .is_none_or(|a| a.size_bytes() != actual.size)
        {
            return Err(Error::Profile);
        }
    }
    Ok(())
}

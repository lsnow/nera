//! Instantiate the frozen induction in constructor postorder. Prepare a
//! temporary ABI view for ordinary contract checks, not for publication.
use super::*;
use extraction::{Call, ExtractionFailure as Error};

pub(in crate::verifier) fn consume(
    input: &ResourceState,
    arguments: &[VirValueId],
    results: &[VirValue],
    proof: &DrainSummary,
    budget: &mut LogicBudget,
) -> Result<Call, Error> {
    let [pointer, permission] = arguments else {
        return Err(Error::Profile);
    };
    let [result] = results else {
        return Err(Error::Profile);
    };
    let holder = PredicateHolder(pointer.get());
    let nodes = &input.predicates.compositions;
    let root = nodes.get(&holder).ok_or(Error::Profile)?;
    if root.binding
        != Some(PredicateBinding {
            pointer: *pointer,
            permission: *permission,
        })
        || root.declaration.declaration != proof.predicate
        || root
            .parameters(input)
            .map_err(|_| Error::Profile)?
            .iter()
            .skip(1)
            .any(|a| !matches!(a,BranchValue::Address{value,..} if value.is_exact_null()))
        || result.ty != VirType::U64
        || input.value(result.id).is_some()
    {
        return Err(Error::Profile);
    }
    let error = |e| {
        if e == E::Budget {
            Error::Budget
        } else {
            Error::Profile
        }
    };
    let selected = reader::Selection::select(input, holder, budget).map_err(error)?;
    let mut before = input.transition_candidate();
    let mut members = Vec::new();
    for &(h, _, _) in &selected.members {
        members.push(
            before
                .predicates
                .compositions
                .remove(&h)
                .ok_or(Error::Profile)?
                .pointer,
        );
    }
    *before.value_mut(*permission).ok_or(Error::Profile)? =
        AbstractValue::Permission(root.permission);
    let mut next = input.transition_candidate();
    let mut todo = vec![(holder, false)];
    let mut evidence = None;
    while let Some((h, retire)) = todo.pop() {
        budget.charge(1).map_err(|_| Error::Budget)?;
        let n = nodes.get(&h).ok_or(Error::Profile)?;
        if retire {
            if n.children
                .iter()
                .filter_map(|e| e.target)
                .any(|(c, _)| next.predicates.compositions.contains_key(&c))
                || next.predicates.compositions.remove(&h).as_ref() != Some(n)
            {
                return Err(Error::Profile);
            }
            next.allocation_mut(n.allocation)
                .ok_or(Error::Profile)?
                .mark_dead();
            cleanup::check_dead_exclusive(
                &next,
                &step::HeadCarrier {
                    allocation: n.allocation,
                    binding: n.binding,
                    storage: None,
                    borrowing: None,
                    pointer: n.pointer,
                    permission: n.permission,
                },
            )
            .map_err(error)?;
        } else {
            if n.children
                .iter()
                .map(|e| e.field)
                .ne(proof.fields.iter().copied())
            {
                return Err(Error::Profile);
            }
            let mut live = BTreeMap::new();
            let mut mask = 0usize;
            for (i, edge) in n.children.iter().enumerate() {
                if let Some((c, _)) = edge.target {
                    if edge.slot.is_none() {
                        return Err(Error::Profile);
                    }
                    mask |= 1usize.checked_shl(i as u32).ok_or(Error::Budget)?;
                    live.insert(edge.field, c);
                }
            }
            if h == holder {
                evidence = Some(mask);
            }
            todo.push((h, true));
            for field in proof.orders.get(mask).ok_or(Error::Profile)?.iter().rev() {
                todo.push((live.remove(field).ok_or(Error::Profile)?, false));
            }
            if !live.is_empty() {
                return Err(Error::Profile);
            }
        }
    }
    // No new SSA yet: the projected ledger must equal the exact external
    // frame; prior generations, nonparticipating allocations and values stay.
    if next.predicates != before.predicates
        || next.next_predicate_scope != input.next_predicate_scope
        || next.values != input.values
        || input.allocations.iter().any(|(id, a)| {
            !selected.members.iter().any(|m| m.2 == *id) && next.allocation(*id) != Some(a)
        })
    {
        return Err(Error::Profile);
    }
    factory::check_packed(&next, budget).map_err(error)?;
    next.define_value(result.id, AbstractValue::U64(U64Interval::unknown()))
        .map_err(|_| Error::Profile)?;
    Ok(Call {
        before,
        state: next,
        members,
        item: None,
        evidence: evidence.ok_or(Error::Profile)?,
    })
}

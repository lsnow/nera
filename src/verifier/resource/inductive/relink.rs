//! Replace a window of live, concrete openings. Neither holder numbers nor
//! address equality establish membership. The old edges are opening receipts;
//! the new edges are proved from current memory by ordinary fresh folds.
use super::*;
use crate::predicate_logic::auxiliary::induction::{SegmentShape, segment_shape};
use InductiveCheckError as Error;
use cleanup::TailReceipt;
use decomposition::{DecompositionRequest, check_decomposition};

fn invalid() -> Error {
    Error::Resource(PredicateError::InvalidBinding)
}
fn charge(budget: &mut LogicBudget, n: usize) -> Result<(), Error> {
    budget
        .charge(n)
        .map_err(|e| Error::Branch(BranchError::Logic(e)))
}
fn step(a: &InductiveAction) -> Result<(PredicateBinding, PredicateHolder), Error> {
    match &a.kind {
        InductiveActionKind::Fold {
            carrier: ActionCarrier::Step { head, tail },
            witnesses,
        } if witnesses.iter().all(Option::is_none) => Ok((*head, *tail)),
        _ => Err(invalid()),
    }
}

fn parent(
    state: &ResourceState,
    child: InductiveInstanceId,
    budget: &mut LogicBudget,
) -> Result<Option<PredicateHolder>, Error> {
    let mut found = None;
    for (&holder, record) in &state.predicates.inductive {
        charge(budget, 1)?;
        if record.construction.step().is_some_and(|s| s.tail == child)
            && (record.folded
                || record.stale
                || record
                    .opening
                    .as_ref()
                    .is_none_or(|o| o.tail != TailReceipt::Pending)
                || found.replace(holder).is_some())
        {
            return Err(invalid());
        }
    }
    Ok(found)
}

/// Rebuild a top-level, concrete one-step package around its *same* empty
/// child. Unlike refold, this consumes the old instance. It cannot change
/// a nested edge behind an outer opening or recover a consumed permission.
pub(super) fn replace_singleton(
    input: &ResourceState,
    old: &InductiveInstance,
    action: &InductiveAction,
    budget: &mut LogicBudget,
) -> Result<ResourceState, Error> {
    let (binding, tail) = step(action)?;
    let opening = old.opening.as_ref().ok_or_else(invalid)?;
    let h = cleanup::check_opening(old, opening.id).map_err(Error::Resource)?;
    let child = input
        .inductive_predicate_instance(tail)
        .ok_or_else(invalid)?;
    if old.stale
        || old.opaque_origin.is_some()
        || opening.tail != TailReceipt::Pending
        || h.binding != Some(binding)
        || h.borrowing.is_some()
        || h.storage.is_some()
        || child.branch() != Some(BranchId::Base)
        || h.tail != child.id
        || parent(input, old.id, budget)?.is_some()
        || parent(input, child.id, budget)? != Some(action.holder)
    {
        return Err(invalid());
    }
    if input.value(binding.permission) != Some(&AbstractValue::Permission(h.permission))
        || input.value(binding.pointer) != Some(&AbstractValue::Pointer(h.pointer))
    {
        return Err(Error::Resource(PredicateError::MissingAuthority));
    }
    super::super::transition::check_holder_frame(
        &input.predicates,
        &[action.holder, tail],
        &[action.holder],
    )
    .map_err(Error::Resource)?;
    let mut candidate = input.transition_candidate();
    candidate.predicates.inductive.remove(&action.holder);
    // The ordinary fresh constructor checks every field, head ownership,
    // initialization, separation and evaluated child argument before sealing.
    let InductiveActionKind::Fold { witnesses, .. } = &action.kind else {
        return Err(invalid());
    };
    step::transfer_step_with_budget(
        &candidate,
        &old.memory,
        &old.definition,
        old.definition.module,
        &StepEffect::Fold {
            holder: action.holder,
            parameters: action.parameters.clone(),
            witnesses: witnesses.clone(),
            head: binding,
            tail,
            tail_instance: child.id,
        },
        None,
        budget,
    )
}

/// Replay the frozen relation, not the overwritten fields. Each parent was
/// authenticated at unfold; the child must still be its exact live receipt.
pub(super) fn old_edge(
    parent: &InductiveInstance,
    child: &InductiveInstance,
    profile: &SegmentShape<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<(), Error> {
    let (before, last) = profile.predecessor.ok_or_else(invalid)?;
    let head = parent.construction.step().ok_or_else(invalid)?;
    let p = &parent.arguments;
    let c = &child.arguments;
    charge(budget, p.len())?;
    if head.tail != child.id
        || p.len() != 4
        || c.len() != p.len()
        || child.definition != parent.definition
        || child.memory != parent.memory
        || c[before] != p[profile.root]
        || c[last] != p[last]
        || c[profile.end] != p[profile.end]
        || parent.witnesses.len() != parent.definition.body.step.witnesses.len()
        || parent
            .witnesses
            .first()
            .is_some_and(|w| w != &c[profile.root])
        || p[profile.root]
            != instance::snapshot_value(
                BranchValue::Address {
                    pointee: profile.ty,
                    value: head.pointer,
                },
                budget,
            )?
    {
        return Err(invalid());
    }
    Ok(())
}

/// A removed owner can remain in the caller while an independent package
/// is forwarded. This is not an open list segment: no old edge may be used.
pub(super) fn check_detached_frame(
    state: &ResourceState,
    holder: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<(), Error> {
    let record = state
        .inductive_predicate_instance(holder)
        .ok_or_else(invalid)?;
    let opening = record.opening.as_ref().ok_or_else(invalid)?;
    let head = cleanup::check_opening(record, opening.id).map_err(Error::Resource)?;
    if opening.tail != TailReceipt::Reassigned
        || opening.source_action.is_some()
        || record.stale
        || record.opaque_origin.is_some()
        || !record.witnesses.is_empty()
        || head.borrowing.is_some()
        || head.storage.is_some()
        || head.attached_to.is_some()
        || head.returned_root.is_some()
        || head.pointer.provenance() != AbstractProvenance::Known(head.allocation)
        || opening.id.0 >= state.next_predicate_scope
        // Removal allocates the fresh receipt and its opening consecutively.
        || record.id.0.checked_add(1) != Some(opening.id.0)
    {
        return Err(invalid());
    }
    for other in state
        .predicates
        .inductive
        .values()
        .chain(state.predicates.sealed_inductive.values())
    {
        charge(budget, 1)?;
        if other.id == head.tail
            || other.id.0 == opening.id.0
            || other
                .construction
                .step()
                .is_some_and(|h| h.tail == record.id)
        {
            return Err(invalid());
        }
    }
    let binding = head.binding.ok_or_else(invalid)?;
    carrier::check_open_carrier(state, holder, record, binding).map_err(Error::Resource)?;
    check_node_initialized(state, head.allocation).map_err(Error::Resource)?;
    let profile =
        crate::predicate_logic::auxiliary::induction::traversal_shape(&record.definition.body)
            .ok_or_else(invalid)?;
    if record.arguments.get(profile.root)
        != Some(&instance::snapshot_value(
            BranchValue::Address {
                pointee: profile.ty,
                value: head.pointer,
            },
            budget,
        )?)
    {
        return Err(invalid());
    }
    let shape = record
        .definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&record.memory),
            budget,
        )
        .map_err(Error::Definition)?;
    let obs = Observations {
        retired_back_link: None,
        state,
        memory: &record.memory,
        shape: &shape,
        head: Some(head.allocation),
    };
    cleared_links(
        &obs,
        shape.root,
        profile.back_field.ok_or_else(invalid)?,
        profile.field,
    )
}

fn cleared_links(obs: &Observations<'_>, root: u32, back: u32, next: u32) -> Result<(), Error> {
    for field in [back, next] {
        if !matches!(obs.address_field(root,field),Ok(BranchValue::Address{value,..}) if value==AbstractPointer::null())
        {
            return Err(Error::Resource(PredicateError::UnprovedRepresentation));
        }
    }
    Ok(())
}

pub(in crate::verifier) fn replace(
    input: &ResourceState,
    unit: &crate::VirUnit,
    d: &InductiveResourceDefinition,
    first: &crate::VirPredicateAction,
    folds: &[InductiveAction],
    budget: &mut LogicBudget,
) -> Result<ResourceState, Error> {
    let memory = &unit.memory;
    let shape = d
        .body
        .validate(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(Error::Definition)?;
    let profile = segment_shape(&d.body).ok_or_else(invalid)?;
    let (before, _) = profile.predecessor.ok_or_else(invalid)?;
    let back = profile.back_field.ok_or_else(invalid)?;
    let (right, insert, left) = match folds {
        [r, x, l] => (r, Some(x), l),
        [r, l] => (r, None, l),
        _ => return Err(invalid()),
    };
    let (rh, suffix) = step(right)?;
    let (lh, child) = step(left)?;
    let opened = |holder, receipt| {
        let old = input
            .inductive_predicate_instance(holder)
            .ok_or_else(invalid)?;
        let opening = old.opening.as_ref().ok_or_else(invalid)?;
        let h = cleanup::check_opening(old, opening.id).map_err(Error::Resource)?;
        if old.stale
            || old.memory != *memory
            || old.definition != *d
            || old.opaque_origin.is_some()
            || opening.tail != receipt
            || h.borrowing.is_some()
            || h.storage.is_some()
            || old.arguments.len() != d.body.parameters.len()
        {
            return Err(invalid());
        }
        let b = h.binding.ok_or_else(invalid)?;
        if input.value(b.permission) != Some(&AbstractValue::Permission(h.permission))
            || input.value(b.pointer) != Some(&AbstractValue::Pointer(h.pointer))
        {
            return Err(Error::Resource(PredicateError::MissingAuthority));
        }
        Ok((old, b, h))
    };
    let (a, ab, ah) = opened(left.holder, TailReceipt::Pending)?;
    let (b, bb, bh) = opened(right.holder, TailReceipt::Pending)?;
    let q = input
        .inductive_predicate_instance(suffix)
        .ok_or_else(invalid)?;
    if lh != ab
        || rh != bb
        || a.id == b.id
        || parent(input, q.id, budget)? != Some(right.holder)
        || instance::snapshot(input, d, &left.parameters, budget)? != a.arguments
    {
        return Err(invalid());
    }
    old_edge(b, q, &profile, budget)?;
    let pred = parent(input, b.id, budget)?.ok_or_else(invalid)?;
    let prefix = parent(input, a.id, budget)?;
    let mut reused = None;
    let (middle, detached) = if let Some(x) = insert {
        let (binding, tail) = step(x)?;
        if pred != left.holder || child != x.holder || tail != right.holder {
            return Err(invalid());
        }
        if input.predicates.contains(&x.holder) {
            // Only a completed removal leaves this distinct receipt. Do not
            // follow its obsolete tail, restore authority or reuse witnesses.
            let (old, owner, _) = opened(x.holder, TailReceipt::Reassigned)?;
            if owner != binding || parent(input, old.id, budget)?.is_some() {
                return Err(invalid());
            }
            reused = Some(x.holder);
        }
        old_edge(a, b, &profile, budget)?;
        (binding, None)
    } else {
        let (x, binding, _) = opened(pred, TailReceipt::Pending)?;
        if child != right.holder
            || parent(input, x.id, budget)? != Some(left.holder)
            || x.id == a.id
            || x.id == b.id
        {
            return Err(invalid());
        }
        old_edge(a, x, &profile, budget)?;
        old_edge(x, b, &profile, budget)?;
        (binding, Some(x))
    };
    let args = instance::snapshot(input, d, &right.parameters, budget)?;
    if args.len() != b.arguments.len()
        || args
            .iter()
            .zip(&b.arguments)
            .enumerate()
            .any(|(i, (new, old))| (new != old) != (i == before))
    {
        return Err(invalid());
    }
    // Release exactly the selected reservations on a private candidate. No
    // permission is restored here: every supplied head must already be owned.
    let mut sources = vec![left.holder, right.holder, suffix];
    let mut destinations = vec![left.holder];
    if let Some(holder) = reused {
        sources.push(holder);
    }
    if detached.is_some() {
        sources.push(pred);
        destinations.push(pred);
    }
    super::super::transition::check_holder_frame(&input.predicates, &sources, &destinations)
        .map_err(Error::Resource)?;
    let mut out = input.transition_candidate();
    out.predicates.inductive.remove(&left.holder);
    out.predicates.inductive.remove(&right.holder);
    if let Some(holder) = reused {
        out.predicates.inductive.remove(&holder);
    }
    if detached.is_some() {
        out.predicates.inductive.remove(&pred);
    }
    let mid = check_head(&out, memory, profile.ty, middle).map_err(Error::Resource)?;
    if mid == ah.allocation || mid == bh.allocation || ah.allocation == bh.allocation {
        return Err(invalid());
    }
    let obs = Observations {
        retired_back_link: None,
        state: &out,
        memory,
        shape: &shape,
        head: Some(mid),
    };
    let start = a
        .opening
        .as_ref()
        .and_then(|o| o.source_action)
        .ok_or_else(invalid)?;
    let writes = window(unit, start, first)?;
    let cell = |field| {
        obs.address_cell(field)
            .map_err(|e| Error::Branch(BranchError::Logic(e)))
    };
    let (_, prev, pt) = cell(back)?;
    let (_, next, nt) = cell(profile.field)?;
    check_writes(
        input,
        writes,
        [
            (ah.allocation, next, nt),
            (mid, prev, pt),
            (mid, next, nt),
            (bh.allocation, prev, pt),
        ],
        budget,
    )?;
    if let Some(x) = detached {
        cleared_links(&obs, shape.root, back, profile.field)?;
        record_reassignment(&mut out, pred, x.clone())?;
    }
    for fold in folds {
        out = action::transfer_action_with_budget(&out, memory, d, d.module, fold, budget)?;
    }
    let root = out
        .inductive_predicate_instance(left.holder)
        .ok_or_else(invalid)?
        .id;
    if let Some(p) = prefix {
        // The outer opening still owes the very same segment arguments.
        let outer = out.predicates.inductive.get_mut(&p).ok_or_else(invalid)?;
        if outer.definition != *d || outer.memory != *memory {
            return Err(invalid());
        }
        outer.construction.step_mut().ok_or_else(invalid)?.tail = root;
    }
    let rebuilt = check_decomposition(
        &out,
        DecompositionRequest {
            holder: left.holder,
            instance: root,
            cut: q.id,
            module: d.module,
        },
        budget,
    )?;
    if let Some(extraction::Obligation::Detached(holder, id)) = input.predicates.extraction
        && reused == Some(holder)
    {
        // A checked insertion transfers (rather than frees) this implicit
        // output. Discharge it only after authenticating the fresh A/X/B
        // path to the original suffix and the SAME physical owner in X.
        let prior = input
            .inductive_predicate_instance(holder)
            .ok_or_else(invalid)?;
        let [_, selected, _] = rebuilt.prefix.as_slice() else {
            return Err(invalid());
        };
        if prior.id != id
            || selected.id == id
            || selected.construction.carrier() != prior.construction.carrier()
            || out.predicates.contains(&holder)
            || out.predicates.sealed_inductive.contains_key(&id)
        {
            return Err(invalid());
        }
        out.predicates.extraction = None;
    }
    Ok(out)
}

// Keep the exact live owner and finish binding, but invalidate the old
// opening, witness and child. The new receipt cannot refold a step.
pub(super) fn record_reassignment(
    out: &mut ResourceState,
    holder: PredicateHolder,
    mut receipt: InductiveInstance,
) -> Result<(), Error> {
    if out.predicates.contains(&holder) || receipt.folded {
        return Err(invalid());
    }
    receipt.id = out.fresh_inductive_id()?;
    receipt.opening = Some(cleanup::Opening {
        id: InductiveOpeningId(out.fresh_inductive_id()?.0),
        source_action: None,
        tail: TailReceipt::Reassigned,
    });
    receipt.witnesses.clear();
    out.predicates.inductive.insert(holder, receipt);
    Ok(())
}

fn window<'a>(
    unit: &'a crate::VirUnit,
    start: u32,
    first: &crate::VirPredicateAction,
) -> Result<&'a [crate::SpannedVirInstruction], Error> {
    let old = unit
        .specs
        .predicate_actions()
        .get(start as usize)
        .ok_or_else(invalid)?;
    let end = first.location;
    if old.id != start
        || old.predicate != first.predicate
        || old.location.function() != end.function()
        || old.location.block() != end.block()
    {
        return Err(invalid());
    }
    let boundary = |loc| match loc {
        crate::VirLocation::BlockEntry { .. } => Ok(0),
        crate::VirLocation::Instruction { ordinal, .. } => usize::try_from(ordinal)
            .ok()
            .and_then(|i| i.checked_add(1))
            .ok_or_else(invalid),
        _ => Err(invalid()),
    };
    let range = boundary(old.location)?..boundary(end)?;
    unit.runtime
        .functions
        .iter()
        .find(|f| f.id == end.function())
        .and_then(|f| f.blocks.iter().find(|b| Some(b.id) == end.block()))
        .and_then(|b| b.instructions.get(range))
        .ok_or_else(invalid)
}

fn check_writes(
    state: &ResourceState,
    writes: &[crate::SpannedVirInstruction],
    mut expected: [(AbstractAllocationId, ByteRange, VirMemoryAccess); 4],
    budget: &mut LogicBudget,
) -> Result<(), Error> {
    use crate::VirInstruction as I;
    charge(budget, writes.len())?;
    let mut remaining = expected.len();
    for inst in writes {
        match inst.instruction {
            I::Write {
                pointer, access, ..
            }
            | I::Store {
                pointer, access, ..
            } => {
                let Some(AbstractValue::Pointer(p)) = state.value(pointer) else {
                    return Err(invalid());
                };
                let i = expected[..remaining]
                    .iter()
                    .position(|(id, range, ty)| {
                        p.provenance() == AbstractProvenance::Known(*id)
                            && p.offset_bytes().exact_value() == Some(range.start())
                            && access == *ty
                    })
                    .ok_or_else(invalid)?;
                remaining -= 1;
                expected.swap(i, remaining);
            }
            I::FieldAddress { .. }
            | I::Load { .. }
            | I::PointerCompare { .. }
            | I::Check { .. }
            | I::Constant { .. }
            | I::RawAddress { .. }
            | I::Compare { .. } => {}
            _ => return Err(invalid()),
        }
    }
    if remaining == 0 {
        Ok(())
    } else {
        Err(invalid())
    }
}

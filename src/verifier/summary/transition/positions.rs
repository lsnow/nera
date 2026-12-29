//! Relate the two ends of each actual frozen path. Payload order, storage
//! authority and the partition of closed children are distinct obligations.
use super::*;
use crate::verifier::{
    AbstractPointer, AbstractProvenance, AbstractValue, MovePathState, ResourceState,
    TypedResourcePayload,
};
use crate::{
    FunctionVerification, VirFunction,
    predicate_logic::{LogicBudget, delivery::slots::Move},
};

fn allocation(p: AbstractPointer) -> Option<crate::verifier::AbstractAllocationId> {
    let AbstractProvenance::Known(id) = p.provenance() else {
        return None;
    };
    (p.offset_bytes().exact_value() == Some(0)).then_some(id)
}

// Read only the incidences *of* an established constructor. An absent cell
// does not prove Base. No token is ever obtained from this observation.
fn incidences(
    state: &ResourceState,
    roots: [AbstractPointer; 2],
    proof: &GraftSummary,
) -> Option<BTreeMap<usize, crate::verifier::AbstractAllocationId>> {
    let mut children = BTreeMap::new();
    for (i, root) in roots.into_iter().enumerate() {
        let (range, access) = proof.cells[i];
        let child = state
            .allocation(allocation(root)?)?
            .address_content(range, access)?;
        if !child.is_exact_null() {
            let id = allocation(child)?;
            let (range, access) = proof.cells[2];
            if roots.iter().any(|p| allocation(*p) == Some(id))
                || state.allocation(id)?.address_content(range, access)? != root
            {
                return None;
            }
            children.insert(i, id);
        }
    }
    Some(children)
}

pub(crate) fn positions_abi(
    verified: &FunctionVerification,
    function: &VirFunction,
    abi: &VirAbiSignature,
    budget: &mut LogicBudget,
) -> Option<Vec<Move<usize>>> {
    let cfg = verified.cfg();
    let body = verified.summary();
    let proof = body.graft.as_ref()?;
    let entries = cfg.block(function.entry)?.entry_conditional_state().cases();
    let params = &function
        .blocks
        .iter()
        .find(|b| b.id == function.entry)?
        .parameters;
    budget.charge(1 + entries.len() + params.len()).ok()?;
    let (inputs, outcomes) = project(body, abi, cfg.returns()).ok()?;
    if inputs.len() != 3 || entries.len() != outcomes.len() {
        return None;
    }
    let formal = |role| {
        inputs
            .iter()
            .find_map(|(name, r)| (*r == role).then_some(*name))
    };
    let buffer = formal(Role::ResultStorage(0))?;
    let owners = [formal(Role::Owner(0))?, formal(Role::Owner(1))?];
    let mut movements = vec![];
    for o in outcomes {
        let Partition::Positions {
            occupied,
            positions,
            ..
        } = o.partition
        else {
            return None;
        };
        let entry = entries.get(o.world.return_evidence)?;
        let exit = o.exit.observation_state();
        let block = cfg.block(o.exit.block())?;
        budget
            .charge(1 + o.destinations.len() + entry.allocations().len() + exit.allocations().len())
            .ok()?;
        if block
            .exit_conditional_state()
            .cases()
            .get(o.exit.case_ordinal())
            != Some(exit)
            || o.destinations.len() != inputs.len()
            || !matches!(
                o.destinations.get(buffer),
                Some(Destination::Storage { permission: 0 })
            )
        {
            return None;
        }
        let binding = |slots: &[u32]| {
            let &[p, q] = slots else { return None };
            let AbstractValue::Pointer(pointer) = *entry.value(params.get(p as usize)?.id)? else {
                return None;
            };
            let AbstractValue::Permission(permission) = *entry.value(params.get(q as usize)?.id)?
            else {
                return None;
            };
            (permission.provenance() == pointer.provenance()).then_some((pointer, permission))
        };
        let (out, token) = binding(abi.results().first()?.parameter_slots())?;
        let storage = exit.allocation(allocation(out)?)?;
        if o.exit.values() != [AbstractValue::Permission(token)] {
            return None;
        }
        let mut roots = [AbstractPointer::null(); 2];
        for (i, name) in owners.into_iter().enumerate() {
            let (p, q) = binding(abi.parameters().get(i)?.parameter_slots())?;
            let key = proof.keys[i];
            if o.destinations.get(name) != Some(&Destination::Stored { buffer, key })
                || storage.resource_payload(key)
                    != MovePathState::available(TypedResourcePayload::new(p, q))
            {
                return None;
            }
            roots[i] = p;
        }
        let input = incidences(entry, roots, proof)?;
        let output = incidences(exit, roots, proof)?;
        if occupied != [0, 1].map(|i| input.contains_key(&i)) {
            return None;
        }
        let index = |position: Position<'_>| {
            (0..2).find(|&i| position.root == owners[i] && position.field == positions[i])
        };
        let change = match o.relocation {
            None => None,
            Some((a, b)) => Some(Move {
                from: index(a)?,
                to: index(b)?,
            }),
        };
        if Move::substitute(change.as_slice(), input)? != output {
            return None;
        }
        movements.extend(change);
    }
    Some(movements)
}

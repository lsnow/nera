//! Re-instantiate the issued products on real SSA and allocation identities.
//! The mandatory declared-CFG proof independently re-executed each instruction,
//! including summary substitution and private stores, before this comparison.
use super::*;
use crate::{
    AbstractAllocationId as Id, AbstractBool, AbstractProvenance, AbstractValue as V,
    ResourceState, VirInstruction as I, VirTerminator as T, VirValueId,
    session::protocol::relation::{
        self,
        product::{Product, Value},
    },
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    Object(Id),
    Word(VirValueId),
}
fn object(state: &ResourceState, x: VirValueId) -> Option<Place> {
    let V::Pointer(ptr) = state.value(x)? else {
        return None;
    };
    let AbstractProvenance::Known(id) = ptr.provenance() else {
        return None;
    };
    (ptr.offset_bytes().exact_value() == Some(0)).then_some(Place::Object(id))
}

fn operands(
    route: &Route<'_>,
    after: &ResourceState,
    r: &protocol::Relation,
) -> Option<(Vec<Value<Place>>, Place)> {
    let abi = route.target.abi.as_ref()?;
    let [result] = abi.results() else { return None };
    if abi.parameters().len() != r.signature.parameters.len()
        || !result.parameter_slots().is_empty()
    {
        return None;
    }
    let mut args = vec![];
    let mut participating = BTreeSet::new();
    for (a, t) in abi.parameters().iter().zip(&r.signature.parameters) {
        let x = *route
            .arguments
            .get(*a.parameter_slots().first()? as usize)?;
        let v = match (
            t,
            a.interface().transfer,
            a.parameter_slots(),
            a.result_slots(),
        ) {
            (Ty::Bool, Transfer::Copy, [_], []) => Value::Bool(match route.before.value(x)? {
                V::Bool(AbstractBool::True) => true,
                V::Bool(AbstractBool::False) => false,
                _ => return None,
            }),
            (Ty::Integer(_), Transfer::Copy, [_], []) => Value::Place(Place::Word(x)),
            (Ty::Own(_), Transfer::Move, [_, _], [])
            | (Ty::Reference { .. }, Transfer::BorrowMutable, [_, _], [_])
                if matches!(a.value(), VirAbiValue::Pointer { .. }) =>
            {
                let id = object(route.before, x)?;
                participating.insert(id);
                Value::Place(id)
            }
            _ => return None,
        };
        args.push(v);
    }
    for (&id, allocation) in route.before.allocations() {
        if !participating.contains(&Place::Object(id)) && after.allocation(id) != Some(allocation) {
            return None;
        }
    }
    let x = route
        .results
        .get(*result.result_slots().first()? as usize)?
        .id;
    let out = match (
        &r.signature.result,
        result.interface().transfer,
        result.result_slots(),
    ) {
        (Ty::Own(_), Transfer::Move, [_, _])
            if matches!(result.value(), VirAbiValue::Pointer { .. }) =>
        {
            object(after, x)?
        }
        (Ty::Integer(_), Transfer::Copy, [_]) => Place::Word(x),
        _ => return None,
    };
    Some((args, out))
}

pub(super) fn check(
    link: &LinkedApplication<'_>,
    caller: protocol::Report,
    b: &mut LogicBudget,
    start: usize,
) -> Result<LinkedReport, F> {
    let [provider] = link.providers.as_slice() else {
        return Err(F::Unsupported);
    };
    if !link.relays.is_empty()
        || !caller.operations.is_empty()
        || caller.calls != caller.applications.len()
    {
        return Err(F::Unsupported);
    }
    let view = provider.root();
    let unit = link
        .validated_unit()
        .resolve()
        .map_err(|_| F::Application)?;
    let proof = link.preview.verification().ok_or(F::Application)?;
    let declared = proof.local_protocol().ok_or(F::Application)?;
    let actual = relation::project_relations(unit.as_unit(), view.summary(), proof.functions(), b)?;
    if &actual != view.relations() {
        return Err(F::Application);
    }
    for (k, r) in &caller.relations {
        if actual.get(k) != Some(r) {
            return Err(F::Disagreement(Box::new(k.clone())));
        }
    }
    let rt = unit.runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.id == rt.entry)
        .ok_or(F::Application)?;
    let body = proof.functions().get(&f.id).ok_or(F::Application)?;
    let boundary =
        crate::verifier::summary::audit::CallBoundary::new(&unit).ok_or(F::Application)?;
    let blocks = f
        .blocks
        .iter()
        .map(|bb| (bb.id, bb))
        .collect::<BTreeMap<_, _>>();
    let sites = crate::verifier::assign_instruction_sites(&blocks).map_err(|_| F::Application)?;
    let entry = blocks[&f.entry];
    let mut order = vec![(None, f.entry)];
    if let T::Branch {
        then_target,
        else_target,
        ..
    } = &entry.terminator.terminator
    {
        order.extend([(Some(0), then_target.block), (Some(1), else_target.block)]);
    }
    if order.len() != blocks.len()
        || order
            .iter()
            .map(|(_, id)| id)
            .collect::<BTreeSet<_>>()
            .len()
            != blocks.len()
    {
        return Err(F::Application);
    }
    let mut pending = route::Pending::default();
    let mut prefix = Product::empty();
    let mut count = 0;
    let mut unreachable = 0;
    for (arm, id) in order {
        let block = blocks[&id];
        let cfg = body.cfg().block(id).ok_or(F::Application)?;
        let incoming = cfg.entry_conditional_state();
        let reachable = incoming.is_reachable();
        // Losing the scalar guard on a live successor does not remove its
        // obligation. Only a re-executed, excluded arm may skip its calls.
        if incoming.cases().len() > 1
            || incoming.precision_losses().iter().any(|loss| {
                !reachable
                    || arm.is_none()
                    || *loss != crate::GuardedStatePrecisionLoss::GuardProjection
            })
        {
            return Err(F::Application);
        }
        if !reachable
            && !declared
                .unreachable_arms()
                .iter()
                .any(|e| e.block == f.entry && e.case == 0 && Some(usize::from(e.arm)) == arm)
        {
            return Err(F::Application);
        }
        protocol::spend(b, 1 + prefix.len() + block.instructions.len())?;
        let mut live = prefix.clone();
        if let Some(arm) = arm.filter(|_| reachable) {
            let edge = declared
                .edges()
                .iter()
                .find(|e| {
                    e.to == (id, 0)
                        && e.from.block == f.entry
                        && e.from.case == 0
                        && usize::from(e.from.arm) == arm
                })
                .ok_or(F::Application)?;
            let word = |x| Place::Word(VirValueId::new(x));
            live.rename(
                &edge
                    .moves
                    .iter()
                    .map(|(x, y)| (word(x.0), word(y.0)))
                    .collect::<Vec<_>>(),
            )
            .ok_or(F::Application)?;
        }
        for (i, instruction) in block.instructions.iter().enumerate() {
            let before = if i == 0 || !reachable {
                incoming
            } else {
                cfg.instruction_conditional_states()
                    .get(i - 1)
                    .ok_or(F::Application)?
            };
            if before.cases().len() != incoming.cases().len() {
                return Err(F::Application);
            }
            if let I::Free { pointer, .. } = instruction.instruction
                && reachable
            {
                live.release(&object(&before.cases()[0], pointer).ok_or(F::Application)?)
                    .ok_or(F::Application)?;
            }
            let I::Call {
                target,
                arguments,
                results,
            } = &instruction.instruction
            else {
                continue;
            };
            let ordinal = count;
            count += 1;
            let expected = caller.applications.get(ordinal).ok_or(F::Application)?;
            let key = &expected.target;
            let Key::Named { module, name } = key else {
                return Err(F::Unsupported);
            };
            let r = caller.relations.get(key).ok_or(F::Application)?;
            let callee = rt.call_target_id(target).ok_or(F::Application)?;
            if expected.arm != arm
                || target.symbol != format!("{}::{name}", module.path.join("::"))
                || target.abi.as_ref() != rt.abis.function(callee).map(|a| &a.signature)
            {
                return Err(F::Abi(Box::new(key.clone())));
            }
            if !reachable {
                unreachable += 1;
                continue;
            }
            let site = VirLocation::Instruction {
                function: f.id,
                block: id,
                ordinal: i as u64,
            };
            let route = Route {
                key,
                site,
                case: 0,
                instance: sites[&(id, i)],
                before: &before.cases()[0],
                target,
                arguments,
                results,
            };
            let [after] = cfg
                .instruction_conditional_states()
                .get(i)
                .ok_or(F::Application)?
                .cases()
            else {
                return Err(route.failure(None));
            };
            protocol::spend(b, r.cost() + live.len() + route.before.allocations().len())?;
            let (args, out) = operands(&route, after, r).ok_or_else(|| route.failure(None))?;
            if live.apply(r, &args, out, ordinal, arm).as_ref() != Some(expected) {
                return Err(route.failure(None));
            }
            pending.insert(route)?;
        }
        match block.terminator.terminator {
            T::Branch { .. } if arm.is_none() => prefix = live,
            T::Return { .. } if !reachable || live.len() == 0 => (),
            _ => return Err(F::Application),
        }
    }
    for call in &body.summary().call_uses {
        let route = pending.take(call)?;
        let id = rt.call_target_id(route.target).ok_or(F::Application)?;
        let summary = proof.functions()[&id].summary();
        protocol::spend(b, 1 + call.observation.worlds.len())?;
        route.check(call, route.key, summary, &boundary)?;
    }
    pending.finish()?;
    if count != caller.calls {
        return Err(F::Application);
    }
    protocol::spend(b, 1)?;
    Ok(LinkedReport {
        caller,
        conservation: BTreeMap::new(),
        sites: count,
        unreachable,
        observations: body.summary().call_uses.len(),
        logic_steps: start - b.remaining(),
    })
}

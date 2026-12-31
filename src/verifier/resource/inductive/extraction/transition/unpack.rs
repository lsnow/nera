//! Replay the checked carrier moves, discriminator and block forwarding
//! while the owner is suspended. Only the first elimination opens it.
use super::super::super::step::HeadCarrier;
use super::*;
use crate::{SpannedVirInstruction, VirBlockTarget};

pub(super) fn execute(
    input: &ResourceState,
    memory: &VirMemorySchema,
    code: &[SpannedVirInstruction],
) -> Result<ResourceState, Error> {
    let run =
        crate::verifier::transfer::transfer_instruction_sequence_with_memory(input, code, memory)
            .map_err(|_| Error::Profile)?;
    if !run.all_obligations_proven() || !run.state().path_condition().is_reachable() {
        return Err(Error::Profile);
    }
    Ok(run.state().clone())
}

/// The actual edge, not just the destination block or its projected values.
/// The carrier is a source SSA coordinate, never an available permission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) struct Forward {
    site: VirLocation,
    branch: Option<(VirValueId, bool)>,
    target: VirBlockTarget,
    parameters: Vec<VirValue>,
    carrier: VirValueId,
}

impl Forward {
    pub(in crate::verifier::resource::inductive::extraction) fn matches(
        &self,
        site: VirLocation,
        branch: Option<(VirValueId, bool)>,
        target: &VirBlockTarget,
        block: &VirBasicBlock,
    ) -> bool {
        self.site == site
            && self.branch == branch
            && self.target == *target
            && target.block == block.id
            && self.parameters == block.parameters
    }

    // Check the projection made by the ordinary CFG, including any framed
    // permissions. Verification-only scalar anchors cannot carry an owner.
    pub(in crate::verifier::resource::inductive::extraction) fn transported(
        &self,
        before: &ResourceState,
        after: &ResourceState,
        renames: &[(VirValueId, VirValueId)],
        reservation: &Reservation,
    ) -> Option<()> {
        if let Some((condition, truth)) = self.branch {
            let answer = if truth {
                AbstractBool::True
            } else {
                AbstractBool::False
            };
            if before.value(condition)? != &AbstractValue::Bool(answer) {
                return None;
            }
        }
        if reservation.live(before)? != self.carrier || after.values().len() != renames.len() {
            return None;
        }
        let (args, anchors) = renames.split_at_checked(self.parameters.len())?;
        if !args.iter().copied().eq(self
            .target
            .arguments
            .iter()
            .copied()
            .zip(self.parameters.iter().map(|p| p.id)))
            || anchors.iter().any(|&(a, b)| {
                a != b
                    || !matches!(
                        before.value(a),
                        Some(AbstractValue::Bool(_) | AbstractValue::U64(_))
                    )
            })
        {
            return None;
        }
        linear(before, args).ok()?;
        let remapper = ExpressionRemapper::new(before, renames);
        let live = reservation.live(after)?;
        if !args.contains(&(self.carrier, live)) {
            return None;
        }
        for &(source, dest) in renames {
            if after.value(dest)? != &remapper.value(*before.value(source)?) {
                return None;
            }
        }
        Some(())
    }
}

fn project(
    state: &ResourceState,
    target: &VirBlockTarget,
    block: &VirBasicBlock,
) -> Result<ResourceState, Error> {
    if target.block != block.id || target.arguments.len() != block.parameters.len() {
        return Err(Error::Profile);
    }
    let renames: Vec<_> = target
        .arguments
        .iter()
        .copied()
        .zip(block.parameters.iter().map(|p| p.id))
        .collect();
    linear(state, &renames)?;
    state.project_cfg_case(&renames).map_err(|_| Error::Profile)
}

fn linear(state: &ResourceState, renames: &[(VirValueId, VirValueId)]) -> Result<(), Error> {
    // A frame token, even when unrelated to this result, may neither vanish
    // nor be passed twice. No SSA fallback for a missing edge argument.
    let mut permissions = BTreeSet::new();
    for &(id, _) in renames {
        if matches!(
            state.value(id).ok_or(Error::Profile)?,
            AbstractValue::Permission(_)
        ) && !permissions.insert(id)
        {
            return Err(Error::Profile);
        }
    }
    for (id, value) in state.values() {
        if let AbstractValue::Permission(p) = value
            && p.availability() != PermissionAvailability::Consumed
            && !permissions.contains(id)
        {
            return Err(Error::Profile);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transfer<'a>(
    mut state: ResourceState,
    memory: &VirMemorySchema,
    call: &VirBasicBlock,
    index: usize,
    mut target: &'a VirBlockTarget,
    blocks: &BTreeMap<VirBlockId, &'a VirBasicBlock>,
    answer: PredicateBinding,
    sites: &OutputSites,
    result: &HeadCarrier,
    head: &HeadCarrier,
    budget: &mut LogicBudget,
) -> Result<(ResourceState, ResourceState, Elimination), Error> {
    let T::Branch {
        condition,
        then_target,
        ..
    } = &call.terminator.terminator
    else {
        return Err(Error::Profile);
    };
    let removed = sites.removed.is_some();
    if current_address_equality(&state, result.pointer, head.pointer) != Some(!removed) {
        return Err(Error::Profile);
    }
    state
        .define_value(answer.pointer, AbstractValue::Pointer(result.pointer))
        .map_err(|_| Error::Profile)?;
    state
        .define_value(
            answer.permission,
            AbstractValue::Permission(result.permission),
        )
        .map_err(|_| Error::Profile)?;
    let suspended = state.clone();
    let VirLocation::Instruction { block, ordinal, .. } = sites.location else {
        return Err(Error::Profile);
    };
    let end = blocks.get(&block).ok_or(Error::Profile)?;
    let mut elimination = Elimination::bind(
        sites,
        end.instructions
            .get(ordinal as usize)
            .ok_or(Error::Profile)?,
    );
    state = elimination.replay_prefix(&state, memory, call, index + 1..call.instructions.len())?;
    // discriminate() checked the exact Compare and orientation. Separation
    // of two whole live objects supplies the negative answer on a hit.
    if !state.narrow_bool_value(*condition, target == then_target) {
        return Err(Error::Profile);
    }
    let mut from = call.id;
    let mut branch = Some((*condition, target == then_target));
    loop {
        charge(budget, 1 + target.arguments.len() + state.values().len())?;
        let b = *blocks.get(&target.block).ok_or(Error::Profile)?;
        let token = AbstractValue::Permission(result.permission);
        let mut carriers = target
            .arguments
            .iter()
            .filter(|&&id| state.value(id) == Some(&token));
        let carrier = *carriers.next().ok_or(Error::Profile)?;
        if carriers.next().is_some() {
            return Err(Error::Profile);
        }
        state = project(&state, target, b)?;
        elimination.forward(Forward {
            site: VirLocation::Terminator {
                function: sites.location.function(),
                block: from,
            },
            branch: branch.take(),
            target: target.clone(),
            parameters: b.parameters.clone(),
            carrier,
        });
        if b.id == block {
            state = elimination.replay_prefix(&state, memory, b, 0..ordinal as usize)?;
            break;
        }
        state = elimination.replay_prefix(&state, memory, b, 0..b.instructions.len())?;
        let T::Jump { target: next } = &b.terminator.terminator else {
            return Err(Error::Profile);
        };
        from = b.id;
        target = next;
    }
    let state = elimination
        .apply(state, memory, head, result)
        .ok_or(Error::Instruction(sites.location))?;
    Ok((suspended, state, elimination))
}

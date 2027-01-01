//! Replay the checked carrier moves, discriminator and block forwarding
//! while the owner is suspended. Only the first elimination opens it.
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
    pub(super) fn arguments(&self) -> Option<BlockArguments<'_>> {
        BlockArguments::new(&self.target.arguments, &self.parameters)
    }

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

    pub(in crate::verifier::resource::inductive::extraction) fn transported(
        &self,
        before: &ResourceState,
        after: &ResourceState,
        renames: &[(VirValueId, VirValueId)],
        reservation: &Reservation,
        frame: &PredicateLedger,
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
        let edge = self.arguments()?;
        edge.check(before, after, renames)?;
        frame::check_bindings(before, after, frame, &edge.coordinates)?;
        (reservation.live(before)? == self.carrier
            && reservation.live(after)? == edge.coordinates.unique(self.carrier)?)
        .then_some(())
    }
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
    reservation: &Reservation,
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
    let (head, result) = reservation.carriers().ok_or(Error::Profile)?;
    let removed = reservation.envelope().ok_or(Error::Profile)?.is_some();
    if removed != sites.removed.is_some()
        || current_address_equality(&state, result.pointer, head.pointer) != Some(!removed)
    {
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
    let mut binding;
    (state, binding) = elimination.replay_prefix(
        &state,
        memory,
        call,
        index + 1..call.instructions.len(),
        answer,
    )?;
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
        let edge = BlockArguments::to(target, b).ok_or(Error::Profile)?;
        // Follow the definition from the result through actual moves and
        // arguments. Equality with the token checks it, never selects it.
        let carrier = binding.permission;
        if reservation.live(&state) != Some(carrier)
            || state.value(binding.pointer) != Some(&AbstractValue::Pointer(result.pointer))
        {
            return Err(Error::Profile);
        }
        binding = edge.coordinates.binding(binding).ok_or(Error::Profile)?;
        let after = edge.project(&state).ok_or(Error::Profile)?;
        frame::check_bindings(&state, &after, &state.predicates, &edge.coordinates)
            .ok_or(Error::Profile)?;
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
        let stop = if b.id == block {
            ordinal as usize
        } else {
            b.instructions.len()
        };
        (state, binding) = elimination.replay_prefix(&after, memory, b, 0..stop, binding)?;
        if b.id == block {
            break;
        }
        let T::Jump { target: next } = &b.terminator.terminator else {
            return Err(Error::Profile);
        };
        from = b.id;
        target = next;
    }
    if elimination.input(reservation) != Some(binding) {
        return Err(Error::Instruction(sites.location));
    }
    let state = elimination
        .apply(state, reservation)
        .ok_or(Error::Instruction(sites.location))?;
    Ok((suspended, state, elimination))
}

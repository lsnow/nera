use super::*;
use crate::{VirBasicBlock, VirTerminator};
use FactChange as C;
use FactState as S;
use std::collections::BTreeMap;

fn uncertain(state: S) -> bool {
    matches!(
        state,
        S::Divergent
            | S::Permission(PermissionAvailability::MaybeConsumed, _)
            | S::Loan(LoanActivity::MaybeActive)
            | S::Allocation(LivenessState::MaybeLive, _)
            | S::Allocation(_, OwnershipState::MaybeOwned)
    )
}
pub(super) fn change(before: S, after: S, operand: bool) -> Option<C> {
    if before == after {
        return operand.then_some(C::Used);
    }
    if uncertain(before) || uncertain(after) {
        return Some(C::Uncertain);
    }
    Some(match (before, after) {
        (_, S::Unobserved) => C::Lost,
        (
            S::Permission(PermissionAvailability::Available, _),
            S::Permission(PermissionAvailability::Consumed, _),
        ) => C::Consumed,
        (S::Loan(LoanActivity::Active), S::Loan(LoanActivity::Suspended)) => C::Suspended,
        (S::Loan(LoanActivity::Suspended), S::Loan(LoanActivity::Active)) => C::Restored,
        (S::Loan(LoanActivity::Active | LoanActivity::Suspended), S::Loan(LoanActivity::Ended)) => {
            C::LoanEnded
        }
        (S::Allocation(LivenessState::Live, _), S::Allocation(LivenessState::Dead, _)) => {
            C::Released
        }
        (
            S::Unobserved,
            S::Loan(LoanActivity::Ended)
            | S::Permission(PermissionAvailability::Consumed, _)
            | S::Allocation(LivenessState::Dead, _),
        ) => C::Uncertain,
        (S::Unobserved, _) => C::Established,
        _ => C::Changed,
    })
}

impl VerificationPreview {
    /// Inspect already recorded snapshots, without invoking the verifier. None
    /// means no completed body. An empty trace means no retained observation.
    pub fn fact_trace(&self, function: VirFunctionId, key: FactKey) -> Option<FactTrace> {
        let unit = self.validated_unit()?.as_unit();
        let body = unit.runtime.functions.iter().find(|f| f.id == function)?;
        let verified = self.verification()?.functions().get(&function)?;
        let cfg = verified.cfg();
        let mut trace = FactTrace {
            function,
            key,
            events: vec![],
            truncated: false,
        };
        let blocks: BTreeMap<_, _> = body.blocks.iter().map(|b| (b.id, b)).collect();
        for block in &body.blocks {
            let Some(states) = cfg.block(block.id) else {
                continue;
            };
            let start = trace.events.len();
            let id = block.id;
            let mut record = |location, change, before, after, operand| {
                if trace.events.len() >= 128 {
                    trace.truncated = true;
                    return false;
                }
                trace.events.push(FactEvent {
                    location,
                    origin: unit.source_map.origin_at(location).map(|o| o.id),
                    position: unit.source_map.source_span(location),
                    change,
                    before,
                    after,
                    loop_block: states.is_loop_block(),
                    operand,
                    last_operand_in_block: false,
                });
                true
            };
            let mut previous = states.entry_conditional_state();
            let mut before = key.snapshot(previous);
            if before != S::Unobserved {
                let at = if id == body.entry {
                    VirLocation::FunctionEntry { function }
                } else {
                    VirLocation::BlockEntry {
                        function,
                        block: id,
                    }
                };
                if !record(at, C::Entry, S::Unobserved, before, false) {
                    break;
                }
            }
            let snapshots = states.instruction_conditional_states();
            if snapshots.len() != block.instructions.len() {
                trace.truncated = true;
                break;
            }
            for (ordinal, (instruction, state)) in
                block.instructions.iter().zip(snapshots).enumerate()
            {
                let mut operand = false;
                instruction
                    .instruction
                    .visit_operands(|v| operand |= key.is_operand(v, previous));
                let after = key.snapshot(state);
                let at = VirLocation::Instruction {
                    function,
                    block: id,
                    ordinal: ordinal as u64,
                };
                if let Some(kind) = change(before, after, operand)
                    && !record(at, kind, before, after, operand)
                {
                    return Some(trace);
                }
                if let FactKey::Value(id) = key {
                    let mut defines = false;
                    instruction
                        .instruction
                        .visit_results(|result| defines |= result.id == id);
                    if defines {
                        if matches!(instruction.instruction, crate::VirInstruction::Call { .. }) {
                            for (observation, call) in
                                verified.summary().call_uses.iter().enumerate()
                            {
                                let evidence = &call.observation;
                                if evidence.finding.is_some_and(|f| {
                                    f.site() == crate::VerifierFindingSite::Runtime(at)
                                }) && !record(
                                    at,
                                    C::CallResult {
                                        observation,
                                        case: evidence.case_ordinal,
                                        outcome: call.outcome,
                                        mapping_loss: evidence.mapping_loss,
                                    },
                                    S::Unobserved,
                                    S::Unobserved,
                                    false,
                                ) {
                                    return Some(trace);
                                }
                            }
                        }
                        let mut complete = true;
                        instruction.instruction.visit_operands(|v| {
                            complete = complete
                                && record(
                                    at,
                                    C::InputCandidate(v),
                                    S::Unobserved,
                                    S::Unobserved,
                                    false,
                                );
                        });
                        if !complete {
                            return Some(trace);
                        }
                    }
                }
                before = after;
                previous = state;
            }
            let term = &block.terminator.terminator;
            let at = VirLocation::Terminator {
                function,
                block: id,
            };
            let mut operand = false;
            term.visit_operands(|v| operand |= key.is_operand(v, previous));
            if operand && !record(at, C::Used, before, before, true) {
                break;
            }
            if let FactKey::Value(value) = key {
                // Edges are structural candidates, never snapshots of the
                // destination. No fixed point or path is reconstructed here.
                if !forward(&blocks, term, value, |edge| {
                    record(at, edge, S::Unobserved, S::Unobserved, false)
                }) {
                    break;
                }
            }
            if let Some(last) = trace.events[start..].iter_mut().rev().find(|e| e.operand) {
                last.last_operand_in_block = true;
            }
        }
        Some(trace)
    }
}

impl FactKey {
    fn is_operand(self, v: VirValueId, state: &ConditionalResourceState) -> bool {
        match self {
            Self::Value(id) => v == id,
            Self::Loan(id) => {
                !state.cases().is_empty()
                    && state
                        .cases()
                        .iter()
                        .all(|c| c.loan(id).is_some_and(|l| l.has_value_authority(v)))
            }
            // Only observe a previously recorded allocation identity. This
            // is not an access check and does not imply permission or liveness.
            Self::Allocation(id) => {
                !state.cases().is_empty()
                    && state.cases().iter().all(|c| {
                        let provenance = match c.value(v) {
                            Some(AbstractValue::Pointer(p)) => p.provenance(),
                            Some(AbstractValue::Permission(p)) => p.provenance(),
                            _ => return false,
                        };
                        provenance == crate::AbstractProvenance::Known(id)
                    })
            }
            Self::Guard(_) => false,
        }
    }
}

fn forward(
    blocks: &BTreeMap<VirBlockId, &VirBasicBlock>,
    term: &VirTerminator,
    value: VirValueId,
    mut push: impl FnMut(C) -> bool,
) -> bool {
    let targets = match term {
        VirTerminator::Jump { target } => [Some(target), None],
        VirTerminator::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        VirTerminator::Return { .. } => return true,
    };
    for (edge, target) in targets.into_iter().flatten().enumerate() {
        let dest = blocks[&target.block];
        let condition = if let VirTerminator::Branch { condition, .. } = term {
            Some((*condition, edge == 0))
        } else {
            None
        };
        for (&argument, param) in target.arguments.iter().zip(&dest.parameters) {
            if (argument == value || param.id == value)
                && !push(C::ForwardCandidate {
                    edge: edge as u8,
                    condition,
                    target: target.block,
                    argument,
                    parameter: param.id,
                })
            {
                return false;
            }
        }
    }
    true
}

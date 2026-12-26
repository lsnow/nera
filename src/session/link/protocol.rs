//! Direct application link comparison. Never accept a detached relation or
//! instantiate a callee from diagnostic substitutions. Replay the real link
//! and its original, independently proved caller before inspecting the ABI.
use super::*;
use crate::{
    InterfaceDeclarationIdentity as Key, InterfaceFunction, InterfaceType as Ty,
    VerifierFindingSite, VirAbiSignature, VirAbiValue, VirInterfaceTransfer as Transfer,
    VirLocation,
    predicate_logic::LogicBudget,
    session::protocol::{self, Buffer, Failure as F, LinkedReport, Operation, Resource},
    verifier::summary::{CallSummaryOutcome, SummaryState},
};

impl LinkedApplication<'_> {
    /// Optional cross-check, currently for direct applications (no relays).
    /// The extra budget limits protocol work, never the original verifier.
    pub fn replay_protocols(
        &self,
        session: &CompilerSession,
        budget: &mut LogicBudget,
    ) -> Result<LinkedReport, F> {
        if !self.relays.is_empty() {
            return Err(F::Unsupported);
        }
        let start = budget.remaining();
        protocol::spend(budget, 1)?;
        self.replay(session).map_err(|e| F::Link(Box::new(e)))?;
        let caller = self.app.replay_protocols(budget)?;
        let plan = Plan::new(self.app, &[], &self.providers).map_err(|e| F::Link(Box::new(e)))?;
        let resolved = self
            .validated_unit()
            .resolve()
            .map_err(|_| F::Application)?;
        let runtime = resolved.runtime();
        let proof = self.preview.verification().ok_or(F::Application)?;
        let functions = proof.functions();
        let mut bindings = BTreeMap::new();
        for (key, expected) in &caller.operations {
            let Key::Named { module, name } = key else {
                return Err(F::Unsupported);
            };
            let path = module.path.join("::");
            let view = plan.views.get(&path).ok_or(F::Application)?;
            let signature = view
                .summary()
                .module()
                .functions
                .iter()
                .find(|f| &f.identity == key)
                .ok_or(F::Application)?;
            // Re-project the selected issuance, not the caller's old copy.
            let actual = protocol::project(
                view.summary(),
                signature,
                view.exits.get(key).copied(),
                view.effects().get(key).ok_or(F::Application)?,
                budget,
            )?;
            if &actual != expected {
                return Err(F::Disagreement(Box::new(key.clone())));
            }
            let symbol = format!("{path}::{name}");
            let target = runtime
                .functions
                .iter()
                .find(|f| f.name == symbol)
                .ok_or(F::Application)?;
            let abi = &runtime
                .abis
                .function(target.id)
                .ok_or(F::Application)?
                .signature;
            if !matches_abi(signature, &actual, abi) {
                return Err(F::Abi(Box::new(key.clone())));
            }
            let summary = functions.get(&target.id).ok_or(F::Application)?.summary();
            if summary.state != SummaryState::Closed || !summary.audit_complete {
                return Err(F::Application);
            }
            bindings.insert(symbol, (key, target.id, &summary.binding));
        }
        let module = self.app.logical_name().replace('/', "::");
        let local = |symbol: &str| {
            symbol
                .rsplit_once("::")
                .is_some_and(|(path, _)| path == module)
        };
        let mut observations = 0;
        let mut actual = Vec::new();
        let mut unreachable = 0;
        for f in runtime.functions.iter().filter(|f| local(&f.name)) {
            let body = functions.get(&f.id).ok_or(F::Application)?;
            // A closed run may exclude complete match arms. Count the original
            // instructions separately from observations, and require a proof
            // for *each* case that actually reaches one of those instructions.
            let mut pending = BTreeMap::new();
            for block in &f.blocks {
                let cfg = body.cfg().block(block.id).ok_or(F::Application)?;
                for (ordinal, inst) in block.instructions.iter().enumerate() {
                    let crate::VirInstruction::Call { target, .. } = &inst.instruction else {
                        continue;
                    };
                    if local(&target.symbol) {
                        continue;
                    }
                    protocol::spend(budget, 1)?;
                    let (key, id, _) = bindings.get(&target.symbol).ok_or(F::Application)?;
                    if runtime.call_target_id(target) != Some(*id) {
                        return Err(F::Application);
                    }
                    actual.push(*key);
                    let before = if ordinal == 0 || !cfg.entry_conditional_state().is_reachable() {
                        cfg.entry_conditional_state()
                    } else {
                        cfg.instruction_conditional_states()
                            .get(ordinal - 1)
                            .ok_or(F::Application)?
                    };
                    if !before.is_reachable() {
                        if !before.is_precise() {
                            return Err(F::Application);
                        }
                        unreachable += 1;
                    }
                    let site = VerifierFindingSite::Runtime(VirLocation::Instruction {
                        function: f.id,
                        block: block.id,
                        ordinal: ordinal as u64,
                    });
                    protocol::spend(budget, before.cases().len())?;
                    for (i, state) in before.cases().iter().enumerate() {
                        pending.insert((site, i), (*key, state.path_condition()));
                    }
                }
            }
            for call in &body.summary().call_uses {
                if local(&call.symbol) {
                    continue;
                }
                protocol::spend(budget, 1)?;
                let (key, _, binding) = bindings.get(&call.symbol).ok_or(F::Application)?;
                let obs = &call.observation;
                let Some(
                    site @ VerifierFindingSite::Runtime(VirLocation::Instruction {
                        function, ..
                    }),
                ) = obs.finding.map(|f| f.site())
                else {
                    return Err(F::Application);
                };
                if function != f.id
                    || call.outcome != CallSummaryOutcome::Applied
                    || obs.dependency.as_ref() != Some(*binding)
                    || obs.mapping_loss.is_some()
                    || obs.worlds.is_empty()
                    || pending.remove(&(site, obs.case_ordinal)) != Some((*key, &obs.guard))
                {
                    return Err(F::Application);
                }
                observations += 1;
            }
            if !pending.is_empty() {
                return Err(F::Application);
            }
        }
        let mut expected = self
            .app
            .calls()
            .iter()
            .map(|call| &call.target)
            .collect::<Vec<_>>();
        expected.sort();
        actual.sort();
        if actual != expected {
            return Err(F::Application);
        }
        Ok(LinkedReport {
            sites: actual.len(),
            unreachable,
            observations,
            caller,
            logic_steps: start - budget.remaining(),
        })
    }
}

// Physical slot numbers stay on this side of the boundary. The validated
// ABI must bind storage separately from the resources in that storage.
fn matches_abi(f: &InterfaceFunction, op: &Operation, abi: &VirAbiSignature) -> bool {
    let mut buffers = Vec::new();
    if f.parameters.len() != abi.parameters().len() {
        return false;
    }
    for (parameter, (ty, binding)) in f.parameters.iter().zip(abi.parameters()).enumerate() {
        let transfer = match op.inputs.get(&parameter) {
            Some(Resource::Loan { .. } | Resource::MutableRecord(_)) => Transfer::BorrowMutable,
            Some(_) => Transfer::Move,
            None => Transfer::Copy,
        };
        if binding.interface().transfer != transfer {
            return false;
        }
        if let Ty::Nominal(key) = ty {
            if !binding.value().is_indirect_aggregate() {
                return false;
            }
            buffers.push(Buffer::Argument {
                parameter,
                ty: key.clone(),
            });
        } else if binding.value().is_indirect_aggregate() {
            return false;
        }
        if (transfer == Transfer::BorrowMutable || binding.value().is_indirect_aggregate())
            && (!matches!(binding.parameter_slots(), [_, _])
                || !matches!(binding.result_slots(), [_]))
        {
            return false;
        }
    }
    match (&f.result, abi.results()) {
        (Ty::Nominal(key), [binding])
            if binding.value().is_indirect_aggregate()
                && matches!(binding.parameter_slots(), [_, _])
                && matches!(binding.result_slots(), [_]) =>
        {
            let owns = op
                .branches
                .iter()
                .flat_map(|a| &a.flows)
                .any(|flow| matches!(flow, protocol::Flow::Deliver { .. }));
            if binding.interface().transfer != if owns { Transfer::Move } else { Transfer::Copy } {
                return false;
            }
            buffers.push(Buffer::Result(key.clone()));
        }
        (Ty::Own(_), [binding])
            if binding.interface().transfer == Transfer::Move
                && matches!(binding.value(), VirAbiValue::Pointer { .. })
                && matches!(binding.result_slots(), [_, _]) => {}
        (Ty::Reference { .. }, [binding])
            if binding.interface().transfer == Transfer::BorrowMutable
                && matches!(binding.value(), VirAbiValue::Slice { .. })
                && matches!(binding.result_slots(), [_, _, _]) => {}
        (Ty::Unit, []) => {}
        (Ty::Unit, [binding]) if matches!(binding.value(), VirAbiValue::Unit { .. }) => {}
        (Ty::Integer(_) | Ty::Bool, [binding])
            if binding.interface().transfer == Transfer::Copy
                && matches!(binding.value(), VirAbiValue::Scalar { .. }) => {}
        _ => return false,
    }
    buffers == op.buffers
}

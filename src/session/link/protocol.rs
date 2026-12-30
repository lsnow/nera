//! Direct application link comparison. Never accept a detached relation or
//! instantiate a callee from diagnostic substitutions. Replay the real link
//! and its original, independently proved caller before inspecting the ABI.
use super::*;
mod products;
mod route;
#[cfg(test)]
mod tests;
use crate::{
    InterfaceDeclarationIdentity as Key, InterfaceFunction, InterfaceType as Ty,
    VerifierFindingSite, VirAbiSignature, VirAbiValue, VirInterfaceTransfer as Transfer,
    VirLocation,
    predicate_logic::LogicBudget,
    session::protocol::{self, Buffer, Failure as F, LinkedReport, Operation, Resource},
    verifier::summary::{CallSummaryOutcome, SummaryState},
};
use route::Route;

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
        self.check_routes(caller, budget, start, false)
    }

    /// Prove the private equations again in the selected closed unit. The
    /// provider-only summary has different IDs and is not this proof's input.
    pub(super) fn check_deliveries(
        &self,
        session: &CompilerSession,
        b: &mut LogicBudget,
    ) -> Result<usize, F> {
        let start = b.remaining();
        let mut analysis = None;
        for (path, view) in self.providers.iter().flat_map(|p| p.modules()) {
            if view.summary().contracts().packages.is_empty()
                && view.summary().contracts().segments.is_empty()
                && view.summary().contracts().trees.is_empty()
            {
                continue;
            }
            if analysis.is_none() {
                analysis = Some(
                    session
                        .analyze(self.app.logical_name())
                        .map_err(|_| F::Application)?,
                );
            }
            let a = analysis.as_ref().ok_or(F::Application)?;
            self.preview
                .checked_evidence_identity(a)
                .ok_or(F::Application)?;
            let current = a.public_module_summary(path).map_err(|_| F::Application)?;
            let functions = self
                .preview
                .verification()
                .ok_or(F::Application)?
                .functions();
            let (effects, exits) =
                crate::interface_contract::module_effects(a, &current, functions, b)
                    .map_err(|_| F::Application)?;
            if &current != view.summary() || &effects != view.effects() || exits != view.exits {
                return Err(F::Application);
            }
        }
        Ok(start - b.remaining())
    }

    /// By-value package redistribution (including 1:1) and joint tree
    /// transfer require the physical ledger. Birth and retirement separately
    /// check the actual difference of domains for each return world.
    pub(super) fn check_migrated(&self, b: &mut LogicBudget) -> Result<Option<LinkedReport>, F> {
        let caller = self.app.protocols().ok_or(F::Caller)?;
        if caller.relations.is_empty()
            && !caller.operations.values().any(|op| {
                op.computation.is_some() || transport(op) || direct_product(op) || lifetime(op)
            })
        {
            return Ok(None);
        }
        if !self.relays.is_empty() {
            return Err(F::Unsupported);
        }
        self.check_routes(caller.clone(), b, b.remaining(), true)
            .map(Some)
    }
    fn check_routes(
        &self,
        caller: protocol::Report,
        budget: &mut LogicBudget,
        start: usize,
        production: bool,
    ) -> Result<LinkedReport, F> {
        if !caller.relations.is_empty() {
            return products::check(self, caller, budget, start);
        }
        let plan = Plan::new(self.app, &[], &self.providers).map_err(|e| F::Link(Box::new(e)))?;
        let resolved = self
            .validated_unit()
            .resolve()
            .map_err(|_| F::Application)?;
        let boundary =
            crate::verifier::summary::audit::CallBoundary::new(&resolved).ok_or(F::Application)?;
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
            let mut actual = protocol::project(
                view.summary(),
                signature,
                view.exits.get(key).copied(),
                view.effects().get(key).ok_or(F::Application)?,
                budget,
            )?;
            actual.bind_computation(signature, view.computations().get(key), budget)?;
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
            bindings.insert(symbol, (key, target.id, summary, signature));
        }
        let module = self.app.logical_name().replace('/', "::");
        let local = |symbol: &str| {
            symbol
                .rsplit_once("::")
                .is_some_and(|(path, _)| path == module)
        };
        let mut physical = BTreeSet::new();
        let mut conservation = BTreeMap::new();
        let mut observations = 0;
        let mut actual = Vec::new();
        let mut unreachable = 0;
        for f in runtime.functions.iter().filter(|f| local(&f.name)) {
            let body = functions.get(&f.id).ok_or(F::Application)?;
            // A closed run may exclude complete match arms. Count the original
            // instructions separately from observations, and require a proof
            // for *each* case that actually reaches one of those instructions.
            let sites = crate::verifier::assign_instruction_sites(
                &f.blocks.iter().map(|b| (b.id, b)).collect(),
            )
            .map_err(|_| F::Application)?;
            let mut pending = route::Pending::default();
            for block in &f.blocks {
                let cfg = body.cfg().block(block.id).ok_or(F::Application)?;
                for (ordinal, inst) in block.instructions.iter().enumerate() {
                    let crate::VirInstruction::Call {
                        target,
                        arguments,
                        results,
                    } = &inst.instruction
                    else {
                        continue;
                    };
                    if local(&target.symbol) {
                        continue;
                    }
                    protocol::spend(budget, 1)?;
                    let (key, id, ..) = bindings.get(&target.symbol).ok_or(F::Application)?;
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
                    let site = VirLocation::Instruction {
                        function: f.id,
                        block: block.id,
                        ordinal: ordinal as u64,
                    };
                    protocol::spend(budget, before.cases().len())?;
                    let instance = sites[&(block.id, ordinal)];
                    for (case, state) in before.cases().iter().enumerate() {
                        let route = Route {
                            key,
                            site,
                            case,
                            instance,
                            before: state,
                            target,
                            arguments,
                            results,
                        };
                        pending.insert(route)?;
                    }
                }
            }
            for call in &body.summary().call_uses {
                if local(&call.symbol) {
                    continue;
                }
                protocol::spend(budget, 1)?;
                let route = pending.take(call)?;
                let (key, id, summary, signature) = bindings
                    .get(&call.symbol)
                    .ok_or_else(|| route.failure(None))?;
                route.check(call, key, summary, &boundary)?;
                let op = &caller.operations[*key];
                if let Some(c) = &op.computation {
                    route.scalar(self, call, summary, signature, c, budget)?;
                }
                if production && transport(op) {
                    physical.insert((*key, *id));
                }
                if production && lifetime(op) {
                    let cost = route.lifetime(self, body, call, &functions[id], budget)?;
                    let counts = conservation.entry((*key).clone()).or_insert((0, 0));
                    counts.0 += 1;
                    counts.1 += cost;
                }
                if production && direct_product(op) {
                    let cost = route.direct(body, call, summary, budget)?;
                    let counts = conservation.entry((*key).clone()).or_insert((0, 0));
                    // direct checked the entire raw row, including repeated exits.
                    counts.0 += call.observation.worlds.len();
                    counts.1 += cost;
                }
                observations += 1;
            }
            pending.finish()?;
        }
        for (key, id) in physical {
            let checked = crate::verifier::algebra::linked_calls(self, id, budget)
                .map_err(|e| F::Transport(Box::new(key.clone()), e))?;
            conservation.insert(key.clone(), (checked.steps.len(), checked.logic_steps));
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
            conservation,
            sites: actual.len(),
            unreachable,
            observations,
            caller,
            logic_steps: start - budget.remaining(),
        })
    }
}

// The direct result carries two responsibilities on a successful split;
// the inverse consumes the separate receipt. No result storage is involved.
fn direct_product(op: &Operation) -> bool {
    let joint = |flow: &protocol::Flow| matches!(flow, protocol::Flow::Deliver { inputs, outputs } if inputs.len() > 1 || outputs.len() > 1);
    matches!(op.inputs.get(&0), Some(Resource::Segment(_)))
        && op.branches.iter().flat_map(|arm| &arm.flows).any(joint)
}

fn lifetime(op: &Operation) -> bool {
    let [arm] = op.branches.as_slice() else {
        return false;
    };
    arm.case == protocol::Case::Normal
        && match arm.flows.as_slice() {
            [protocol::Flow::Release(i)] => matches!(op.inputs.get(i), Some(Resource::Package(_))),
            [protocol::Flow::Deliver { inputs, outputs }] => {
                inputs.is_empty()
                    && !outputs.is_empty()
                    && outputs
                        .iter()
                        .all(|o| matches!(o.resource, Resource::Package(_)))
            }
            _ => false,
        }
}

fn transport(op: &Operation) -> bool {
    let [arm] = op.branches.as_slice() else {
        return false;
    };
    let [protocol::Flow::Deliver { inputs, outputs }] = arm.flows.as_slice() else {
        return false;
    };
    arm.case == protocol::Case::Normal
        && !inputs.is_empty()
        && !outputs.is_empty()
        && (outputs
            .iter()
            .all(|o| matches!(o.resource, Resource::Package(_)))
            || ((inputs.len() > 1 || outputs.len() > 1)
                && outputs
                    .iter()
                    .all(|o| matches!(o.resource, Resource::Tree(_)))))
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

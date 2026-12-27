//! Instantiate the existing verified whole-segment disposition. Only the
//! closed prefix and quantified remainder proved by this route can cross;
//! a syntactic requires, a local effect or a raw argument is insufficient.
use super::*;
use crate::verifier::{
    contract,
    summary::{
        Knowledge, ResourceName,
        audit::{CallObservation, ResourceSubstitution, WorldInstantiation},
    },
};
impl Iteration<'_> {
    pub(super) fn call(
        &mut self,
        cx: &BlockEvaluationContext<'_, '_>,
        op: &crate::SpannedVirInstruction,
        location: VirLocation,
        case: usize,
        instance_site: u64,
        s: &mut ResourceState,
    ) -> Option<(PoolEvent, Vec<ResourceObligation>)> {
        let I::Call {
            arguments,
            results,
            target,
        } = &op.instruction
        else {
            return None;
        };
        let ([pointer, permission, end], [result]) = (arguments.as_slice(), results.as_slice())
        else {
            return None;
        };
        let root = PredicateBinding {
            pointer: *pointer,
            permission: *permission,
        };
        let runtime = cx.program.runtime();
        let callee = runtime.call_target_id(target)?;
        let registry = cx.summary_context.registry?;
        let published = registry.get(target)?;
        let contract = cx.contracts?.get(target.contract)?;
        let interface = contract.inductive.as_ref()?;
        let pre = interface.metadata().0;
        let params = interface.entry_parameters(arguments).ok()?;
        if !interface.consumes_segment
            || interface.returns_successor
            || !summary::inductive::authorizes_call(published, interface)
            || registry.is_inductive(&target.symbol)
            || callee != pre.function
            || pre.predicate != self.schema.predicate
            || pre.bindings != [(0, 1)]
            || !matches!(params.as_slice(),[x,e] if x.id==*pointer && e.id==*end)
            || !contract.helper_address_preconditions.is_empty()
            || contract.signature() != &target.signature
            || result.ty != VirType::U64
        {
            return None;
        }
        let mut checks = vec![];
        let (_, requires) = contract::check_preconditions(s, arguments, contract, cx.config);
        for c in requires {
            if !c.status.is_proven() {
                return None;
            }
            checks.push(ResourceObligation::new(
                ResourceObligationKind::CallContractPrecondition {
                    contract: target.contract,
                    clause: c.clause,
                    fact_origin: c.origin,
                },
                c.status,
                op.source_span,
            ));
        }
        let mut observation = CallObservation {
            finding: Some(VerifierFinding::runtime(
                cx.program,
                location,
                op.source_span,
            )?),
            case_ordinal: case,
            instance_site,
            guard: s.path_condition().clone(),
            dependency: Some(published.binding.clone()),
            arguments: arguments
                .iter()
                .map(|id| (*id, s.value(*id).copied()))
                .collect(),
            concatenation: None,
            mapping_loss: None,
            worlds: vec![],
        };
        let (prefix, tail) =
            self.frame
                .deliver(s, runtime.memory, self.schema, root, *end, self.budget)?;
        let frame = self
            .frame
            .independent(s, runtime.memory, self.schema, self.budget)?;
        let value = AbstractValue::U64(summary::inductive::scalar_result(published)?);
        s.define_value(result.id, value).ok()?;
        let resources = prefix
            .iter()
            .chain([&tail])
            .enumerate()
            .map(|(n, &allocation)| {
                Some(ResourceSubstitution {
                    formal: if n == 0 {
                        ResourceName::Input {
                            parameter: 0,
                            payload_offsets: vec![],
                        }
                    } else {
                        ResourceName::InductiveChild { parameter: 0 }
                    },
                    allocation,
                    base: 0,
                    size: s.allocation(allocation)?.size_bytes(),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let Knowledge::Known(alternatives) = &published.normal_returns else {
            return None;
        };
        for (alternative, body) in alternatives.iter().enumerate() {
            for w in &body.worlds {
                self.budget.charge(resources.len() + 1).ok()?;
                observation.worlds.push(WorldInstantiation {
                    entry_links: vec![],
                    exit_links: vec![],
                    alternative,
                    return_evidence: w.return_evidence,
                    guard: body.guard.clone(),
                    resources: resources.clone(),
                    effects: w.effects.clone(),
                    results: vec![value],
                });
            }
        }
        if observation.worlds.is_empty() {
            return None;
        }
        cx.summary_context.call(
            &target.symbol,
            summary::CallSummaryOutcome::Applied,
            observation,
        );
        for kind in [
            ResourceObligationKind::CallContractAvailable {
                contract: target.contract,
            },
            ResourceObligationKind::PredicateInterfaceValid {
                predicate: pre.predicate,
                ensures: false,
            },
            ResourceObligationKind::PredicateInterfaceValid {
                predicate: pre.predicate,
                ensures: true,
            },
        ] {
            checks.push(ResourceObligation::new(
                kind,
                ObligationStatus::Proven,
                op.source_span,
            ));
        }
        Some((
            PoolEvent::Consume {
                root,
                prefix,
                tail,
                callee,
                frame,
            },
            checks,
        ))
    }
}

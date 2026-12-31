//! Match observed applications to the exact instruction and incoming case.
//! Scalar computations have no moved arguments. Re-run the real private
//! substitution from that pre-state; diagnostics never supply a mapping.
use super::*;
use crate::{
    AbstractValue, ResourceState, VirCallTarget, VirValue, VirValueId,
    verifier::{
        relation::audit::QueryLog,
        summary::{self, CallSummaryUse, FunctionSummary},
    },
};

#[derive(Default)]
pub(super) struct Pending<'a>(BTreeMap<(VirLocation, usize), Route<'a>>);
impl<'a> Pending<'a> {
    pub fn insert(&mut self, route: Route<'a>) -> Result<(), F> {
        if self.0.insert((route.site, route.case), route).is_some() {
            return Err(F::Application);
        }
        Ok(())
    }
    pub fn take(&mut self, call: &CallSummaryUse) -> Result<Route<'a>, F> {
        let obs = &call.observation;
        let Some(VerifierFindingSite::Runtime(site)) = obs.finding.map(|f| f.site()) else {
            return Err(F::Application);
        };
        self.0.remove(&(site, obs.case_ordinal)).ok_or(F::Route {
            site,
            case: obs.case_ordinal,
            instance: obs.instance_site,
            world: None,
        })
    }
    pub fn finish(self) -> Result<(), F> {
        match self.0.first_key_value() {
            Some((_, missing)) => Err(missing.failure(None)),
            None => Ok(()),
        }
    }
}

pub(super) struct Route<'a> {
    pub key: &'a Key,
    pub site: VirLocation,
    pub case: usize,
    pub instance: u64,
    pub before: &'a ResourceState,
    pub target: &'a VirCallTarget,
    pub arguments: &'a [VirValueId],
    pub results: &'a [VirValue],
}
impl Route<'_> {
    pub fn failure(&self, world: Option<usize>) -> F {
        F::Route {
            site: self.site,
            case: self.case,
            instance: self.instance,
            world,
        }
    }
    pub fn check(
        &self,
        call: &CallSummaryUse,
        key: &Key,
        body: &FunctionSummary,
        boundary: &summary::audit::CallBoundary,
    ) -> Result<(), F> {
        let o = &call.observation;
        if self.key != key
            || call.symbol != self.target.symbol
            || call.outcome != CallSummaryOutcome::Applied
            || o.dependency.as_ref() != Some(&body.binding)
            || o.mapping_loss.is_some()
            || o.worlds.is_empty()
            || o.instance_site != self.instance
            || &o.guard != self.before.path_condition()
            || o.case_ordinal != self.case
            || o.finding.map(|f| f.site()) != Some(VerifierFindingSite::Runtime(self.site))
            || !boundary.matches(self.target, self.before, self.arguments, o)
        {
            return Err(self.failure(None));
        }
        Ok(())
    }
    /// Pair every installed continuation of this input. Neither the ordinary
    /// post-state order nor an observed world can select or truncate that row.
    pub fn direct(
        &self,
        caller: &crate::FunctionVerification,
        call: &CallSummaryUse,
        summary: &FunctionSummary,
        budget: &mut LogicBudget,
    ) -> Result<usize, F> {
        use crate::verifier::inductive::extraction;
        let VirLocation::Instruction { block, ordinal, .. } = self.site else {
            return Err(F::Application);
        };
        let worlds = &call.observation.worlds;
        let row = caller
            .cfg()
            .block(block)
            .and_then(|cfg| cfg.direct_transfer(ordinal as usize, self.case, self.before))
            .ok_or_else(|| self.failure(None))?;
        if !caller.cfg().closure_audited() || row.len() != worlds.len() {
            return Err(self.failure(None));
        }
        let inputs = summary::transition::covered_inputs(
            summary,
            self.before,
            self.arguments,
            row.iter().map(|(_, s)| s),
        )
        .ok_or_else(|| self.failure(None))?;
        let initial = budget.remaining();
        for (((exit, after), world), input) in row.iter().zip(worlds).zip(inputs) {
            let fail = || self.failure(Some(*exit));
            if *exit != world.return_evidence {
                return Err(fail());
            }
            let partition = summary::transition::direct_world(summary, world).ok_or_else(fail)?;
            if !summary::transition::matches_instance(
                summary,
                &input,
                after,
                self.arguments,
                self.results,
                world,
            ) {
                return Err(fail());
            }
            extraction::check_delivery(
                &input,
                after,
                self.arguments,
                self.results,
                (summary, partition),
                world,
                budget,
            )
            .map_err(|e| {
                if e == extraction::ExtractionFailure::Budget {
                    F::Budget
                } else {
                    fail()
                }
            })?;
        }
        Ok(initial - budget.remaining())
    }
    pub fn lifetime(
        &self,
        link: &LinkedApplication<'_>,
        caller: &crate::FunctionVerification,
        call: &CallSummaryUse,
        callee: &crate::FunctionVerification,
        budget: &mut LogicBudget,
    ) -> Result<usize, F> {
        let VirLocation::Instruction { block, ordinal, .. } = self.site else {
            return Err(F::Application);
        };
        let transfer = caller
            .cfg()
            .block(block)
            .and_then(|cfg| cfg.indirect_transfer(ordinal as usize, self.case))
            .ok_or_else(|| self.failure(None))?;
        let start = budget.remaining();
        crate::verifier::algebra::Lifetime {
            transfer,
            arguments: self.arguments,
            results: self.results,
            site: self.instance,
            abi: self.target.abi.as_ref().ok_or(F::Application)?,
            memory: link.validated_unit().runtime().memory,
        }
        .check(callee, &call.observation.worlds, budget)
        .map_err(|e| F::Transport(Box::new(self.key.clone()), e))?;
        Ok(start - budget.remaining())
    }
    pub fn scalar(
        &self,
        linked: &LinkedApplication<'_>,
        call: &CallSummaryUse,
        body: &FunctionSummary,
        signature: &InterfaceFunction,
        c: &protocol::Computation,
        b: &mut LogicBudget,
    ) -> Result<(), F> {
        let fail = || self.failure(None);
        protocol::spend(b, 1 + self.arguments.len() + call.observation.worlds.len())?;
        let args = self
            .arguments
            .iter()
            .zip(&signature.parameters)
            .map(|(id, ty)| {
                let (Ty::Integer(t), Some(AbstractValue::U64(n))) = (ty, self.before.value(*id))
                else {
                    return Err(fail());
                };
                Ok((*t, n.exact_value().ok_or_else(fail)?))
            })
            .collect::<Result<Vec<_>, F>>()?;
        if self.arguments.len() != signature.parameters.len()
            || !c.signature(signature)
            || !c.accepts(&args)
        {
            return Err(fail());
        }
        let queries = QueryLog::default();
        let applied = summary::instantiate(
            body,
            summary::CallInstantiation {
                loss: &std::cell::Cell::new(None),
                before: self.before,
                consumed: self.before,
                arguments: self.arguments,
                results: self.results,
                memory: linked.validated_unit().runtime().memory,
                site: self.instance,
                target: self.target,
                queries: &queries,
                limits: linked.preview.config().relation_limits,
            },
        )
        .map_err(|_| fail())?
        .ok_or_else(fail)?;
        protocol::spend(b, queries.finish().ok_or_else(fail)?.len())?;
        let worlds = &call.observation.worlds;
        for (i, (actual, record)) in applied.iter().zip(worlds).enumerate() {
            if actual.audit != *record
                || !record.resources.is_empty()
                || !matches!(actual.values.as_slice(),[AbstractValue::U64(n)] if n.exact_value()==Some(c.result))
            {
                return Err(self.failure(Some(i)));
            }
        }
        if applied.len() != worlds.len() {
            return Err(self.failure(Some(applied.len().min(worlds.len()))));
        }
        Ok(())
    }
}

//! Issue only after ordinary unspecialized closure, including every callee.
//! Retain the private request for exact replay; publish only its projection.
use super::*;
use crate::{
    AbstractValue, HirFunctionId, HirVisibility,
    predicate_logic::LogicBudget,
    session::protocol::{Computation, Demand, Domain},
    verifier::owner_sets::{Implementation, buckets::joint, shared, symbolic::PoolEvent},
};
use ProviderError as E;

const INVALID: E = E::Unsupported("unsupported private computation boundary");
fn spend(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    b.charge(n)
        .map_err(|_| E::Unsupported("computation budget exhausted"))
}

impl CompilerSession {
    /// Check one private resource protocol of an exported word computation.
    /// `operation` is the unqualified source name in `path`. There is no
    /// overload accepting a preview, report, guessed result or authorization.
    pub fn verify_provider_protocol(
        &self,
        path: &str,
        operation: &str,
        demand: &Demand,
        b: &mut LogicBudget,
    ) -> Result<VerifiedProvider, E> {
        let start = b.remaining();
        spend(b, 1)?;
        let mut p = self.verify_provider(path)?;
        let key = InterfaceDeclarationIdentity::Named {
            module: p.root().summary.module().identity.clone(),
            name: operation.into(),
        };
        let f = p
            .root()
            .summary
            .module()
            .functions
            .iter()
            .find(|f| f.identity == key)
            .ok_or(INVALID)?;
        let contract = p
            .root()
            .summary
            .contracts()
            .functions
            .get(&key)
            .ok_or(INVALID)?;
        let effects = p.root().effects.get(&key).ok_or(INVALID)?;
        if p.root().exits.contains_key(&key)
            || !contract.requires.is_empty()
            || !contract.ensures.is_empty()
            || !contract.entry_trust.is_empty()
            || !contract.predicates.is_empty()
            || contract.reads.is_some()
            || contract.writes.is_some()
            || contract.sealed_slice.is_some()
            || !effects.may_read.is_empty()
            || !effects.may_write.is_empty()
            || !effects.may_free.is_empty()
        {
            return Err(INVALID);
        }
        let frontend = p.analysis.frontend();
        let unit = frontend.vir().ok_or(INVALID)?;
        let symbol = format!("{path}::{operation}");
        let target = unit
            .runtime()
            .functions
            .iter()
            .find(|g| g.name == symbol)
            .ok_or(INVALID)?;
        let hir = frontend.hir().ok_or(INVALID)?;
        let declaration = hir
            .function_by_id(HirFunctionId::new(target.id.get()))
            .ok_or(INVALID)?;
        if declaration.visibility != HirVisibility::Public
            || declaration.name != operation
            || declaration.signature.parameters.len() != f.parameters.len()
            || target.signature.parameters.len() != f.parameters.len()
            || target.signature.results != [crate::VirType::U64]
        {
            return Err(INVALID);
        }
        let body = Implementation {
            unit,
            report: &p.report,
        };
        let verified = p.report.functions().get(&target.id).ok_or(INVALID)?;
        let cfg = verified.cfg();
        spend(b, 1 + f.parameters.len() + cfg.returns().len())?;
        if cfg.returns().is_empty()
            || !cfg.all_obligations_proven()
            || !cfg.function_entry_state().allocations().is_empty()
        {
            return Err(INVALID);
        }
        let relation = match demand {
            Demand::Pool => {
                let pool = verified.summary().pool_proof().ok_or(INVALID)?;
                spend(b, pool.routes.len() + pool.events.len())?;
                let returns = pool
                    .events
                    .iter()
                    .filter(|r| matches!(r.event, PoolEvent::Return))
                    .map(|r| (r.location.block(), r.case));
                if !cfg.closure_audited()
                    || !pool
                        .events
                        .iter()
                        .any(|r| matches!(r.event, PoolEvent::Consume { .. }))
                    || !returns.eq(cfg
                        .returns()
                        .iter()
                        .map(|r| (Some(r.block()), r.case_ordinal())))
                {
                    return Err(INVALID);
                }
                let mut value = None;
                for exit in cfg.returns() {
                    let [AbstractValue::U64(x)] = exit.values() else {
                        return Err(INVALID);
                    };
                    let n = x.exact_value().ok_or(INVALID)?;
                    if value.replace(n).is_some_and(|old| old != n) {
                        return Err(INVALID);
                    }
                }
                Computation {
                    domain: Domain::Pool {
                        words: f.parameters.len(),
                    },
                    result: value.ok_or(INVALID)?,
                }
            }
            Demand::Indexed(spec) => {
                spend(b, spec.operations.len())?;
                if spec.limit == 0 || !spec.operations.contains(&joint::Operation::Query) {
                    return Err(INVALID);
                }
                let report = joint::verify(body, target.id, spec, b).map_err(E::Indexed)?;
                Computation {
                    domain: Domain::Indexed {
                        capacity: spec.limit,
                        query: spec.query,
                        operations: spec.operations.clone(),
                        hit: report.answer.is_some(),
                    },
                    result: report.answer.map_or(0, |(_, v)| v),
                }
            }
            Demand::Shared(spec) => {
                let report = shared::verify(body, target.id, spec, b).map_err(E::Shared)?;
                let read = report.reads.get(spec.answer).ok_or(INVALID)?;
                Computation {
                    domain: Domain::Shared {
                        read: spec.answer,
                        denied: report.denied,
                        retired: report.retired.len(),
                    },
                    result: read.value,
                }
            }
        };
        if !relation.signature(f) {
            return Err(INVALID);
        }
        spend(b, 1)?;
        p.modules
            .get_mut(path)
            .ok_or(INVALID)?
            .computations
            .insert(key, relation);
        p.request = Some((operation.into(), demand.clone(), start - b.remaining()));
        Ok(p)
    }
}
impl VerifiedProvider {
    pub fn protocol_steps(&self) -> usize {
        self.projection_steps + self.request.as_ref().map_or(0, |r| r.2)
    }
    pub(in crate::session) fn reissue(&self, session: &CompilerSession) -> Result<Self, E> {
        match &self.request {
            Some((name, goal, _)) => session.verify_provider_protocol(
                &self.root,
                name,
                goal,
                &mut LogicBudget::default(),
            ),
            None => session.verify_provider(&self.root),
        }
    }
}

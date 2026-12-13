//! Adapt checked finite pure premises into the existing caller query engine.
use super::*;
use crate::predicate_logic::auxiliary::{Claim, Target, substitute};

pub(super) fn premise(
    unit: &ResolvedVirUnit<'_>,
    contract: &VirContract,
    clause: VirSpecClauseId,
    normalizer: &mut VcNormalizer,
) -> Result<Option<VcTermId>, ContractDefinitionError> {
    let specs = &unit.as_unit().specs;
    let Some(app) = specs.helper_applications.iter().find(|app| {
        app.function == contract.function.get() && app.target == Target::Clause(clause.get())
    }) else {
        return Ok(None);
    };
    let fail = || ContractDefinitionError::UnsupportedLogicalClause(clause);
    let helper = &specs.helpers[app.helper as usize].definition;
    match substitute(&helper.premise, &app.parameters).ok_or_else(fail)? {
        Claim::True => Ok(None),
        Claim::Equal(a, b) => {
            let abi = &unit
                .runtime()
                .abis
                .function(contract.function)
                .ok_or_else(fail)?
                .signature;
            let snapshot = |parameter: u32| {
                let slots = abi
                    .parameters()
                    .get(parameter as usize)
                    .ok_or_else(fail)?
                    .parameter_slots();
                let [slot] = slots else {
                    return Err(fail());
                };
                Ok(S::Parameter {
                    function: contract.function,
                    slot: *slot,
                })
            };
            normalizer
                .snapshot_equality(snapshot(a)?, snapshot(b)?)
                .map(Some)
                .map_err(|_| fail())
        }
        _ => Err(fail()),
    }
}

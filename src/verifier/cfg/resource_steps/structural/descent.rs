//! A recursive site is shared by multiple parent worlds. Compute the strict
//! child's substitution and all applicable outcomes from this route before
//! comparing them with the original, final SCC observations.
use super::*;
use crate::verifier::{
    cfg::extraction::substitution,
    contract::{self, InstantiatedContract},
    inductive::extraction::Case,
    summary::CallSummaryOutcome,
};

pub(super) fn check(
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
    contract: &InstantiatedContract,
    site: Site,
    op: &I,
    path: &mut Route,
) -> Result<Rule, E> {
    let I::Call {
        arguments, results, ..
    } = op
    else {
        return Err(E::Unsupported);
    };
    let cfg = proof.cfg();
    let before = path.state();
    let call = proof
        .summary()
        .call_uses
        .iter()
        .find(|c| {
            c.observation.finding.map(|f| f.site())
                == Some(VerifierFindingSite::Runtime(site.location))
        })
        .ok_or(E::Transfer(site))?;
    let observed = &call.observation;
    if call.outcome != CallSummaryOutcome::Inductive
        || observed.dependency.as_ref() != Some(&proof.summary().binding)
        || observed.mapping_loss.is_some()
        || observed
            .arguments
            .iter()
            .copied()
            .ne(arguments.iter().map(|&a| (a, before.value(a).copied())))
    {
        return Err(E::State(site));
    }
    let (_, checks) = contract::check_preconditions(before, arguments, contract, config);
    if checks.iter().any(|c| !c.status.is_proven()) {
        return Err(E::Transfer(site));
    }
    let [pointer, permission, ..] = arguments.as_slice() else {
        return Err(E::Unsupported);
    };
    let input = token(before, *permission, site)?;
    let fail = E::Transfer(site);
    let root = substitution(before, *before.value(*pointer).ok_or(fail)?, false).ok_or(fail)?;
    let mut resources = vec![root];
    let evidence: Vec<_> = match path {
        Route::Segment(p) => {
            let interface = cfg
                .extraction
                .as_ref()
                .filter(|e| e.descent == site.location)
                .ok_or(fail)?;
            let hit = match p.case {
                Some(Case::ThereHit) => true,
                Some(Case::ThereMiss) => false,
                _ => return Err(fail),
            };
            let rest = substitution(&p.state, p.remainder().ok_or(fail)?, true).ok_or(fail)?;
            p.descend(arguments, results).ok_or(fail)?;
            // The input has a nonempty remainder; Singleton is impossible.
            // A miss carries the remainder. A hit returns the selected member.
            resources.push(if hit {
                let address = results.first().ok_or(fail)?.id;
                substitution(&p.state, *p.state.value(address).ok_or(fail)?, true).ok_or(fail)?
            } else {
                rest
            });
            interface
                .exits
                .iter()
                .enumerate()
                .filter_map(|(i, (case, _))| {
                    (*case != Case::Singleton && matches!(case, Case::Here | Case::ThereHit) == hit)
                        .then_some(i)
                })
                .collect()
        }
        Route::Positions(p) => {
            let interface = cfg.drain.as_ref().ok_or(fail)?;
            let field = interface.descents.get(&site.location).ok_or(fail)?;
            p.descend(*field, arguments, results).ok_or(fail)?;
            (0..interface.exits.len()).collect()
        }
        Route::Graft(_) => return Err(E::Unsupported),
    };
    let after = path.state();
    let values = results
        .iter()
        .map(|v| after.value(v.id).copied())
        .collect::<Option<Vec<_>>>()
        .ok_or(fail)?;
    if contract::check_postconditions(after, &values, contract)
        .iter()
        .any(|c| !c.status.is_proven())
    {
        return Err(fail);
    }
    // authorized_extraction / drain::authorized checked uniqueness and
    // complete coverage of the original call's full set of child worlds.
    if evidence.is_empty()
        || evidence.iter().any(|i| {
            !observed
                .worlds
                .iter()
                .any(|w| w.return_evidence == *i && w.results == values && w.resources == resources)
        })
    {
        return Err(E::State(site));
    }
    let output = match results.as_slice() {
        [_, p] if p.ty == VirType::Permission => Some(token(after, p.id, site)?),
        [r] if r.ty != VirType::Permission => None,
        _ => return Err(E::Unsupported),
    };
    Ok(Rule::Descend {
        arguments: arguments.clone(),
        results: results.iter().map(|r| r.id).collect(),
        input,
        output,
        evidence,
    })
}

//! Private constructor routes. Guarded CFG cases can merge, so never zip
//! retained adjacent cases by ordinal or assume one occurrence per site.
use super::super::extraction::Route;
use super::*;
use crate::verifier::{
    inductive::{
        composition::{drain, graft},
        extraction,
    },
    transfer,
};
mod descent;

fn routes(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
) -> Option<(VirPredicateId, Vec<Route>)> {
    let cfg = proof.cfg();
    let entry = cfg.function_entry_state();
    let body = proof.summary();
    body.validate_structure(program, f.id, config).ok()?;
    if let Some(expected) = &cfg.graft {
        let (actual, paths) = graft::paths(program, f, entry, config.max_guarded_cases_per_block)?;
        if &actual != expected || body.graft.as_ref() != Some(expected) {
            return None;
        }
        return Some((
            actual.predicate,
            paths.into_iter().map(Box::new).map(Route::Graft).collect(),
        ));
    }
    if let Some(expected) = &cfg.drain {
        if !summary::drain::authorized(body) {
            return None;
        }
        let (actual, paths) = drain::paths(program, f, entry, config.max_guarded_cases_per_block)?;
        if &actual != expected || body.drain.as_ref() != Some(expected) {
            return None;
        }
        return Some((
            actual.predicate,
            paths
                .into_iter()
                .map(Box::new)
                .map(Route::Positions)
                .collect(),
        ));
    }
    let (predicate, paths) = if let Some(expected) = &cfg.extraction {
        if !summary::authorized_extraction(body) {
            return None;
        }
        let (actual, paths) = extraction::paths(program, f, entry)?;
        if &actual != expected || body.extraction.as_ref() != Some(expected) {
            return None;
        }
        (actual.predicate, paths)
    } else {
        let expected = cfg.insertion.as_ref()?;
        let (actual, paths) = extraction::insertion_paths(program, f, entry)?;
        if &actual != expected || body.insertion.as_ref() != Some(expected) {
            return None;
        }
        (actual.predicate, paths)
    };
    Some((
        predicate,
        paths
            .into_iter()
            .map(Box::new)
            .map(Route::Segment)
            .collect(),
    ))
}

pub(super) fn walk(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    proof: &FunctionVerification,
    config: CfgAnalysisConfig,
    cursor: &mut Cursor<'_>,
) -> Result<(), E> {
    let cfg = proof.cfg();
    if program
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .any(|a| a.location.function() == f.id)
    {
        return Err(E::Unsupported);
    }
    let (predicate, paths) = routes(program, f, proof, config).ok_or(E::Unsupported)?;
    if paths.len() != cfg.returns().len() || paths.len() > config.max_guarded_cases_per_block {
        return Err(E::Unsupported);
    }
    let runtime = program.runtime();
    let abi = &runtime.abis.function(f.id).ok_or(E::Unsupported)?.signature;
    let contracts = instantiate_contracts(program).map_err(|_| E::Unsupported)?;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    for (world, mut path) in paths.into_iter().enumerate() {
        let route = path.blocks();
        if route.first() != Some(&f.entry) {
            return Err(E::Unsupported);
        }
        for (at, id) in route.iter().copied().enumerate() {
            let b = *blocks.get(&id).ok_or(E::Unsupported)?;
            for (i, op) in b.instructions.iter().enumerate() {
                cursor.charge()?;
                let site = Site {
                    world,
                    location: VirLocation::Instruction {
                        function: f.id,
                        block: id,
                        ordinal: i as u64,
                    },
                };
                let before = path.state().clone();
                match &op.instruction {
                    I::PermissionAttach { .. }
                    | I::PermissionDetach { .. }
                    | I::PermissionAttachAt { .. }
                    | I::PermissionDetachAt { .. } => {
                        path.transport(&op.instruction).ok_or(E::Transfer(site))?;
                    }
                    I::Call { target, .. } => {
                        if runtime.call_target_id(target) != Some(f.id) {
                            return Err(E::Transfer(site));
                        }
                        let contract = contracts.get(target.contract).ok_or(E::Transfer(site))?;
                        let rule = descent::check(
                            proof,
                            config,
                            contract,
                            site,
                            &op.instruction,
                            &mut path,
                        )?;
                        cursor.report.instructions += 1;
                        cursor.emit(site, rule)?;
                        continue;
                    }
                    _ => {
                        let t = transfer::transfer_instruction_with_loans_and_memory(
                            &before,
                            op,
                            runtime.memory,
                            config.relation_limits,
                            LoanTransferContext {
                                borrows: runtime.borrows,
                                function: f.id,
                                limits: config.loan_limits(),
                            },
                        )
                        .map_err(|_| E::Transfer(site))?;
                        if t.states.len() != 1
                            || !t.obligations().iter().all(ResourceObligation::is_proven)
                        {
                            return Err(E::Transfer(site));
                        }
                        *path.state_mut() = t.states.into_iter().next().ok_or(E::Transfer(site))?;
                    }
                }
                cursor.instruction(
                    site,
                    &op.instruction,
                    &before,
                    path.state(),
                    Some(predicate),
                )?;
            }
            cursor.charge()?;
            let site = Site {
                world,
                location: VirLocation::Terminator {
                    function: f.id,
                    block: id,
                },
            };
            let next = route.get(at + 1).copied();
            let target = match &b.terminator.terminator {
                VirTerminator::Jump { target } => target,
                VirTerminator::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    let yes = Some(then_target.block) == next;
                    if then_target.block == else_target.block
                        || !path.state_mut().narrow_bool_value(*condition, yes)
                    {
                        return Err(E::Transfer(site));
                    }
                    if yes { then_target } else { else_target }
                }
                VirTerminator::Return { values } if next.is_none() => {
                    let exit = &cfg.returns()[world];
                    if exit.block() != id || exit.observation_state() != path.state() {
                        return Err(E::State(site));
                    }
                    let exports = ReturnPredicateExports {
                        attached: path.export(values).ok_or(E::Transfer(site))?,
                        ..Default::default()
                    };
                    let t = transfer_return(
                        id,
                        path.state(),
                        values,
                        &exports,
                        &BTreeMap::new(),
                        abi,
                        runtime.memory,
                        b.terminator.source_span,
                    )
                    .map_err(|_| E::Transfer(site))?;
                    if !t.successful
                        || !t.obligations.iter().all(ResourceObligation::is_proven)
                        || t.values != exit.values()
                        || &t.state != exit.state()
                    {
                        return Err(E::State(site));
                    }
                    cursor.emit(site, Rule::exported(values, &exports))?;
                    cursor.report.worlds += 1;
                    continue;
                }
                _ => return Err(E::Transfer(site)),
            };
            if next != Some(target.block) {
                return Err(E::Transfer(site));
            }
            path.edge(target, blocks.get(&target.block).ok_or(E::Transfer(site))?)
                .ok_or(E::Transfer(site))?;
            cursor.emit(
                site,
                Rule::Edge {
                    target: target.block,
                },
            )?;
        }
    }
    Ok(())
}

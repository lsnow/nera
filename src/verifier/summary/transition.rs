//! Boundary resource flow for a restricted set of checked programs. The
//! public view is read-only. Private delivery checking also uses the physical
//! projection before issuance, with the original function's frozen returns.
mod call;
mod flow;
#[cfg(test)]
mod tests;

use super::*;
use crate::verification::VerificationPreview;
use crate::verifier::{FunctionReturnState, ResourcePayloadKey, inductive::extraction::Case};
use crate::{VirAbiSignature, VirPredicateId};
use std::collections::BTreeMap;

pub use call::{Application, Frame};

/// The name of each input is physical (including any payload path). Its role
/// records the logical ABI binding, not a guessed slot number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Owner(usize),
    Loan(usize),
    ArgumentStorage(usize),
    ResultStorage(usize),
}

/// A returned view is subordinate to the suspended loan, not a second owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct View<'a> {
    pub pointer: u32,
    pub length: u32,
    pub permission: u32,
    pub range: &'a SummaryRange,
}

/// One destination per resource in a world. Slot numbers refer to physical
/// results. A carrier need not have a corresponding in-memory raw link.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Destination<'a> {
    Returned {
        pointer: u32,
        permission: u32,
    },
    Stored {
        buffer: &'a ResourceName,
        key: ResourcePayloadKey,
    },
    Carried {
        by: &'a ResourceName,
    },
    Released,
    Storage {
        permission: u32,
    },
    Restored {
        permission: u32,
        activity: LoanActivity,
        view: Option<View<'a>>,
    },
}

/// Additional private partition evidence, never a public branch discriminator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Partition {
    Ordinary,
    Selection {
        predicate: VirPredicateId,
        case: Case,
    },
    Positions {
        predicate: VirPredicateId,
        positions: [u32; 2],
        occupied: [bool; 2],
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Outcome<'a> {
    pub alternative: usize,
    pub guard: &'a [SummaryGuard],
    pub partition: Partition,
    pub relocation: Option<(Position<'a>, Position<'a>)>,
    pub exit: &'a FunctionReturnState,
    /// Retains the actual effects, post coordinates, contents and loan witnesses.
    pub world: &'a ReturnWorld,
    /// Fresh binders and selected children are scoped to this world only.
    pub destinations: BTreeMap<&'a ResourceName, Destination<'a>>,
}

/// Movement of an entire subpackage, not a fresh owner or a raw store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position<'a> {
    pub root: &'a ResourceName,
    pub field: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Transition<'a> {
    pub binding: &'a SummaryBinding,
    pub abi: &'a VirAbiSignature,
    pub parameters: &'a [ValueMapping],
    pub entry: &'a [ResourcePostState],
    pub effects: &'a SummaryEffects,
    pub inputs: BTreeMap<&'a ResourceName, Role>,
    pub outcomes: Vec<Outcome<'a>>,
    /// Only actual applied calls. An induction hypothesis is not a client.
    pub applications: Vec<Application<'a>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Unchecked,
    MissingFunction,
    NotClosed,
    Unsupported,
    Entry,
    Coverage,
    Exit(usize),
    Application,
}

/// Describe the complete set of normal worlds, or return no projection.
/// This does not rerun verification, authorize a call or change a summary.
pub fn observe(
    preview: &VerificationPreview,
    function: VirFunctionId,
) -> Result<Transition<'_>, Error> {
    if !preview.is_checked() {
        return Err(Error::Unchecked);
    }
    let report = preview.verification().ok_or(Error::Unchecked)?;
    let verified = report
        .functions()
        .get(&function)
        .ok_or(Error::MissingFunction)?;
    let runtime = preview.validated_unit().ok_or(Error::Unchecked)?.runtime();
    let abi = &runtime
        .abis
        .function(function)
        .ok_or(Error::Unsupported)?
        .signature;
    let body = verified.summary();
    if !verified.is_verified() || !body.audit_complete || body.state != SummaryState::Closed {
        return Err(Error::NotClosed);
    }
    let (inputs, outcomes) = project(body, abi, verified.cfg().returns())?;
    let applications = call::collect(report, body, &outcomes)?;
    Ok(Transition {
        binding: &body.binding,
        abi,
        parameters: &body.inputs,
        entry: &body.input_resources,
        effects: &body.effects,
        inputs,
        outcomes,
        applications,
    })
}

type Inputs<'a> = BTreeMap<&'a ResourceName, Role>;

/// A permutation of stored leaves cannot pay for the surrounding storage.
/// Match both sides of each indirect binding and every actual return index.
pub(crate) fn product_abi(
    body: &FunctionSummary,
    abi: &VirAbiSignature,
    returns: &[FunctionReturnState],
) -> bool {
    let Ok((inputs, outcomes)) = project(body, abi, returns) else {
        return false;
    };
    outcomes.iter().all(|outcome| {
        outcome.partition == Partition::Ordinary
            && outcome.destinations.len() == inputs.len()
            && inputs.iter().all(
                |(name, role)| match (role, outcome.destinations.get(name)) {
                    (
                        Role::ArgumentStorage(_) | Role::ResultStorage(_),
                        Some(Destination::Storage { .. }),
                    ) => true,
                    (Role::Owner(_), Some(Destination::Stored { buffer, .. })) => {
                        matches!(inputs.get(buffer), Some(Role::ResultStorage(_)))
                    }
                    _ => false,
                },
            )
    })
}

fn project<'a>(
    body: &'a FunctionSummary,
    abi: &VirAbiSignature,
    returns: &'a [FunctionReturnState],
) -> Result<(Inputs<'a>, Vec<Outcome<'a>>), Error> {
    // No lossy fallback to a plain root for representations not yet modeled.
    if body.factory.is_some()
        || body.inductive.is_some()
        || body.inductive_shape.is_some()
        || body.drain.is_some()
        || body.drain_shape.is_some()
        || body.insertion.is_some()
        || body.insertion_shape.is_some()
        || body.extraction.is_some() != body.extraction_shape.is_some()
        || body.graft.is_some() != body.graft_shape.is_some()
        || !body.link_requirements.is_empty()
        || (body.recursion.is_some() && body.extraction.is_none())
        || (body.extraction.is_some() && !extraction::authorized(body))
        || (body.graft.is_some() && !body.graft_worlds())
        || !known(&body.effects)
    {
        return Err(Error::Unsupported);
    }
    let inputs = flow::inputs(body, abi).ok_or(Error::Entry)?;
    let Knowledge::Known(alts) = &body.normal_returns else {
        return Err(Error::Coverage);
    };
    if returns.is_empty()
        || returns.len() != body.return_count
        || alts.iter().any(|a| a.worlds.is_empty())
    {
        return Err(Error::Coverage);
    }
    let mut covered = vec![false; returns.len()];
    let mut outcomes = Vec::with_capacity(returns.len());
    for (alternative, a) in alts.iter().enumerate() {
        for world in &a.worlds {
            let i = world.return_evidence;
            let exit = returns.get(i).ok_or(Error::Coverage)?;
            if std::mem::replace(&mut covered[i], true)
                || body.return_guards.get(i) != Some(&a.guard)
            {
                return Err(Error::Coverage);
            }
            let partition = match (&body.extraction, &body.graft) {
                (Some(proof), None) => {
                    let &(case, block) = proof.exits.get(i).ok_or(Error::Coverage)?;
                    if block != exit.block() {
                        return Err(Error::Coverage);
                    }
                    Partition::Selection {
                        predicate: proof.predicate,
                        case,
                    }
                }
                (None, Some(proof)) => {
                    if proof.exits.get(i) != Some(&exit.block()) {
                        return Err(Error::Coverage);
                    }
                    Partition::Positions {
                        predicate: proof.predicate,
                        positions: proof.positions,
                        occupied: [i & 1 != 0, i & 2 != 0],
                    }
                }
                (None, None) => Partition::Ordinary,
                _ => return Err(Error::Unsupported),
            };
            let destinations =
                flow::destinations(abi, &inputs, world, partition).ok_or(Error::Exit(i))?;
            // The private two-position proof checks exactly this move on the
            // occupied/empty partition, and no transport in the other three.
            let relocation = match partition {
                Partition::Positions {
                    positions: [from, to],
                    occupied: [true, false],
                    ..
                } => {
                    let root = |index| {
                        inputs
                            .iter()
                            .find_map(|(n, r)| (*r == Role::Owner(index)).then_some(*n))
                            .ok_or(Error::Exit(i))
                    };
                    Some((
                        Position {
                            root: root(0)?,
                            field: from,
                        },
                        Position {
                            root: root(1)?,
                            field: to,
                        },
                    ))
                }
                _ => None,
            };
            // Even a conserving permutation of two equal-size payloads is
            // different evidence. Never accept a substitute for the producer's world.
            if body.world_shapes.get(outcomes.len()) != Some(world) {
                return Err(Error::Exit(i));
            }
            outcomes.push(Outcome {
                alternative,
                guard: &a.guard,
                partition,
                relocation,
                exit,
                world,
                destinations,
            });
        }
    }
    if covered.contains(&false) {
        return Err(Error::Coverage);
    }
    Ok((inputs, outcomes))
}

fn known(e: &SummaryEffects) -> bool {
    matches!(e.may_free, Knowledge::Known(_))
        && [&e.may_read, &e.may_write]
            .into_iter()
            .all(|set| match set {
                Knowledge::Known(items) => {
                    items.iter().all(|item| item.range != SummaryRange::Unknown)
                }
                Knowledge::Unknown => false,
            })
}

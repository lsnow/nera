//! Bounded resource-step replay. Public tapes operate on checked previews;
//! strict segment delivery also requires a tape-free frozen replay before
//! publication, without constructing or assuming a checked preview.
//!
//! A plan is an editable proposal, not a capability. The checker follows the
//! program's own sites, partitions and SSA; it never uses a proposed operation,
//! allocation, successor or exit as an input to transfer. No registry imports
//! either a plan or a replay report.
mod local;
mod structural;
pub(in crate::verifier) use structural::{audit_positions, audit_segment};
#[cfg(test)]
mod tests;

use super::*;
use crate::predicate_logic::LogicBudget;
use crate::verification::VerificationPreview;
use crate::verifier::{
    AccessPermission, FreeCapability, FunctionVerification, PermissionAuthority,
    inductive::InductiveInstanceId,
    summary::{self, SummaryBinding, SummaryState},
};
use crate::{VirInstruction as I, VirPredicateActionKind, VirPredicateId};

/// Exact implementation, function and profile binding is private. Editing the
/// tape is allowed, including deleting steps; replay must reject bad edits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub(super) binding: SummaryBinding,
    pub steps: Vec<Step>,
}

/// A physical location can occur on more than one constructor path. The
/// evidence index is in the checked function, never a caller-selected guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Site {
    pub world: usize,
    pub location: VirLocation,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub site: Site,
    pub rule: Rule,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub ssa: VirValueId,
    pub allocation: AbstractAllocationId,
    pub availability: PermissionAvailability,
    pub authority: PermissionAuthority,
    pub access: AccessPermission,
    pub range: crate::verifier::AbstractByteRange,
    pub free: FreeCapability,
}

/// The permission of a concrete sealed node is not an available owner.
/// Structural paths instead use local proof variables scoped to one world.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instance {
    Concrete {
        parent: InductiveInstanceId,
        child: InductiveInstanceId,
    },
    Structural {
        predicate: VirPredicateId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Attach,
    Detach { pointer: VirValueId },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    /// One source action. Actions sharing a site keep their table order;
    /// the CFG checker still executes a grouped replacement atomically.
    Predicate {
        action: u32,
        predicate: VirPredicateId,
        kind: Box<VirPredicateActionKind>,
    },
    /// All non-transport instructions with permission operands or results.
    /// Types, address expressions and ranges come from the real instruction.
    Use {
        inputs: Vec<Token>,
        outputs: Vec<Token>,
        consumed: Vec<VirValueId>,
    },
    Transport {
        direction: Direction,
        field: Option<u32>,
        parent: Token,
        child: Token,
        instance: Instance,
    },
    Descend {
        /// Every applicable return of the strict child, not the parent's world.
        evidence: Vec<usize>,
        arguments: Vec<VirValueId>,
        results: Vec<VirValueId>,
        input: Token,
        output: Option<Token>,
    },
    Edge {
        target: VirBlockId,
    },
    Return {
        values: Vec<VirValueId>,
        attached: BTreeSet<AbstractAllocationId>,
        loans: BTreeSet<crate::VirLoanId>,
        payloads: BTreeSet<AbstractAllocationId>,
    },
}

impl Rule {
    fn exported(values: &[VirValueId], exports: &ReturnPredicateExports) -> Self {
        Self::Return {
            values: values.to_vec(),
            attached: exports.attached.clone(),
            loans: exports.loans.clone(),
            payloads: exports.payloads.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    Unchecked,
    Unsupported,
    Binding,
    Budget,
    Missing(Site),
    Unexpected(Site),
    WrongSite { expected: Site, actual: Site },
    WrongRule(Site),
    Transfer(Site),
    State(Site),
}
use ReplayError as E;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReplayReport {
    pub worlds: usize,
    pub instructions: usize,
    pub steps: usize,
    pub logic_steps: usize,
}

/// Propose a tape from the original analysis, never from supplied observations.
pub fn propose(
    preview: &VerificationPreview,
    function: VirFunctionId,
    budget: &mut LogicBudget,
) -> Result<Plan, E> {
    let mut steps = Vec::new();
    let (binding, _) = run(preview, function, Tape::Record(&mut steps), budget)?;
    Ok(Plan {
        binding: binding.clone(),
        steps,
    })
}

/// Check a complete tape. Nothing is installed on success or partial failure.
pub fn replay(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    budget: &mut LogicBudget,
) -> Result<ReplayReport, E> {
    run(preview, function, Tape::Check(plan), budget).map(|(_, r)| r)
}

enum Tape<'a> {
    Audit,
    Record(&'a mut Vec<Step>),
    Check(&'a Plan),
}
struct Cursor<'a> {
    tape: Tape<'a>,
    budget: &'a mut LogicBudget,
    report: ReplayReport,
}

fn run<'a>(
    preview: &'a VerificationPreview,
    function: VirFunctionId,
    tape: Tape<'_>,
    budget: &mut LogicBudget,
) -> Result<(&'a SummaryBinding, ReplayReport), E> {
    let start = budget.remaining();
    budget.charge(1).map_err(|_| E::Budget)?;
    let report = preview.verification().ok_or(E::Unchecked)?;
    let proof = report.functions().get(&function).ok_or(E::Unsupported)?;
    let body = proof.summary();
    if !preview.is_checked()
        || !report.trust_report().entries().is_empty()
        || !proof.is_verified()
        || !body.audit_complete
        || body.state != SummaryState::Closed
    {
        return Err(E::Unchecked);
    }
    if let Tape::Check(plan) = &tape
        && plan.binding != body.binding
    {
        return Err(E::Binding);
    }
    let program = preview
        .validated_unit()
        .ok_or(E::Unchecked)?
        .resolve()
        .map_err(|_| E::Unchecked)?;
    let f = program
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::Unsupported)?;
    let mut cursor = Cursor {
        tape,
        budget,
        report: ReplayReport::default(),
    };
    let cfg = proof.cfg();
    if cfg.graft.is_some()
        || cfg.extraction.is_some()
        || cfg.insertion.is_some()
        || cfg.drain.is_some()
    {
        structural::walk(&program, f, proof, preview.config(), &mut cursor)?;
    } else {
        local::walk(&program, f, proof, preview.config(), &mut cursor)?;
    }
    if cursor.report.worlds != cfg.returns().len() || cursor.report.worlds == 0 {
        return Err(E::Unsupported);
    }
    if let Tape::Check(plan) = cursor.tape
        && let Some(s) = plan.steps.get(cursor.report.steps)
    {
        return Err(E::Unexpected(s.site));
    }
    cursor.report.logic_steps = start - cursor.budget.remaining();
    Ok((&body.binding, cursor.report))
}

impl Cursor<'_> {
    fn charge(&mut self) -> Result<(), E> {
        self.budget.charge(1).map_err(|_| E::Budget)
    }
    fn emit(&mut self, site: Site, rule: Rule) -> Result<(), E> {
        self.charge()?;
        match &mut self.tape {
            Tape::Audit => (),
            Tape::Record(steps) => steps.push(Step { site, rule }),
            Tape::Check(plan) => {
                let proposed = plan.steps.get(self.report.steps).ok_or(E::Missing(site))?;
                if proposed.site != site {
                    return Err(E::WrongSite {
                        expected: site,
                        actual: proposed.site,
                    });
                }
                if proposed.rule != rule {
                    return Err(E::WrongRule(site));
                }
            }
        }
        self.report.steps += 1;
        Ok(())
    }

    fn instruction(
        &mut self,
        site: Site,
        op: &I,
        before: &ResourceState,
        after: &ResourceState,
        predicate: Option<VirPredicateId>,
    ) -> Result<(), E> {
        self.report.instructions += 1;
        let (direction, field, parent, child) = match *op {
            I::PermissionAttach { parent, child } => (Direction::Attach, None, parent, child),
            I::PermissionAttachAt {
                parent,
                child,
                field,
            } => (Direction::Attach, Some(field), parent, child),
            I::PermissionDetach {
                parent,
                pointer,
                result,
            } => (Direction::Detach { pointer }, None, parent, result.id),
            I::PermissionDetachAt {
                parent,
                pointer,
                result,
                field,
            } => (
                Direction::Detach { pointer },
                Some(field),
                parent,
                result.id,
            ),
            I::Call { .. } => return Err(E::Unsupported),
            _ => {
                let mut inputs = vec![];
                let mut outputs = vec![];
                op.visit_operands(|id| {
                    if matches!(before.value(id), Some(AbstractValue::Permission(_))) {
                        inputs.push(token(before, id, site));
                    }
                });
                op.visit_results(|v| {
                    if v.ty == VirType::Permission {
                        outputs.push(token(after, v.id, site));
                    }
                });
                if inputs.is_empty() && outputs.is_empty() {
                    return Ok(());
                }
                let inputs = inputs.into_iter().collect::<Result<Vec<_>, _>>()?;
                let consumed = inputs
                    .iter()
                    .filter_map(|t| {
                        let Some(AbstractValue::Permission(p)) = after.value(t.ssa) else {
                            return None;
                        };
                        (t.availability == PermissionAvailability::Available
                            && p.availability() == PermissionAvailability::Consumed)
                            .then_some(t.ssa)
                    })
                    .collect();
                return self.emit(
                    site,
                    Rule::Use {
                        inputs,
                        outputs: outputs.into_iter().collect::<Result<_, _>>()?,
                        consumed,
                    },
                );
            }
        };
        let instance = if let Some(predicate) = predicate {
            Instance::Structural { predicate }
        } else {
            let [parent, child] = match field {
                Some(f) => before
                    .position_instances(parent, f)
                    .ok_or(E::Transfer(site))?,
                None => before
                    .transport_instances(parent, self.budget)
                    .map_err(|e| {
                        if e == crate::verifier::PredicateError::Budget {
                            E::Budget
                        } else {
                            E::Transfer(site)
                        }
                    })?,
            };
            Instance::Concrete { parent, child }
        };
        let parent = token(before, parent, site)?;
        let child = token(
            if direction == Direction::Attach {
                before
            } else {
                after
            },
            child,
            site,
        )?;
        self.emit(
            site,
            Rule::Transport {
                direction,
                field,
                parent,
                child,
                instance,
            },
        )
    }
}

pub(super) fn token(state: &ResourceState, ssa: VirValueId, site: Site) -> Result<Token, E> {
    let Some(AbstractValue::Permission(p)) = state.value(ssa) else {
        return Err(E::State(site));
    };
    let AbstractProvenance::Known(allocation) = p.provenance() else {
        return Err(E::State(site));
    };
    Ok(Token {
        ssa,
        allocation,
        availability: p.availability(),
        authority: p.authority(),
        access: p.access(),
        range: p.range(),
        free: p.free_capability(),
    })
}

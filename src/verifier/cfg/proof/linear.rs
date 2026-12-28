//! Finite indexed invariants and erased, linear places. A declaration asks a
//! question about a real trace. Neither an index nor a proof value grants any
//! authority, and there is no user-supplied transition or initial context.
use super::{
    AbstractAllocationId, AbstractValue, BTreeMap, BTreeSet, Binding, Claim, Input, LogicBudget,
    Phase, ResourceState, Site, VerificationPreview, VirBlockId, VirFunctionId, VirInstruction,
    VirLocation, VirMemoryAccess, VirMemorySchema, VirValueId, WriteKind, source,
};
use crate::{
    VirFieldId,
    verifier::{PredicateBinding, algebra},
};
use AbstractAllocationId as Id;

mod context;
pub mod declared;
mod trace;
use trace::{Effect, Event};

/// A direct u64 field witnesses occupancy, not the identity of a holder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub field: VirFieldId,
    pub empty: u64,
    pub full: u64,
}

/// Proof-only binding, in a single namespace for managers and fragments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place(pub u32);

/// The script is a demand, not a derivation. Ghost steps precede the next
/// effect. Each update must consume exactly one real word store; each Free
/// and terminator must be covered too, in the local walk's breadth-first order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Pack {
        allocation: VirValueId,
        into: Place,
    },
    /// A real owner returned by a checked call, not a local allocation site.
    PackReturned {
        owner: AbstractAllocationId,
        into: Place,
    },
    Unpack {
        manager: Place,
    },
    Pass {
        from: Place,
        to: Place,
    },
    Issue {
        manager: Place,
        index: usize,
        into: Place,
    },
    Recall {
        manager: Place,
        index: usize,
        from: Place,
    },
    Free,
    Control,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub slots: Vec<Slot>,
    pub script: Vec<Action>,
}

/// Names are scoped by the bound goal and actual continuation. Each number
/// denotes the originating step, not a machine word, address or static id.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Authority {
    pub instance: usize,
    pub revision: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ticket {
    pub instance: usize,
    pub index: usize,
    pub issued: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    pub ticket: Ticket,
    pub bound: usize,
}

/// `keep` enumerates *other registrations*, not their holders. No external
/// place is required in order to frame a compatible fragment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    Seal(PredicateBinding),
    Extract(Authority),
    Move(Held),
    Insert {
        open: Authority,
        keep: Vec<Ticket>,
    },
    Remove {
        open: Authority,
        take: Held,
        keep: Vec<Ticket>,
    },
    Release(PredicateBinding),
    Control,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Objective {
    pub site: Site,
    pub action: Action,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub objective: Objective,
    pub input: Input,
    pub rule: Rule,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    spec: Spec,
    pub proof: super::Derivation<Step>,
}
#[derive(Clone, Debug)]
pub struct Goal {
    binding: Binding,
    entry: VirBlockId,
    spec: Spec,
    events: Vec<Event>,
    objectives: Vec<Objective>,
}
impl Goal {
    pub fn objectives(&self) -> &[Objective] {
        &self.objectives
    }
    pub fn candidate(&self, steps: Vec<Step>) -> Derivation {
        Derivation {
            spec: self.spec.clone(),
            proof: super::Derivation {
                binding: self.binding.clone(),
                terms: vec![],
                steps,
            },
        }
    }
}

/// This is an audit record; no caller can use it to obtain a fragment or a
/// physical permission. Fresh identities are the indices of Seal and Insert.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judgment {
    evidence: Derivation,
    exits: usize,
    logic_steps: usize,
}
impl Judgment {
    pub fn steps(&self) -> &[Step] {
        &self.evidence.proof.steps
    }
    pub fn exits(&self) -> usize {
        self.exits
    }
    pub fn logic_steps(&self) -> usize {
        self.logic_steps
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Input,
    Rule,
    Site,
    Owner,
    Occupied,
    Authority,
    Missing,
    Stale,
    Instance,
    Index,
    Frame,
    Representation,
    Outstanding,
    Effect,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Budget,
    Schema,
    Binding,
    Unsupported,
    Pure,
    Source(super::Failure),
    Physical(algebra::Failure),
    Script(usize),
    /// A guard must distinguish these target cases; neither may be guessed.
    AmbiguousEdge {
        from: super::Incoming,
        target: VirBlockId,
        cases: [usize; 2],
    },
    Uncovered {
        block: VirBlockId,
        case: usize,
    },
    Missing(usize),
    Unexpected(usize),
    Step {
        index: usize,
        reason: Reason,
    },
}
use Failure as E;
use Reason as R;
impl From<super::Failure> for Failure {
    fn from(e: super::Failure) -> Self {
        match e {
            super::Failure::Budget(_) => E::Budget,
            _ => E::Source(e),
        }
    }
}
impl From<algebra::Failure> for Failure {
    fn from(e: algebra::Failure) -> Self {
        match e {
            algebra::Failure::Budget => E::Budget,
            _ => E::Physical(e),
        }
    }
}
fn charge(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    b.charge(n).map_err(|_| E::Budget)
}

pub fn goal(
    v: &VerificationPreview,
    f: VirFunctionId,
    spec: &Spec,
    b: &mut LogicBudget,
) -> Result<Goal, E> {
    charge(b, spec.slots.len().saturating_add(spec.script.len()))?;
    let (base, events) = trace::recover(v, f, spec, b)?;
    let mut objectives = Vec::new();
    let mut actual = events.iter().peekable();
    for (i, &action) in spec.script.iter().enumerate() {
        let event = actual.peek().ok_or(E::Script(i))?;
        let site = event.site;
        let ghost = matches!(
            action,
            Action::Pack { .. } | Action::Unpack { .. } | Action::Pass { .. }
        );
        if !ghost {
            match (action, event.effect) {
                (Action::Issue { .. } | Action::Recall { .. }, Effect::Write { .. })
                | (Action::Free, Effect::Free(_))
                | (Action::Control, Effect::Branch(_) | Effect::Jump(_) | Effect::Return) => (),
                _ => return Err(E::Script(i)),
            }
            actual.next();
        }
        objectives.push(Objective {
            site: if ghost { site.before() } else { site },
            action,
        });
    }
    if actual.next().is_some() {
        return Err(E::Script(objectives.len()));
    }
    Ok(Goal {
        binding: base.binding,
        entry: base.entry,
        spec: spec.clone(),
        events,
        objectives,
    })
}

/// No synthesis or implicit repair. Every continuation is private until both
/// the entire script and every real exit have been checked.
pub fn check(
    v: &VerificationPreview,
    f: VirFunctionId,
    spec: &Spec,
    d: &Derivation,
    b: &mut LogicBudget,
) -> Result<Judgment, E> {
    let start = b.remaining();
    let g = goal(v, f, spec, b)?;
    replay(&g, d, start, b)
}

fn apply(
    current: context::World,
    index: usize,
    step: &Step,
    event: &Event,
    slots: &[Slot],
    b: &mut LogicBudget,
) -> Result<context::World, E> {
    let keep = match &step.rule {
        Rule::Insert { keep, .. } | Rule::Remove { keep, .. } => keep.len(),
        _ => 0,
    };
    // Charge both invariant checks and every explicitly retained registration.
    let cells = event.before.len().saturating_mul(slots.len());
    charge(b, cells.saturating_mul(2))?;
    charge(b, keep.saturating_add(current.weight()).saturating_add(1))?;
    current
        .apply(index, step, event, slots)
        .map_err(|reason| E::Step { index, reason })
}

fn replay(g: &Goal, d: &Derivation, start: usize, b: &mut LogicBudget) -> Result<Judgment, E> {
    if d.proof.binding != g.binding || d.spec != g.spec {
        return Err(E::Binding);
    }
    if !d.proof.terms.is_empty() {
        return Err(E::Pure);
    }
    let initial = context::World::initial(g.events.first().ok_or(E::Unsupported)?);
    let mut live = BTreeMap::from([(g.entry, (Input::Entry, initial))]);
    let mut exits = 0;
    let mut events = g.events.iter().peekable();
    for (index, objective) in g.objectives.iter().enumerate() {
        let fail = |reason| E::Step { index, reason };
        let step = d.proof.steps.get(index).ok_or(E::Missing(index))?;
        if step.objective != *objective {
            return Err(fail(R::Site));
        }
        let block = objective.site.location.block().ok_or(E::Unsupported)?;
        let (input, current) = live.remove(&block).ok_or(fail(R::Input))?;
        if step.input != input {
            return Err(fail(R::Input));
        }
        let event = events.peek().ok_or(E::Unsupported)?;
        let current = apply(current, index, step, event, &g.spec.slots, b)?;
        let mut emit = |target, input, world| {
            if live.insert(target, (input, world)).is_some() {
                Err(fail(R::Input))
            } else {
                Ok(())
            }
        };
        let effect = event.effect;
        if objective.site.phase != Phase::Before {
            events.next();
        }
        match (objective.action, effect) {
            (Action::Control, Effect::Branch([left, right])) => {
                charge(b, current.weight())?;
                emit(
                    left,
                    Input::Arm {
                        step: index,
                        arm: 0,
                    },
                    current.clone(),
                )?;
                emit(
                    right,
                    Input::Arm {
                        step: index,
                        arm: 1,
                    },
                    current,
                )?;
            }
            (Action::Control, Effect::Jump(to)) => emit(
                to,
                Input::Arm {
                    step: index,
                    arm: 0,
                },
                current,
            )?,
            (Action::Control, Effect::Return) => exits += 1,
            _ => emit(block, Input::After(index), current)?,
        }
    }
    if d.proof.steps.len() != g.objectives.len() {
        return Err(E::Unexpected(g.objectives.len()));
    }
    if !live.is_empty() || events.next().is_some() || exits == 0 {
        return Err(E::Unsupported);
    }
    charge(b, 1)?;
    Ok(Judgment {
        evidence: d.clone(),
        exits,
        logic_steps: start - b.remaining(),
    })
}

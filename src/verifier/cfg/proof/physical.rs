//! Check-only interpretation of a separating product at real boundaries.
//! The caller chooses a question, not an initial heap or a list of exits.
use super::{Binding, Site, resource_steps};
use crate::{
    CompilerVersions, VirFunctionId, VirLocation,
    predicate_logic::LogicBudget,
    verification::VerificationPreview,
    verifier::{
        algebra::{
            self, Boundary, ResourceDelta, ResourceFootprint,
            physical::{self as source, Premise},
        },
        owner_sets::chains::multi,
        summary::SummaryState,
    },
};
mod replay;

/// Fields needs the original R3 instruction proof and the requested logical
/// edits. Neither the membership specification nor a raw link is authority.
#[derive(Clone, Copy, Debug)]
pub enum Target<'a> {
    Repartition,
    Calls,
    Fields {
        plan: &'a resource_steps::Plan,
        spec: &'a multi::Spec,
    },
    /// A real direct-owner store with other live loans on the object.
    Store(VirLocation),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Point {
    /// One atomic group, after the instruction and before any fold.
    Group {
        first: Site,
        count: usize,
    },
    Call {
        site: Site,
        alternative: usize,
        exit: usize,
    },
    Field(Boundary),
    Store(Site),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub point: Point,
    pub delta: ResourceDelta,
}
pub type Derivation = super::Derivation<Step>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Goal {
    binding: Binding,
    obligations: Vec<(Point, Premise)>,
}
impl Goal {
    pub fn points(&self) -> impl ExactSizeIterator<Item = Point> + '_ {
        self.obligations.iter().map(|(at, _)| *at)
    }
    pub fn candidate(&self, steps: Vec<Step>) -> Derivation {
        Derivation {
            binding: self.binding.clone(),
            terms: vec![],
            steps,
        }
    }
}

/// Validated endpoints and actual dependencies; never usable as an owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judgment {
    evidence: Derivation,
    endpoints: Vec<(ResourceFootprint, ResourceFootprint)>,
    logic_steps: usize,
}
impl Judgment {
    pub fn steps(&self) -> &[Step] {
        &self.evidence.steps
    }
    pub fn endpoints(&self) -> &[(ResourceFootprint, ResourceFootprint)] {
        &self.endpoints
    }
    pub fn logic_steps(&self) -> usize {
        self.logic_steps
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unchecked,
    Unsupported,
    Binding,
    Pure,
    Budget,
    Source(algebra::Failure),
    Transfer(VirLocation),
    Missing(Point),
    Unexpected(usize),
    Site(usize),
    Step {
        index: usize,
        reason: algebra::Failure,
    },
}
use Failure as E;
impl From<algebra::Failure> for Failure {
    fn from(e: algebra::Failure) -> Self {
        if e == algebra::Failure::Budget {
            Self::Budget
        } else {
            Self::Source(e)
        }
    }
}
fn charge(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    b.charge(n).map_err(|_| E::Budget)
}

/// Recover the complete domain, effects, original destinations and frame
/// from canonical transfers. No candidate or public report enters this path.
pub fn goal(
    v: &VerificationPreview,
    f: VirFunctionId,
    target: Target<'_>,
    b: &mut LogicBudget,
) -> Result<Goal, E> {
    charge(b, 1)?;
    let report = v.verification().ok_or(E::Unchecked)?;
    let body = report.functions().get(&f).ok_or(E::Unsupported)?;
    let summary = body.summary();
    if !v.is_checked()
        || !report.trust_report().entries().is_empty()
        || !body.is_verified()
        || !summary.audit_complete
        || summary.state != SummaryState::Closed
    {
        return Err(E::Unchecked);
    }
    let binding = Binding {
        summary: summary.binding.clone(),
        versions: CompilerVersions::CURRENT,
    };
    let obligations = match target {
        Target::Calls => replay::calls(v, f, b)?,
        Target::Repartition => replay::groups(v, f, b)?,
        Target::Fields { plan, spec } => source::fields(v, f, plan, spec, b)?
            .into_iter()
            .map(|p| (Point::Field(p.at), p))
            .collect(),
        Target::Store(location) => vec![replay::store(v, f, location, b)?],
    };
    if obligations.is_empty() {
        return Err(E::Unsupported);
    }
    Ok(Goal {
        binding,
        obligations,
    })
}

pub fn propose(g: &Goal, b: &mut LogicBudget) -> Result<Derivation, E> {
    let mut steps = Vec::new();
    for (point, obligation) in &g.obligations {
        let d = &obligation.required;
        charge(
            b,
            1 + d.flows.len()
                + d.frame.len()
                + d.accesses.len()
                + d.returned_buffers.len()
                + d.invalidated.len(),
        )?;
        for owner in d.flows.iter().filter_map(|f| f.destination.as_ref()) {
            charge(b, owner.groups.len())?;
            for g in owner.groups.values() {
                charge(b, g.cells.len())?;
            }
        }
        steps.push(Step {
            point: *point,
            delta: d.clone(),
        });
    }
    Ok(g.candidate(steps))
}

/// A field trace threads one footprint through all edits. Separate calls or
/// action groups each start at their own freshly reconstructed program point.
pub fn check(
    v: &VerificationPreview,
    f: VirFunctionId,
    target: Target<'_>,
    d: &Derivation,
    b: &mut LogicBudget,
) -> Result<Judgment, E> {
    let start = b.remaining();
    let g = goal(v, f, target, b)?;
    if g.binding != d.binding {
        return Err(E::Binding);
    }
    if !d.terms.is_empty() {
        return Err(E::Pure);
    }
    let mut endpoints = Vec::new();
    let mut cursor = None;
    for (index, (point, p)) in g.obligations.into_iter().enumerate() {
        let step = d.steps.get(index).ok_or(E::Missing(point))?;
        if step.point != point {
            return Err(E::Site(index));
        }
        let mut state = cursor.take().unwrap_or_else(|| p.input.clone());
        p.apply(&mut state, &step.delta, b)
            .map_err(|reason| E::Step { index, reason })?;
        if matches!(point, Point::Field(_)) {
            cursor = Some(state.clone());
        }
        endpoints.push((p.input, state));
    }
    if endpoints.len() != d.steps.len() {
        return Err(E::Unexpected(endpoints.len()));
    }
    charge(b, 1)?;
    Ok(Judgment {
        evidence: d.clone(),
        endpoints,
        logic_steps: start - b.remaining(),
    })
}

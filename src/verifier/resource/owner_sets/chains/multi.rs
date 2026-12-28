//! Several intrusive orders over the same local owners. Each action names
//! one hook, never a whole-object permission. Unlike single-list teardown,
//! every hook must be explicitly detached before its object's cleanup.
use super::super::fields::{self, Layout, Stamp};
use crate::verifier::resource::algebra::{self, ResourceFootprint};
mod context;
mod footprint;
use super::*;
pub use context::Hole;
pub(in crate::verifier::resource::owner_sets) use context::reorder;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hook {
    pub prev: VirFieldId,
    pub next: VirFieldId,
    pub initial: Lists,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Fill disjoint holes of one hook simultaneously, using each original run once.
    Replace {
        hook: u32,
        holes: Vec<Hole>,
    },
    Apply {
        hook: u32,
        action: Action,
    },
    /// Optional assertion, not a supplied membership fact.
    Require(Stamp),
    /// Must match the next actual whole-object cleanup. No implicit unlink.
    Release(Id),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub hooks: BTreeMap<u32, Hook>,
    pub steps: Vec<Step>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reclaimed {
    pub site: VirLocation,
    pub node: Id,
    pub hooks: BTreeMap<u32, Stamp>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    /// Single actions, in Apply order. Joint proofs carry their spec step index.
    pub actions: Vec<(u32, Observation)>,
    pub replacements: Vec<algebra::Step>,
    pub uses: Vec<fields::Use>,
    pub reclaimed: Vec<Reclaimed>,
    pub partition: Report,
    pub logic_steps: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Chain(super::Failure),
    Fields(fields::Failure),
    Hook(u32),
    Context(usize),
    Conservation(usize),
}
impl From<super::Failure> for Failure {
    fn from(e: super::Failure) -> Self {
        Self::Chain(e)
    }
}
impl From<fields::Failure> for Failure {
    fn from(e: fields::Failure) -> Self {
        Self::Fields(e)
    }
}

// This is a separate namespace from all hook-local list names. Only the
// initial acquisition and the per-node cleanup change whole membership.
const POOL: u32 = 0;

/// Validate the hook partition and all interleaved actions against one
/// original instruction stream. Empty and singleton lists are logical roles;
/// no runtime head metadata is inferred from a pair of null links.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    spec: &Spec,
    budget: &mut LogicBudget,
) -> Result<Checked, Failure> {
    walk(preview, function, plan, spec, budget, None)
}

// Observations stay private until the real partition replay below succeeds.
pub(in crate::verifier::resource) fn walk<'a>(
    preview: &'a VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    spec: &Spec,
    budget: &mut LogicBudget,
    mut frames: Option<&mut Vec<(&'a ResourceState, ResourceFootprint)>>,
) -> Result<Checked, Failure> {
    let start = budget.remaining();
    spend(budget, spec.steps.len())?;
    let (mut trace, element) = Trace::prefix(preview, function, budget)?;
    let layout = Layout::split(
        trace.memory,
        element,
        spec.hooks.iter().map(|(&key, h)| (key, [h.prev, h.next])),
        budget,
    )?;
    let cells = layout.cells();
    let ids = trace.pool(POOL)?;
    let mut book = layout.book(&ids, budget)?;
    let grouping = Grouping::Fields(POOL);
    let mut orders = BTreeMap::new();
    for (&hook, h) in &spec.hooks {
        h.initial.charge(budget)?;
        let pair = trace.pair(element, h.prev, h.next)?;
        trace.register(pair, &h.initial, grouping)?;
        for (&set, nodes) in &h.initial.chains {
            book.change(hook, Independent, Set(set), nodes, budget)?;
        }
        orders.insert(hook, (pair, h.initial.clone()));
    }
    let mut actions = Vec::new();
    let mut replacements = Vec::new();
    let mut uses = Vec::new();
    let mut reclaimed = Vec::new();
    if let Some(out) = &mut frames {
        out.push((
            trace.state(),
            footprint::capture(&trace, element, spec, &book, budget)?,
        ));
    }
    for (index, step) in spec.steps.iter().enumerate() {
        match *step {
            Step::Replace { hook, ref holes } => {
                let (pair, lists) = orders.get_mut(&hook).ok_or(Failure::Hook(hook))?;
                let edit = context::Edit {
                    index,
                    hook,
                    pair: *pair,
                    element,
                    layout: &layout,
                    spec,
                };
                let (proof, requests) =
                    edit.replace(holes, lists, &mut trace, &mut book, budget)?;
                replacements.push(proof);
                uses.extend(requests);
            }
            Step::Require(stamp) => book.require(stamp)?,
            Step::Apply { hook, action } => {
                let (pair, lists) = orders.get_mut(&hook).ok_or(Failure::Hook(hook))?;
                spend(budget, trace.size())?;
                let first = trace.requests.len();
                let observed = lists.apply(&mut trace, *pair, grouping, index, action)?;
                let requests = &trace.requests[first..];
                spend(budget, requests.len())?;
                let allowed = match action {
                    Action::Scan { set, .. } => [Set(set); 2],
                    Action::Splice { from, to, .. } => [from, to],
                };
                for request in requests {
                    uses.push(layout.usage(hook, allowed, request, &book)?);
                }
                if let (Action::Splice { from, to, .. }, Observation::Spliced { nodes, .. }) =
                    (action, &observed)
                {
                    trace.check_fields(&cells, budget)?;
                    book.change(hook, from, to, nodes, budget)?;
                }
                actions.push((hook, observed));
            }
            Step::Release(node) => {
                let site = trace.cleanup_site(node)?;
                trace.check_fields(&cells, budget)?;
                let hooks = book.reclaim(site, node, budget)?;
                for (_, lists) in orders.values_mut() {
                    if !lists.detached.remove(&node) {
                        return Err(super::Failure::Coverage.into());
                    }
                }
                trace.retire(POOL, node, &cells)?;
                reclaimed.push(Reclaimed { site, node, hooks });
            }
        }
        if let Some(out) = &mut frames {
            out.push((
                trace.state(),
                footprint::capture(&trace, element, spec, &book, budget)?,
            ));
        }
    }
    trace.exhausted()?;
    let partition = access::check(
        preview,
        function,
        plan,
        &trace.changes,
        &trace.requests,
        budget,
    )
    .map_err(super::Failure::Partition)?;
    Ok(Checked {
        actions,
        replacements,
        uses,
        reclaimed,
        partition,
        logic_steps: start - budget.remaining(),
    })
}

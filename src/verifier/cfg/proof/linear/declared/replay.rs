//! Check the induction step at EVERY frozen case. The first incoming edge
//! fixes the cut shape; later edges must establish it, not extend or join it.
use super::*;
use context::World;

pub(super) fn check(
    g: &Graph,
    d: &Guidance,
    start: usize,
    b: &mut LogicBudget,
) -> Result<(ir::Judgment, Judgment), E> {
    let prefix = ir::check::replay(&g.prefix, &d.prefix, b.remaining(), b, true)?;
    charge(b, d.tails.len())?;
    if d.tails != g.tails {
        return Err(E::Step {
            index: 0,
            reason: R::Site,
        });
    }
    if d.edges.len() != g.edges.len() {
        return Err(E::Step {
            index: g.events.len(),
            reason: R::Input,
        });
    }
    let mut edges = BTreeMap::new();
    for e in &d.edges {
        charge(
            b,
            1usize
                .saturating_add(e.owners.len())
                .saturating_add(e.moves.len()),
        )?;
        if edges.insert(e.from, e).is_some() {
            return Err(E::Step {
                index: e.step,
                reason: R::Input,
            });
        }
    }
    let first = World::initial(g.events.first().ok_or(E::Unsupported)?);
    let mut cuts = BTreeMap::from([((g.prefix.entry, 0), (Input::Entry, first))]);
    for route in &g.routes {
        let &(mut input, ref world) = cuts.get(&route.key).ok_or(E::Missing(route.steps.start))?;
        let mut current = world.clone();
        for index in route.steps.clone() {
            let s = d.steps.get(index).ok_or(E::Missing(index))?;
            if s.objective != g.objectives[index] {
                return Err(E::Step {
                    index,
                    reason: R::Site,
                });
            }
            if s.input != input {
                return Err(E::Step {
                    index,
                    reason: R::Input,
                });
            }
            current = apply(current, index, s, &g.events[index], &g.slots, b)?;
            input = Input::After(index);
        }
        for edge in &g.edges[route.edges.clone()] {
            let index = edge.step;
            let fail = |reason| E::Step { index, reason };
            let e = edges.remove(&edge.from).ok_or(fail(R::Input))?;
            if e != edge {
                return Err(fail(R::Site));
            }
            charge(b, 1 + current.weight())?;
            let next = current
                .clone()
                .at_cut(g.binders[&e.to], &e.moves)
                .map_err(fail)?;
            if let Some((_, expected)) = cuts.get(&e.to) {
                if *expected != next {
                    return Err(fail(R::Frame));
                }
            } else {
                cuts.insert(
                    e.to,
                    (
                        Input::Arm {
                            step: index,
                            arm: e.from.arm,
                        },
                        next,
                    ),
                );
            }
        }
    }
    if !edges.is_empty() || cuts.len() != g.routes.len() {
        return Err(E::Unsupported);
    }
    if d.steps.len() != g.events.len() {
        return Err(E::Unexpected(g.events.len()));
    }
    charge(b, 1)?;
    let calls = Judgment {
        evidence: Derivation {
            spec: Spec {
                slots: g.slots.clone(),
                script: g.objectives.iter().map(|x| x.action).collect(),
            },
            proof: ir::Derivation {
                binding: g.prefix.binding.clone(),
                terms: vec![],
                steps: d.steps.clone(),
            },
        },
        exits: g.exits,
        logic_steps: start - b.remaining(),
    };
    Ok((prefix, calls))
}

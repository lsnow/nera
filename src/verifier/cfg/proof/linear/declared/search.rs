//! Bounded producer only. Does not establish occupancy, authority or closure.
use super::*;
#[derive(Default, Clone)]
struct Names {
    managers: BTreeMap<Place, Authority>,
    held: BTreeMap<Place, Held>,
}
impl Names {
    fn propose(&mut self, i: usize, g: &Graph) -> Result<Rule, E> {
        let fail = |reason| E::Step { index: i, reason };
        let event = &g.events[i];
        Ok(match g.objectives[i].action {
            a @ (Action::Pack { into, .. } | Action::PackReturned { into, .. }) => {
                let id = match a {
                    Action::Pack { allocation, .. } => Id::vir_allocation_site(allocation),
                    Action::PackReturned { owner, .. } => owner,
                    _ => return Err(E::Schema),
                };
                self.managers.insert(
                    into,
                    Authority {
                        instance: i,
                        revision: i,
                    },
                );
                Rule::Seal(event.before.get(&id).ok_or(fail(R::Owner))?.binding)
            }
            Action::Unpack { manager } => {
                Rule::Extract(self.managers.remove(&manager).ok_or(fail(R::Authority))?)
            }
            Action::Pass { from, to } => {
                let h = self.held.remove(&from).ok_or(fail(R::Missing))?;
                self.held.insert(to, Held { bound: i, ..h });
                Rule::Move(h)
            }
            Action::Issue {
                manager,
                index,
                into,
            } => {
                let key = self.managers.get_mut(&manager).ok_or(fail(R::Authority))?;
                let open = *key;
                key.revision = i;
                self.held.insert(
                    into,
                    Held {
                        ticket: Ticket {
                            instance: open.instance,
                            index,
                            issued: i,
                        },
                        bound: i,
                    },
                );
                Rule::Insert { open, keep: vec![] }
            }
            Action::Recall { manager, from, .. } => {
                let key = self.managers.get_mut(&manager).ok_or(fail(R::Authority))?;
                let open = *key;
                key.revision = i;
                Rule::Remove {
                    open,
                    take: self.held.remove(&from).ok_or(fail(R::Missing))?,
                    keep: vec![],
                }
            }
            Action::Free => {
                let Effect::Free(id) = event.effect else {
                    return Err(E::Schema);
                };
                Rule::Release(event.before[&id].binding)
            }
            Action::Control => Rule::Control,
        })
    }
}
pub(super) fn propose(g: &Graph, b: &mut LogicBudget) -> Result<Guidance, E> {
    let prefix = ir::propose(&g.prefix, b)?;
    let mut steps = vec![];
    let mut entries = BTreeMap::from([((g.prefix.entry, 0), (Input::Entry, Names::default()))]);
    for r in &g.routes {
        let (mut input, mut names) = entries.get(&r.key).cloned().ok_or(E::Unsupported)?;
        for i in r.steps.clone() {
            charge(b, 1 + names.managers.len() + names.held.len())?;
            let rule = names.propose(i, g)?;
            steps.push(Step {
                input,
                objective: g.objectives[i],
                rule,
            });
            input = Input::After(i);
        }
        for edge in &g.edges[r.edges.clone()] {
            charge(
                b,
                1 + edge.moves.len() + edge.owners.len() + names.managers.len(),
            )?;
            if entries.contains_key(&edge.to) {
                continue;
            }
            let mut next = Names {
                managers: names.managers.clone(),
                held: BTreeMap::new(),
            };
            for m in next.managers.values_mut() {
                m.revision = g.binders[&edge.to];
            }
            for &(from, to) in &edge.moves {
                next.held
                    .insert(to, *names.held.get(&from).ok_or(E::Missing(edge.step))?);
            }
            entries.insert(
                edge.to,
                (
                    Input::Arm {
                        step: edge.step,
                        arm: edge.from.arm,
                    },
                    next,
                ),
            );
        }
    }
    charge(b, g.tails.len())?;
    Ok(Guidance {
        tails: g.tails.clone(),
        prefix,
        steps,
        edges: g.edges.clone(),
    })
}

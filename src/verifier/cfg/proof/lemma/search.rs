//! Optional, deterministic first fit over typed renamings. Proofs of the
//! declarations are separate inputs, never synthesized during checking.
use super::*;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proposal {
    pub steps: Vec<Step>,
    pub logic_steps: usize,
}

fn find(
    g: &Goal,
    q: &Statement,
    a: &mut Apply,
    b: &mut LogicBudget,
    accept: &mut impl FnMut(&Apply) -> Result<bool, E>,
) -> Result<bool, E> {
    charge(b, 1)?;
    let d = &g.library[a.lemma];
    let n = a.arguments.len();
    if let Some(&ty) = d.parameters.get(n) {
        for (i, &t) in q.parameters.iter().enumerate() {
            charge(b, 1)?;
            if t != ty || (matches!(ty, Sort::Address(_)) && i != n) {
                continue;
            }
            a.arguments.push(i);
            if find(g, q, a, b, accept)? {
                return Ok(true);
            }
            a.arguments.pop();
        }
        return Ok(false);
    }
    a.evidence.clear();
    for h in &d.requires {
        charge(b, q.requires.len())?;
        let actual = h
            .rename(|i| a.arguments.get(i).copied().ok_or(LogicError::Unbound))
            .map_err(|_| E::Schema)?;
        let Some(j) = q.requires.iter().position(|x| *x == actual) else {
            return Ok(false);
        };
        a.evidence.push(j);
    }
    let conclusion = a
        .bind(&g.library, &q.parameters, &q.requires, b)
        .map_err(|e| logic(e, |_| E::Schema))?;
    if conclusion == q.conclusion {
        accept(a)
    } else {
        Ok(false)
    }
}
pub fn propose(g: &Goal, b: &mut LogicBudget) -> Result<Proposal, E> {
    search(g, b, false)
}
/// Unlike the historical first-fit proposer, do not pick between competing
/// instantiations. Equivalent evidence for the same guard uses its first index.
pub fn propose_unique(g: &Goal, b: &mut LogicBudget) -> Result<Proposal, E> {
    search(g, b, true)
}
fn search(g: &Goal, b: &mut LogicBudget, unique: bool) -> Result<Proposal, E> {
    let start = b.remaining();
    let mut steps = vec![];
    for (i, (q, flow)) in g.targets.iter().enumerate() {
        for (lemma, d) in g.spec.library.iter().enumerate() {
            charge(b, 1)?;
            match (d, flow) {
                (Declaration::Spatial(id), Some(w)) if *id == w.helper => (),
                (Declaration::Equation(_), None) => (),
                _ => continue,
            }
            let mut application = Apply {
                lemma,
                arguments: vec![],
                evidence: vec![],
            };
            let mut found = None;
            let stop = find(g, q, &mut application, b, &mut |a| {
                if !unique {
                    return Ok(true);
                }
                if steps.len() > i {
                    return Err(E::Ambiguous {
                        target: i,
                        argument: None,
                    });
                }
                if let Some(first) = &found {
                    let first: &Apply = first;
                    let argument = first
                        .arguments
                        .iter()
                        .zip(&a.arguments)
                        .position(|(x, y)| x != y);
                    return Err(E::Ambiguous {
                        target: i,
                        argument,
                    });
                }
                found = Some(a.clone());
                Ok(false)
            })?;
            if let Some(application) = found.or_else(|| stop.then_some(application)) {
                if let Some(w) = flow {
                    charge(b, 1 + w.arguments.len() + w.frame.len())?;
                }
                steps.push(Step {
                    application,
                    flow: flow.clone(),
                });
                if stop {
                    break;
                }
            }
        }
        if steps.len() <= i {
            return Err(E::Application(i, LogicError::MissingWitness));
        }
    }
    Ok(Proposal {
        steps,
        logic_steps: start - b.remaining(),
    })
}

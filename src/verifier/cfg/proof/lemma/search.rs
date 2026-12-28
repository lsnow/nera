//! Optional, deterministic first fit over typed renamings. Proofs of the
//! declarations are separate inputs, never synthesized during checking.
use super::*;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proposal {
    pub steps: Vec<Step>,
    pub logic_steps: usize,
}

fn find(g: &Goal, q: &Statement, a: &mut Apply, b: &mut LogicBudget) -> Result<bool, E> {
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
            if find(g, q, a, b)? {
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
    Ok(conclusion == q.conclusion)
}
pub fn propose(g: &Goal, b: &mut LogicBudget) -> Result<Proposal, E> {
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
            if find(g, q, &mut application, b)? {
                if let Some(w) = flow {
                    charge(b, 1 + w.arguments.len() + w.frame.len())?;
                }
                steps.push(Step {
                    application,
                    flow: flow.clone(),
                });
                break;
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

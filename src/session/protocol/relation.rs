//! Erase an already checked representation to a nominal, first-order product.
//! The only protocol-specific translation is here, at issuance. Clients match
//! applications and bind variables; they do not interpret representation roles.
use super::*;
pub(crate) mod product;
use crate::{
    InterfaceFunction, InterfaceType as Ty, PublicModuleSummary, VirUnit,
    interface_contract::{EffectTarget, ObservedEffects},
    predicate_logic::protocol::{Atom as Private, Position, Role},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sort {
    Storage(Key),
    Name,
}
/// `None` denotes the original whole owner. Other symbols are local to
/// `Relation::declaration`. Variables are numbered in canonical binder order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Application {
    pub predicate: Option<String>,
    pub position: Position,
    pub arguments: Vec<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub guard: Option<(usize, bool)>,
    pub exists: Vec<Sort>,
    pub ensures: Vec<Application>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub declaration: Key,
    pub signature: InterfaceFunction,
    pub effects: ObservedEffects,
    pub parameters: Vec<Sort>,
    pub requires: Vec<Application>,
    pub outcomes: Vec<Outcome>,
}

/// Call ordinals and existential variable numbers, not private allocation IDs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instantiation {
    pub target: Key,
    pub arm: Option<usize>,
    pub outcome: usize,
    pub variables: Vec<(usize, usize)>,
    pub consumed: Vec<(usize, Position)>,
    pub frame: Vec<(usize, Position)>,
}

impl Relation {
    pub(crate) fn cost(&self) -> usize {
        let product = |xs: &[Application]| xs.iter().map(|x| 1 + x.arguments.len()).sum::<usize>();
        1 + self.signature.parameters.len()
            + self.parameters.len()
            + product(&self.requires)
            + self
                .outcomes
                .iter()
                .map(|o| 1 + o.exists.len() + product(&o.ensures))
                .sum::<usize>()
    }
}

pub(crate) fn project_relations(
    unit: &VirUnit,
    summary: &PublicModuleSummary,
    functions: &BTreeMap<crate::VirFunctionId, crate::FunctionVerification>,
    b: &mut LogicBudget,
) -> Result<BTreeMap<Key, Relation>, Failure> {
    use Role::*;
    let Some(p) = &unit.specs.protocol else {
        return Ok(BTreeMap::new());
    };
    let bad = Failure::Unsupported;
    let module = &summary.module().identity;
    let declaration = Key::Named {
        module: module.clone(),
        name: p.name.clone(),
    };
    let mut types = summary.opaque_types().iter();
    let nominal = types.next().ok_or(Failure::Unsupported)?;
    if types.next().is_some()
        || !p.complete()
        || summary.module().functions.len() != p.operations.len()
    {
        return Err(bad);
    }
    let mut out = BTreeMap::new();
    for f in &summary.module().functions {
        let key = &f.identity;
        let err = || Failure::Projection(Box::new(key.clone()));
        let Key::Named { name, .. } = key else {
            return Err(err());
        };
        let symbol = format!("{}::{name}", module.path.join("::"));
        let id = unit
            .runtime
            .functions
            .iter()
            .find(|g| g.name == symbol)
            .ok_or_else(err)?
            .id;
        let op = p
            .operations
            .iter()
            .find(|o| o.function == id)
            .ok_or_else(err)?;
        let c = summary.contracts().functions.get(key).ok_or_else(err)?;
        // Reproject from this verification, including at final link: do not
        // install the issuer's effect set as a premise about the actual call.
        let body = functions.get(&id).ok_or_else(err)?.summary();
        if body.state != crate::verifier::summary::SummaryState::Closed
            || !body.audit_complete
            || !body.link_requirements.is_empty()
        {
            return Err(err());
        }
        let abi = &unit.runtime.abis.function(id).ok_or_else(err)?.signature;
        let e = crate::interface_contract::project_direct_effects(
            &body.effects,
            abi.parameters(),
            abi.results(),
        )
        .map_err(|_| err())?;
        if !c.requires.is_empty()
            || !c.ensures.is_empty()
            || c.reads.is_some()
            || c.writes.is_some()
            || !c.predicates.is_empty()
            || !c.entry_trust.is_empty()
            || c.sealed_slice.is_some()
            || !e.may_free.is_empty()
            || !e.may_read.is_empty()
        {
            return Err(err());
        }
        let mut flag = None;
        let mut writes = std::collections::BTreeSet::new();
        if op.requires.is_empty() {
            writes.insert(EffectTarget::Fresh);
        }
        for (i, t) in f.parameters.iter().enumerate() {
            match t {
                Ty::Bool if flag.is_none() => flag = Some(i),
                Ty::Own(t) if **t == Ty::Nominal(nominal.clone()) => (),
                Ty::Reference {
                    pointee,
                    mutability: crate::HirMutability::Mutable,
                } if **pointee == Ty::Nominal(nominal.clone()) => {
                    writes.insert(EffectTarget::Parameter(i as u32));
                }
                Ty::Integer(crate::HirIntegerType::U64) => (),
                _ => return Err(err()),
            }
        }
        if e.may_write != writes {
            return Err(err());
        }
        // Storage, seal and registration are separate binders. Re-use of a
        // variable means equality, never equality of the carrier word.
        let sorts = [Sort::Storage(nominal.clone()), Sort::Name, Sort::Name];
        let product = |atoms: &[Private]| {
            let mut xs = atoms
                .iter()
                .map(|a| {
                    let (predicate, n) = match a.role {
                        Original => (None, 1),
                        Empty => (Some(p.states[0].clone()), 2),
                        Registered => (Some(p.states[1].clone()), 3),
                        Fragment => (Some(p.fragment.clone()), 3),
                    };
                    Application {
                        predicate,
                        position: a.position,
                        arguments: (0..n).collect(),
                    }
                })
                .collect::<Vec<_>>();
            xs.sort_by_key(|a| a.position);
            xs
        };
        let requires = product(&op.requires);
        let ensures = product(&op.ensures);
        let width = |xs: &[Application]| xs.iter().map(|a| a.arguments.len()).max().unwrap_or(0);
        let n = width(&requires);
        let exists = sorts[n..width(&ensures).max(n)].to_vec();
        // Each implementation exit has already been proved, independently of
        // actual arguments. Keep a total partition even for identical results.
        let branch = |guard| Outcome {
            guard,
            exists: exists.clone(),
            ensures: ensures.clone(),
        };
        let outcomes = match flag {
            None => vec![branch(None)],
            Some(i) => vec![branch(Some((i, false))), branch(Some((i, true)))],
        };
        let relation = Relation {
            declaration: declaration.clone(),
            signature: f.clone(),
            effects: e,
            parameters: sorts[..n].to_vec(),
            requires,
            outcomes,
        };
        spend(b, relation.cost())?;
        if out.insert(key.clone(), relation).is_some() {
            return Err(err());
        }
    }
    spend(b, 1)?;
    Ok(out)
}

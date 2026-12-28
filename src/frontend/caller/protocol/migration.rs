//! Second import dispatch, over typed resource flows rather than exit tags.
//! The production resolver still decides admission (contracts, effects,
//! aliases and all scalar checks). Never repair an unrecognized import.
use super::*;
use crate::{
    predicate_logic::LogicBudget,
    session::protocol::{
        self as public, Branch, Case, Failure, Flow, Operation, Output as Delivery, Report,
        Resource, Slot,
    },
};
use std::result::Result as StdResult;
#[cfg(test)]
mod tests;

pub(crate) fn replay(
    input: &CompilationInput,
    authorized: &BTreeMap<String, ImportAssumption>,
    budget: &mut LogicBudget,
) -> StdResult<(CallerProof, Report), Failure> {
    let start = budget.remaining();
    public::spend(budget, 1)?;
    let mut projected = Err(Failure::Caller);
    let path = input.logical_name().replace('/', "::");
    let proof = verify_using(
        input,
        &path,
        authorized,
        &mut ModuleDiagnostic::new(ModuleReason::Unsupported),
        false,
        |imports| {
            projected = imports.migrate(authorized, budget, false);
            projected
                .as_ref()
                .map(|_| ())
                .map_err(|_| reject("protocol comparison failed"))
        },
    );
    let operations = projected?;
    let proof = proof.map_err(|_| Failure::Caller)?;
    let calls = proof.0.len();
    Ok((
        proof,
        Report {
            relations: BTreeMap::new(),
            applications: vec![],
            operations,
            calls,
            logic_steps: start - budget.remaining(),
        },
    ))
}

#[derive(PartialEq, Eq)]
enum Recipe {
    Pending,
    Word(Option<public::Computation>),
    Linear(usize, Action),
    Data(data::Operation),
}
impl Imports {
    pub(in crate::frontend::caller) fn migrate(
        &mut self,
        authorized: &BTreeMap<String, ImportAssumption>,
        budget: &mut LogicBudget,
        install: bool,
    ) -> StdResult<BTreeMap<Key, Operation>, Failure> {
        use std::mem::take;
        let count =
            self.pending.len() + self.actions.len() + self.words.len() + self.data.operations.len();
        let mut expected = BTreeMap::new();
        for (key, local) in take(&mut self.pending) {
            expected.insert(key, (local, Recipe::Pending));
        }
        for (name, (key, i, a)) in take(&mut self.actions) {
            expected.insert(key, (name, Recipe::Linear(i, a)));
        }
        for (name, (key, relation)) in take(&mut self.words) {
            expected.insert(key, (name, Recipe::Word(relation)));
        }
        for (name, op) in take(&mut self.data.operations) {
            expected.insert(op.target.clone(), (name, Recipe::Data(op)));
        }
        if expected.len() != count {
            return Err(Failure::Unsupported);
        }
        let mut out = BTreeMap::new();
        for (key, (local, original)) in expected {
            let Key::Named { module, .. } = &key else {
                return Err(Failure::Unsupported);
            };
            let m = authorized
                .get(&module.path.join("::"))
                .ok_or(Failure::Unsupported)?;
            let f = m
                .summary
                .module()
                .functions
                .iter()
                .find(|f| f.identity == key)
                .ok_or(Failure::Unsupported)?;
            let mut op = public::project(
                &m.summary,
                f,
                m.exits.get(&key).copied(),
                m.effects.get(&key).ok_or(Failure::Unsupported)?,
                budget,
            )?;
            op.bind_computation(f, m.computations.get(&key), budget)?;
            let proposed = self
                .recipe(&op, f, m)
                .filter(|new| {
                    if original == Recipe::Pending {
                        install
                    } else {
                        new == &original
                    }
                })
                .ok_or_else(|| Failure::Disagreement(Box::new(key.clone())))?;
            out.insert(key.clone(), op);
            match if install { proposed } else { original } {
                Recipe::Pending => return Err(Failure::Unsupported),
                Recipe::Word(relation) => {
                    self.words.insert(local, (key, relation));
                }
                Recipe::Linear(i, a) => {
                    self.actions.insert(local, (key, i, a));
                }
                Recipe::Data(op) => {
                    self.data.operations.insert(local, op);
                }
            }
        }
        Ok(out)
    }

    fn resource(&self, r: &Resource) -> Option<usize> {
        use Resource::*;
        let (nominal, predicate) = match r {
            Owner { nominal, predicate } | Loan { nominal, predicate } => {
                (nominal, Some(predicate))
            }
            Package(k) | Tree(k) | Segment(k) | Detached(k) => (k, None),
            MutableRecord(_) => return None,
        };
        self.protocols.iter().position(|p| {
            &p.nominal == nominal
                && match predicate {
                    Some(k) => p.predicate.is_some() && &p.key == k,
                    None => p.predicate.is_none(),
                }
        })
    }
    fn product(&self, outputs: &[Delivery]) -> Option<usize> {
        let [a, b] = outputs else { return None };
        self.products.iter().position(|(key, fields)| {
            [a, b].into_iter().enumerate().all(|(i, output)| {
                let Slot::Field {
                    product,
                    ordinal,
                    name,
                } = &output.slot
                else {
                    return false;
                };
                key == product
                    && *ordinal == i
                    && fields[i].0 == *name
                    && self.resource(&output.resource) == Some(fields[i].1)
            })
        })
    }
    fn recipe(
        &self,
        op: &Operation,
        f: &InterfaceFunction,
        m: &ImportAssumption,
    ) -> Option<Recipe> {
        use Flow::*;
        use Resource::*;
        let arg = |i| op.inputs.get(&i);
        let first = || self.resource(arg(0)?);
        let linear = |action| Some(Recipe::Linear(first()?, action));
        let data = |shape| {
            self.data
                .typed_operation(f, m, &self.protocols, shape)
                .map(Recipe::Data)
        };
        let [
            Branch {
                case: Case::Normal,
                flows,
            },
        ] = op.branches.as_slice()
        else {
            return extraction(op).then_some(Recipe::Linear(first()?, Action::SegmentExtract));
        };
        match flows.as_slice() {
            [] if op.inputs.is_empty()
                && op.computation.as_ref().is_none_or(|c| c.signature(f)) =>
            {
                Some(Recipe::Word(op.computation.clone()))
            }
            [Release(0)] => linear(match arg(0)? {
                Owner { .. } => Action::Consume,
                Segment(_) => Action::SegmentRelease(f.parameters.len().checked_sub(1)?),
                Package(_) | Tree(_) => Action::PackageRelease,
                _ => return None,
            }),
            [Restore { parameter: 0, view }] => match (arg(0)?, *view, &f.result) {
                (MutableRecord(_), false, _) => data(data::Shape::Storage),
                (Loan { .. }, false, Ty::Unit) => linear(Action::Restore),
                (Loan { .. }, false, Ty::Nominal(_)) => data(data::Shape::Buffer),
                (Loan { .. }, false, _) => data(data::Shape::Value),
                (Loan { .. }, true, _)
                    if matches!(f.parameters.get(1), Some(Ty::Integer(I::Usize))) =>
                {
                    let [clause] = m
                        .summary
                        .contracts()
                        .functions
                        .get(&f.identity)?
                        .requires
                        .as_slice()
                    else {
                        return None;
                    };
                    linear(Action::View(clause.usize_parameter_limit()?.1))
                }
                (Loan { .. }, true, _) => data(data::Shape::View),
                _ => None,
            },
            [Release(0), Deliver { inputs, outputs }] if inputs.is_empty() => {
                let [
                    Delivery {
                        resource: r @ Owner { .. },
                        slot: Slot::Result,
                        root: None,
                    },
                ] = outputs.as_slice()
                else {
                    return None;
                };
                linear(Action::Replace(self.resource(r)?))
            }
            [Deliver { inputs, outputs }] => {
                let dest = &outputs.first()?.resource;
                let id = self.resource(dest)?;
                match (inputs.as_slice(), outputs.as_slice()) {
                    (
                        [],
                        [
                            Delivery {
                                slot: Slot::Result,
                                root: None,
                                ..
                            },
                        ],
                    ) => Some(Recipe::Linear(
                        id,
                        match dest {
                            Owner { .. } => Action::Create,
                            Package(_) | Segment(_) | Tree(_) => Action::PackageCreate,
                            _ => return None,
                        },
                    )),
                    ([], [_, _]) if matches!(dest, Tree(_)) => {
                        Some(Recipe::Linear(id, Action::TreePair(self.product(outputs)?)))
                    }
                    (
                        [0],
                        [
                            Delivery {
                                slot: Slot::Result,
                                root,
                                ..
                            },
                        ],
                    ) => linear(match (arg(0)?, dest, root) {
                        (Package(_), Package(_), None) => Action::PackageMove(id),
                        (Segment(_), Segment(_), Some(0)) => Action::SegmentReturn,
                        (Tree(_), Tree(_), Some(0)) => Action::TreeReturn,
                        _ => return None,
                    }),
                    ([0], [_, _]) if matches!(arg(0)?, Package(_)) => {
                        linear(Action::PackageSplit(self.product(outputs)?))
                    }
                    (
                        [0, 1],
                        [
                            Delivery {
                                slot: Slot::Result,
                                root,
                                ..
                            },
                        ],
                    ) => linear(match (arg(0)?, arg(1)?, dest, root) {
                        (Package(_), second @ Package(_), Package(_), None) => {
                            Action::PackageMerge {
                                second: self.resource(second)?,
                                dest: id,
                            }
                        }
                        (Segment(_), Detached(_), Segment(_), Some(0)) => Action::SegmentInsert,
                        _ => return None,
                    }),
                    ([0, 1], [a, b])
                        if a.root == Some(0) && b.root == Some(1) && matches!(dest, Tree(_)) =>
                    {
                        linear(Action::TreeTransfer(self.product(outputs)?))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn extraction(op: &Operation) -> bool {
    let [miss, hit] = op.branches.as_slice() else {
        return false;
    };
    let Some(Resource::Segment(key)) = op.inputs.get(&0) else {
        return false;
    };
    let root = |slot| Delivery {
        slot,
        resource: Resource::Segment(key.clone()),
        root: Some(0),
    };
    let one = |outputs| Flow::Deliver {
        inputs: vec![0],
        outputs,
    };
    miss.case == Case::Miss
        && hit.case == Case::Hit
        && miss.flows == [one(vec![root(Slot::Result)])]
        && hit.flows
            == [one(vec![
                root(Slot::Remainder),
                Delivery {
                    slot: Slot::Member,
                    resource: Resource::Detached(key.clone()),
                    root: None,
                },
            ])]
}

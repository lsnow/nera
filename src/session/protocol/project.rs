//! Project only operations already admitted by the typed import checks.
//! Signature and nominal contracts locate the roles. The independently
//! issued disposition must agree; in particular it is never inferred from
//! may_write/may_free. No rule here can grant an import by itself.
use super::*;
use crate::{
    HirMutability::Mutable,
    HirSpecContractPosition as Side, InterfaceBinder as Binder, InterfaceFunction,
    InterfaceType as Ty, PublicModuleSummary,
    interface_contract::{EffectTarget, ObservedEffects, SealedExit as Exit},
};
use Flow::*;
use Resource::*;
#[cfg(test)]
mod tests;

pub(crate) fn project(
    summary: &PublicModuleSummary,
    f: &InterfaceFunction,
    exit: Option<Exit>,
    effects: &ObservedEffects,
    b: &mut LogicBudget,
) -> Result<Operation, Failure> {
    let fail = || Failure::Projection(Box::new(f.identity.clone()));
    spend(b, 1)?;
    spend(b, f.parameters.len())?;
    let op = describe(summary, f, exit).ok_or_else(fail)?;
    if !direct_signature(&op, f, effects) {
        return Err(fail());
    }
    for branch in &op.branches {
        spend(b, 1 + branch.flows.len())?;
        if !conserved(&op, branch, effects) {
            return Err(fail());
        }
    }
    let output = op.buffers.iter().any(|s| matches!(s, Buffer::Result(_)));
    let known =
        |target: &EffectTarget| match target {
            EffectTarget::Parameter(i) => op.inputs.contains_key(&(*i as usize))
                || op.buffers.iter().any(
                    |arg| matches!(arg,Buffer::Argument{parameter,..} if *parameter==*i as usize),
                ),
            EffectTarget::ResultBuffer(i) => *i == 0 && output,
            EffectTarget::Fresh => op.branches.iter().all(|arm| {
                arm.flows
                    .iter()
                    .any(|flow| matches!(flow,Deliver{inputs,..} if inputs.is_empty()))
            }),
        };
    if output != effects.may_write.contains(&EffectTarget::ResultBuffer(0))
        || !effects.may_read.union(&effects.may_write).all(known)
    {
        return Err(fail());
    }
    Ok(op)
}

// Complement the nominal flow check with the scalar coordinates and exact
// effects of the direct segment ABI. Do not classify an import by effects.
fn direct_signature(op: &Operation, f: &InterfaceFunction, e: &ObservedEffects) -> bool {
    use EffectTarget::{Fresh, Parameter as Input, ResultBuffer};
    let trees = op.branches.iter().flat_map(|arm| &arm.flows).any(|flow| {
        matches!(flow,
            Deliver { outputs, .. } if outputs.iter().any(|o| matches!(o.resource, Tree(_)))
        )
    });
    if trees || matches!(op.inputs.get(&0), Some(Tree(_))) {
        use crate::HirIntegerType::U64;
        let touches = |target| e.may_read.union(&e.may_write).all(|x| *x == target);
        return match (f.parameters.as_slice(), &f.result) {
            ([], Ty::Own(_)) => e.may_free.is_empty() && touches(Fresh),
            ([], Ty::Nominal(_)) => {
                e.may_free.is_empty()
                    && e.may_write == [Fresh, ResultBuffer(0)].into()
                    && e.may_read.iter().all(|x| *x == Fresh)
            }
            ([Ty::Own(_)], Ty::Integer(U64)) => {
                e.may_free == [Input(0)].into() && touches(Input(0))
            }
            (
                [
                    Ty::Own(t),
                    Ty::RawPointer { pointee: end, .. },
                    Ty::RawPointer { pointee: prior, .. },
                    Ty::Integer(U64),
                    Ty::Integer(U64),
                ],
                Ty::Own(dest),
            ) => {
                t == dest
                    && t == end
                    && t == prior
                    && e.may_free.is_empty()
                    && e.may_write.is_empty()
                    && touches(Input(0))
            }
            ([Ty::Own(a), Ty::Own(b)], Ty::Nominal(_)) => {
                a == b
                    && e.may_free.is_empty()
                    && e.may_read == [Input(0), Input(1)].into()
                    && e.may_write == [Input(0), Input(1), ResultBuffer(0)].into()
            }
            _ => false,
        };
    }
    let Some(Segment(_)) = op.inputs.get(&0) else {
        // A newly constructed segment has no scalar inputs either.
        return !op.branches.iter().flat_map(|arm| &arm.flows).any(|flow| matches!(flow,
            Deliver { inputs, outputs } if inputs.is_empty() && !f.parameters.is_empty() && outputs.iter().any(|o| matches!(o.resource, Segment(_)))
        ));
    };
    let [Ty::Own(root), rest @ ..] = f.parameters.as_slice() else {
        return false;
    };
    let coordinate = |ty: &Ty| matches!(ty,Ty::RawPointer {pointee,..} if pointee == root);
    match (&f.result, rest) {
        (Ty::Integer(crate::HirIntegerType::U64), coords) => {
            matches!(coords.len(), 1 | 2)
                && coords.iter().all(coordinate)
                && e.may_free == [Input(0)].into()
        }
        (Ty::Own(dest), [Ty::Integer(crate::HirIntegerType::U64)]) => {
            dest == root
                && op.branches.len() == 2
                && e.may_read == [Input(0)].into()
                && e.may_write == [Input(0)].into()
        }
        (Ty::Own(dest), [Ty::Own(item)]) => {
            dest == root
                && item == root
                && op.inputs.len() == 2
                && e.may_read == [Input(0)].into()
                && e.may_write == [Input(0), Input(1)].into()
        }
        (Ty::Own(dest), [end, prior, Ty::Integer(crate::HirIntegerType::U64)]) => {
            dest == root
                && coordinate(end)
                && coordinate(prior)
                && op.branches.len() == 1
                && e.may_write.is_empty()
        }
        _ => false,
    }
}

fn describe(
    summary: &PublicModuleSummary,
    f: &InterfaceFunction,
    exit: Option<Exit>,
) -> Option<Operation> {
    let declarations = summary.contracts();
    let c = declarations.functions.get(&f.identity)?;
    let nominal = |ty: &Ty| match ty {
        Ty::Nominal(k) => Some(k.clone()),
        _ => None,
    };
    let sealed = |key: &Key, side: Side, resource: Binder| {
        let mut uses = c
            .predicates
            .iter()
            .filter(|p| p.side == side && p.resources == [resource]);
        let pred = &uses.next()?.predicate;
        (uses.next().is_none()
            && summary.opaque_types().contains(key)
            && declarations.predicates.get(pred)? == &[Ty::Nominal(key.clone())])
            .then(|| pred.clone())
    };
    let structured = |k: &Key| {
        if !summary.opaque_types().contains(k) {
            return None;
        }
        match (
            declarations.packages.contains(k),
            declarations.segments.contains(k),
            declarations.trees.contains(k),
        ) {
            (true, false, false) => Some(Package(k.clone())),
            (false, true, false) => Some(Segment(k.clone())),
            (false, false, true) => Some(Tree(k.clone())),
            _ => None,
        }
    };
    let mut inputs = BTreeMap::new();
    let mut buffers = vec![];
    for (parameter, ty) in f.parameters.iter().enumerate() {
        let role = match ty {
            Ty::Own(inner) => {
                let key = nominal(inner)?;
                if c.predicates.is_empty() {
                    match structured(&key)? {
                        Segment(_) if parameter == 1 && exit == Some(Exit::SegmentInserted) => {
                            Detached(key)
                        }
                        r @ (Tree(_) | Segment(_)) => r,
                        _ => return None,
                    }
                } else {
                    Owner {
                        predicate: sealed(
                            &key,
                            Side::Requires,
                            Binder::Parameter(parameter.try_into().ok()?),
                        )?,
                        nominal: key,
                    }
                }
            }
            Ty::Reference {
                pointee,
                mutability: Mutable,
            } => {
                let key = nominal(pointee)?;
                if c.predicates.is_empty() {
                    MutableRecord(key)
                } else {
                    let binder = Binder::Parameter(parameter.try_into().ok()?);
                    let predicate = sealed(&key, Side::Requires, binder)?;
                    if predicate != sealed(&key, Side::Ensures, binder)? {
                        return None;
                    }
                    Loan {
                        nominal: key,
                        predicate,
                    }
                }
            }
            Ty::Nominal(key) => {
                buffers.push(Buffer::Argument {
                    parameter,
                    ty: key.clone(),
                });
                if !declarations.packages.contains(key) {
                    continue;
                }
                structured(key)?
            }
            Ty::Integer(_) | Ty::Bool | Ty::RawPointer { .. } => continue,
            _ => return None,
        };
        inputs.insert(parameter, role);
    }
    let mut results = Vec::new();
    match &f.result {
        Ty::Own(inner) => {
            let key = nominal(inner)?;
            let role = if c.predicates.is_empty() {
                structured(&key)?
            } else {
                Owner {
                    predicate: sealed(&key, Side::Ensures, Binder::Result)?,
                    nominal: key,
                }
            };
            results.push(Output {
                resource: role,
                slot: Slot::Result,
                root: None,
            });
        }
        Ty::Nominal(key) => {
            buffers.push(Buffer::Result(key.clone()));
            if let Some(parts) = declarations.products.get(key) {
                for (ordinal, (name, k)) in parts.iter().enumerate() {
                    results.push(Output {
                        resource: structured(k)?,
                        slot: Slot::Field {
                            product: key.clone(),
                            ordinal,
                            name: name.clone(),
                        },
                        root: None,
                    });
                }
            } else if declarations.packages.contains(key) {
                results.push(Output {
                    resource: structured(key)?,
                    slot: Slot::Result,
                    root: None,
                });
            } else if exit != Some(Exit::InitializedResult) {
                return None;
            }
        }
        Ty::Reference {
            mutability: Mutable,
            ..
        } if exit == Some(Exit::InputView) => {}
        Ty::Integer(_) | Ty::Bool | Ty::Unit => {}
        _ => return None,
    }
    if inputs.keys().copied().ne(0..inputs.len()) {
        return None;
    }
    let args: Vec<_> = inputs.values().cloned().collect();
    let output: Vec<_> = results.iter().map(|r| r.resource.clone()).collect();
    // Only logical alternatives escape. The private proofs of extraction,
    // packing, induction, and conditional tree transfer are not public guards.
    let one = |flows| {
        vec![Branch {
            case: Case::Normal,
            flows,
        }]
    };
    let deliver = |sources, outputs| Deliver {
        inputs: sources,
        outputs,
    };
    let branches = match (exit, args.as_slice(), output.as_slice()) {
        (None, [], []) if buffers.is_empty() => one(vec![]),
        // Derive the joint flow from nominal resources and compare the
        // issued V4 encoding. Neither a tag nor may_free supplies a role.
        (_, src, dst) if src.iter().chain(dst).any(|r| matches!(r, Package(_))) => {
            if !src.iter().chain(dst).all(|r| matches!(r, Package(_)))
                || src.len() != f.parameters.len()
                || exit != Some(Exit::package(src.len(), dst.len())?)
                || !crate::interface_contract::plain_signature(f, c)
            {
                return None;
            }
            if dst.is_empty() {
                if f.result != Ty::Integer(crate::HirIntegerType::U64) {
                    return None;
                }
                one((0..src.len()).map(Release).collect())
            } else {
                if !matches!(f.result, Ty::Nominal(_)) {
                    return None;
                }
                one(vec![deliver((0..src.len()).collect(), results)])
            }
        }
        (Some(Exit::FreshOwner), [], [Owner { .. }])
        | (Some(Exit::TreeCreated), [], [Tree(_)])
        | (Some(Exit::SegmentCreated), [], [Segment(_)]) => one(vec![deliver(vec![], results)]),
        (Some(Exit::TreePairCreated), [], [Tree(a), Tree(b)]) if a == b => {
            one(vec![deliver(vec![], results)])
        }
        (Some(Exit::ReplacedInput), [Owner { .. }], [Owner { .. }]) => {
            one(vec![Release(0), deliver(vec![], results)])
        }
        (Some(Exit::ReleasedInput), [Owner { .. }], [])
        | (Some(Exit::SegmentReleased), [Segment(_)], [])
        | (Some(Exit::TreeReleased), [Tree(_)], []) => one(vec![Release(0)]),
        (Some(Exit::InitializedInput), [MutableRecord(_)], [])
        | (Some(Exit::LiveInput | Exit::InitializedResult | Exit::InputView), [Loan { .. }], []) => {
            let view = exit == Some(Exit::InputView);
            if view != c.sealed_slice.is_some()
                || view != matches!(f.result, Ty::Reference { .. })
                || (exit == Some(Exit::InitializedResult)) != matches!(f.result, Ty::Nominal(_))
            {
                return None;
            }
            one(vec![Restore { parameter: 0, view }])
        }
        (Some(Exit::SegmentReturned), [Segment(a)], [Segment(b)])
        | (Some(Exit::TreeReturned), [Tree(a)], [Tree(b)])
            if a == b =>
        {
            results[0].root = Some(0);
            one(vec![deliver(vec![0], results)])
        }
        (Some(Exit::TreeTransferred), [Tree(a), Tree(b)], [Tree(x), Tree(y)])
            if a == b && a == x && b == y =>
        {
            results[0].root = Some(0);
            results[1].root = Some(1);
            one(vec![deliver(vec![0, 1], results)])
        }
        (Some(Exit::SegmentInserted), [Segment(a), Detached(b)], [Segment(x)])
            if a == b && a == x =>
        {
            results[0].root = Some(0);
            one(vec![deliver(vec![0, 1], results)])
        }
        (Some(Exit::SegmentExtracted), [Segment(a)], [Segment(b)]) if a == b => {
            results[0].root = Some(0);
            let miss = Branch {
                case: Case::Miss,
                flows: vec![deliver(vec![0], results.clone())],
            };
            results[0].slot = Slot::Remainder;
            results.push(Output {
                slot: Slot::Member,
                resource: Detached(a.clone()),
                root: None,
            });
            vec![
                miss,
                Branch {
                    case: Case::Hit,
                    flows: vec![deliver(vec![0], results)],
                },
            ]
        }
        _ => return None,
    };
    Some(Operation {
        computation: None,
        inputs,
        buffers,
        branches,
    })
}

// Each logical source is accounted for once per arm. Result storage never
// appears as a source. A joint delivery spends its inputs once in total.
fn conserved(op: &Operation, branch: &Branch, e: &ObservedEffects) -> bool {
    use std::collections::BTreeSet;
    let mut used = BTreeSet::new();
    let mut released = BTreeSet::new();
    let mut slots = BTreeSet::new();
    for flow in &branch.flows {
        match flow {
            Release(i) => {
                if !used.insert(*i)
                    || !matches!(
                        op.inputs.get(i),
                        Some(Owner { .. } | Tree(_) | Segment(_) | Package(_))
                    )
                {
                    return false;
                }
                released.insert(EffectTarget::Parameter(*i as u32));
            }
            Restore { parameter, view } => {
                let suitable = match op.inputs.get(parameter) {
                    Some(Loan { .. }) => true,
                    Some(MutableRecord(_)) => !*view,
                    _ => false,
                };
                if !used.insert(*parameter) || !suitable {
                    return false;
                }
            }
            Deliver { inputs, outputs } => {
                if outputs.is_empty()
                    || inputs.iter().any(|i| {
                        !used.insert(*i)
                            || !matches!(
                                op.inputs.get(i),
                                Some(
                                    Owner { .. } | Package(_) | Tree(_) | Segment(_) | Detached(_)
                                )
                            )
                    })
                {
                    return false;
                }
                let mut roots = BTreeSet::new();
                for output in outputs {
                    if !slots.insert(&output.slot) {
                        return false;
                    }
                    if let Some(i) = output.root
                        && (!inputs.contains(&i)
                            || !roots.insert(i)
                            || op.inputs.get(&i) != Some(&output.resource))
                    {
                        return false;
                    }
                }
            }
        }
    }
    used.iter().eq(op.inputs.keys()) && released == e.may_free
}

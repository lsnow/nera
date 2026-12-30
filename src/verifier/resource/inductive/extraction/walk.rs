//! One linear SSA traversal for both directions of a segment cut. Callers
//! supply checked constructor premises. A route must discharge every owner
//! and every changed incidence; event counts are not a proof of either.
use super::*;
use crate::VirBasicBlock;

pub(super) struct Traversal<K> {
    pub routes: Vec<plan::Route<K>>,
    pub descent: Option<VirLocation>,
}

pub(super) fn prove<K: Copy>(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    layout: &Layout,
    premises: impl IntoIterator<Item = (K, Frame, Vec<Term>)>,
    budget: &mut LogicBudget,
    mut check_site: impl FnMut(VirLocation) -> bool,
    mut visit: impl FnMut(K, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Traversal<K>, Error> {
    charge(budget, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut covered = BTreeSet::new();
    let mut descent = None;
    let mut routes = vec![];
    for (guard, mut frame, mut args) in premises {
        let mut probe = None;
        let mut questions = step::Questions::default();
        let mut accesses = vec![];
        let mut stores = vec![];
        let mut path = vec![];
        let mut block = *blocks.get(&f.entry).ok_or(Error::Profile)?;
        let mut seen = BTreeSet::new();
        loop {
            charge(budget, block.parameters.len() + 1)?;
            if !seen.insert(block.id) || args.len() != block.parameters.len() {
                return Err(Error::Profile);
            }
            covered.insert(block.id);
            path.push(block.id);
            frame.bind(&block.parameters, args);
            for (index, op) in block.instructions.iter().enumerate() {
                charge(budget, 1)?;
                let site = VirLocation::Instruction {
                    function: f.id,
                    block: block.id,
                    ordinal: index as u64,
                };
                let error = Error::Instruction(site);
                if !check_site(site) {
                    return Err(error);
                }
                if let I::Call { target, .. } = &op.instruction {
                    if unit.runtime().call_target_id(target) != Some(f.id)
                        || descent.is_some_and(|other| other != site)
                    {
                        return Err(error);
                    }
                    descent = Some(site);
                }
                frame.apply(layout, &op.instruction).ok_or(error)?;
                if let I::Call { results, .. } = &op.instruction {
                    let source = results.first().ok_or(error)?.id;
                    let Some(Term::Address(result)) = frame.get(source) else {
                        return Err(error);
                    };
                    questions
                        .descend(source, result != step::Node::Child)
                        .ok_or(error)?;
                }
                if let I::Compare {
                    left,
                    right,
                    predicate,
                    ..
                }
                | I::PointerCompare {
                    left,
                    right,
                    predicate,
                    ..
                } = op.instruction
                    && let (Some(Term::Target), Some(value)) | (Some(value), Some(Term::Target)) =
                        (frame.get(left), frame.get(right))
                {
                    let operand =
                        selector::Operand::from_term(value, layout, unit.runtime().memory)
                            .ok_or(error)?;
                    let by = selector::Probe::comparison(
                        operand,
                        predicate,
                        frame.get(left) == Some(Term::Target),
                    )
                    .ok_or(error)?;
                    if probe.replace(by).is_some_and(|old| old != by) {
                        return Err(error);
                    }
                }
                let (pointer, write) = match op.instruction {
                    I::Write { pointer, .. } => {
                        stores.push(Store::capture(&frame, block, index).ok_or(error)?);
                        (pointer, true)
                    }
                    I::Load { pointer, .. } => (pointer, false),
                    _ => continue,
                };
                let Some(Term::Field(node, field)) = frame.get(pointer) else {
                    return Err(error);
                };
                if let I::Load { result, access, .. } = op.instruction
                    && access == layout.raw
                {
                    let present = match frame.get(result.id) {
                        Some(Term::Null) => false,
                        Some(Term::Address(_)) => true,
                        _ => return Err(error),
                    };
                    questions.link(node, result.id, present).ok_or(error)?;
                }
                accesses.push((write, node, field));
            }
            visit(guard, &frame, block, layout)?;
            let edge = Error::Edge(VirLocation::Terminator {
                function: f.id,
                block: block.id,
            });
            let target = match &block.terminator.terminator {
                T::Jump { target } => target,
                T::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    if frame
                        .branch(block.id, *condition, &mut questions)
                        .ok_or(edge)?
                    {
                        then_target
                    } else {
                        else_target
                    }
                }
                T::Return { values } => {
                    let Some(Term::Address(returned)) = values.first().and_then(|v| frame.get(*v))
                    else {
                        return Err(edge);
                    };
                    let cut = frame.complete(returned).ok_or(edge)?;
                    if !frame.finish(layout, values) {
                        // A bad incidence belongs to the original store, even
                        // though its obligation was discharged at the exit.
                        for (&(_, node, field), store) in
                            accesses.iter().filter(|a| a.0).zip(&stores)
                        {
                            if !frame.valid_write(layout, node, field) {
                                return Err(Error::Instruction(VirLocation::Instruction {
                                    function: f.id,
                                    block: store.block,
                                    ordinal: store.index as u64,
                                }));
                            }
                        }
                        return Err(edge);
                    }
                    routes.push(plan::Route {
                        cut,
                        returned,
                        guard,
                        questions,
                        probe,
                        exit: block.id,
                        blocks: path,
                        accesses,
                        stores,
                    });
                    break;
                }
            };
            charge(budget, target.arguments.len())?;
            args = frame.forward(&target.arguments).ok_or(edge)?;
            block = *blocks.get(&target.block).ok_or(edge)?;
        }
    }
    if covered.len() != blocks.len() {
        return Err(Error::Profile);
    }
    Ok(Traversal { routes, descent })
}

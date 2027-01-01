//! One linear SSA traversal for both directions of a segment cut. Callers
//! supply checked constructor premises. A route must discharge every owner
//! and every changed incidence; event counts are not a proof of either.
use super::*;
use crate::VirBasicBlock;
mod choices;
pub(super) use choices::{Choices, propose, supplied};

// The ABI fixes the independent operands. Only a completed route has a
// label. Never use a label to seed entry links or a comparison answer.
pub(super) trait Goal: Copy {
    const INVERSE: bool;
    fn label(row: &step::Questions) -> Option<Self>;
}
impl Goal for Case {
    const INVERSE: bool = false;
    fn label(row: &step::Questions) -> Option<Self> {
        row.case()
    }
}
impl Goal for bool {
    const INVERSE: bool = true;
    fn label(row: &step::Questions) -> Option<Self> {
        row.suffix()
    }
}

pub(super) struct Traversal<K> {
    pub routes: Vec<plan::Route<K>>,
    pub descent: Option<VirLocation>,
}

pub(super) fn prove<K: Goal>(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    (layout, definition): (&Layout, &InductiveDefinition<VirMemoryAccess>),
    (entry, mut choices): (Vec<Term>, impl Choices),
    budget: &mut LogicBudget,
    mut check_site: impl FnMut(VirLocation) -> bool,
    mut visit: impl FnMut(&step::Questions, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Traversal<K>, Error> {
    charge(budget, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let mut covered = BTreeSet::new();
    let mut descent = None;
    let mut routes = vec![];
    while choices.start() {
        let mut frame = Frame::start(K::INVERSE);
        let mut args = entry.clone();
        let mut computed = BTreeMap::new();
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
                frame
                    .apply(layout, &op.instruction, &mut choices)
                    .ok_or(error)?;
                if let I::Call { results, .. } = &op.instruction {
                    let source = results.first().ok_or(error)?.id;
                    let Some(Term::Address(result)) = frame.get(source) else {
                        return Err(error);
                    };
                    let child = questions
                        .prefix(false)
                        .and_then(|p| p.read(step::Node::Root))
                        .flatten()
                        .ok_or(error)?;
                    questions.descend(source, result != child).ok_or(error)?;
                }
                if let I::Compare {
                    left,
                    right,
                    predicate,
                    result,
                }
                | I::PointerCompare {
                    left,
                    right,
                    predicate,
                    result,
                } = op.instruction
                    && let (Some(Term::Target), Some(value)) | (Some(value), Some(Term::Target)) =
                        (frame.get(left), frame.get(right))
                {
                    let member = questions
                        .prefix(false)
                        .and_then(|p| p.read(step::Node::Root))
                        .flatten()
                        .ok_or(error)?;
                    let operand =
                        selector::Operand::from_term(value, member, layout, unit.runtime().memory)
                            .ok_or(error)?;
                    let by = selector::Probe::comparison(
                        operand,
                        predicate,
                        frame.get(left) == Some(Term::Target),
                    )
                    .ok_or(error)?;
                    if computed.insert(result.id, by).is_some() {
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
                    && field == layout.forward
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
                    // The source survives block-parameter renaming. Only a
                    // consumed result constrains this route's selector.
                    if let Some(Term::Comparison(source, _)) = frame.get(*condition) {
                        let by = *computed.get(&source).ok_or(edge)?;
                        if probe.replace(by).is_some_and(|old| old != by) {
                            return Err(edge);
                        }
                    }
                    if frame
                        .branch(block.id, *condition, &mut questions, &mut choices)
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
                    if !choices.exhausted() {
                        return Err(Error::Profile);
                    }
                    visit(&questions, &frame, block, layout)?;
                    let cut = frame.complete(returned).ok_or(edge)?;
                    if !K::INVERSE
                        && (cut.is_some() != (questions.selected() == Some(true))
                            || frame.child_result() != questions.child_result())
                    {
                        return Err(edge);
                    }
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
                    let guard = K::label(&questions).ok_or(edge)?;
                    let prefix = questions.prefix(K::INVERSE).ok_or(edge)?;
                    let spine = Spine::derive(definition, prefix).ok_or(edge)?;
                    routes.push(plan::Route {
                        spine,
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
            // Observe the actual answer, not an ordinal into proposed exits.
            visit(&questions, &frame, block, layout)?;
            charge(budget, target.arguments.len())?;
            block = *blocks.get(&target.block).ok_or(edge)?;
            args = frame.forward(target, block).ok_or(edge)?;
        }
    }
    if covered.len() != blocks.len() {
        return Err(Error::Profile);
    }
    Ok(Traversal { routes, descent })
}

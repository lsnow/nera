//! Universal implementation proof over the validated CFG. The word written to
//! the distinguished cell must be established by the body, not the clause.
use super::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Input(usize),
    Constant(u64),
    Cell,
    Other,
}
#[derive(Clone, Default)]
struct Frame {
    values: BTreeMap<VirValueId, Source>,
    write: Option<u64>,
}
impl Frame {
    fn at(&self, x: VirValueId) -> Option<Source> {
        self.values.get(&x).copied()
    }
    fn instruction(
        &mut self,
        inst: &VirInstruction,
        field: VirFieldId,
        root: Option<usize>,
    ) -> Result<(), E> {
        use VirInstruction as I;
        let (out, from) = match *inst {
            I::Constant { result, value } => (
                result,
                match value {
                    VirConstant::U64(n) => Source::Constant(n),
                    _ => Source::Other,
                },
            ),
            I::PermissionMove { source, result } => (result, self.at(source).ok_or(E::Schema)?),
            I::FieldAddress {
                base,
                field: f,
                result,
                ..
            } if f == field && root.is_some_and(|n| self.at(base) == Some(Source::Input(n))) => {
                (result, Source::Cell)
            }
            I::Store {
                pointer,
                permission,
                value,
                ..
            } if self.at(pointer) == Some(Source::Cell)
                && root.is_some_and(|n| self.at(permission) == Some(Source::Input(n + 1))) =>
            {
                let Some(Source::Constant(n)) = self.at(value) else {
                    return Err(E::Unsupported);
                };
                if self.write.replace(n).is_some() {
                    return Err(E::Unsupported);
                }
                return Ok(());
            }
            _ => return Err(E::Unsupported),
        };
        self.values.insert(out.id, from);
        Ok(())
    }
}

// Establish the representation from an actual fresh, fully initialized
// original at the unconsumed return boundary. No caller facts are available.
fn factory(
    unit: &VirUnit,
    f: &VirFunction,
    p: &Declaration,
    proof: &FunctionVerification,
    b: &mut LogicBudget,
) -> Result<(), E> {
    use VirInstruction as I;
    let [bb] = f.blocks.as_slice() else {
        return Err(E::Unsupported);
    };
    let VirTerminator::Return { values } = &bb.terminator.terminator else {
        return Err(E::Unsupported);
    };
    let &[pointer, permission] = values.as_slice() else {
        return Err(E::Schema);
    };
    charge(b, 1 + bb.instructions.len())?;
    let mut fresh = None;
    for inst in &bb.instructions {
        match inst.instruction {
            I::Allocate {
                pointer_result,
                element,
                ..
            } if fresh.is_none() && element == p.owner => {
                fresh = Some(Id::vir_allocation_site(pointer_result.id))
            }
            I::Constant { .. }
            | I::FieldAddress { .. }
            | I::Initialize { .. }
            | I::Store { .. }
            | I::PermissionMove { .. } => (),
            _ => return Err(E::Unsupported),
        }
    }
    let [h] = proof
        .cfg()
        .block(bb.id)
        .ok_or(E::Schema)?
        .instruction_conditional_states()
        .last()
        .ok_or(E::Schema)?
        .cases()
    else {
        return Err(E::Unsupported);
    };
    let product = algebra::physical::direct_product(h, &unit.memory, p.owner, b)?;
    let rows = trace::Layout::resolve(
        &unit.memory,
        &[Slot {
            field: p.field,
            empty: p.words[0],
            full: p.words[1],
        }],
    )?
    .rows(h, &product, b)?;
    let id = algebra::physical::direct_binding(
        h,
        &unit.memory,
        p.owner,
        PredicateBinding {
            pointer,
            permission,
        },
    )?;
    if fresh != Some(id)
        || rows.len() != 1
        || !rows.get(&id).is_some_and(|r| r.words == [p.words[0]])
    {
        return Err(E::Step {
            index: 0,
            reason: R::Representation,
        });
    }
    Ok(())
}

pub(super) fn check(
    program: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    p: &Declaration,
    op: &Contract,
    proof: &FunctionVerification,
    exits: &mut Vec<VirLocation>,
    b: &mut LogicBudget,
) -> Result<Vec<Tail>, E> {
    use Role::*;
    let unit = program.as_unit();
    if op.requires.is_empty() {
        factory(unit, f, p, proof, b)?;
        exits.push(VirLocation::Terminator {
            function: f.id,
            block: f.entry,
        });
        return Ok(vec![]);
    }
    let mut tails = vec![];
    let mut base = false;
    let abi = &unit.runtime.abis.function(f.id).ok_or(E::Schema)?.signature;
    let slot = |role| {
        op.at(role)
            .map(|n| abi.parameters()[n].parameter_slots()[0] as usize)
    };
    let root = slot(Original)
        .or_else(|| slot(Empty))
        .or_else(|| slot(Registered));
    let expected = if op.produces(Registered) {
        Some(p.words[1])
    } else if op.at(Registered).is_some() {
        Some(p.words[0])
    } else {
        None
    };
    let mut pending = VecDeque::from([(
        f.entry,
        (0..f.signature.parameters.len())
            .map(Source::Input)
            .collect::<Vec<_>>(),
        None,
    )]);
    let mut visited = BTreeSet::new();
    charge(b, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|bb| (bb.id, bb)).collect();
    let sites = ir::assign_instruction_sites(&blocks).map_err(|_| E::Unsupported)?;
    while let Some((id, inputs, write)) = pending.pop_front() {
        if !visited.insert(id) {
            return Err(E::Unsupported);
        }
        let bb = blocks[&id];
        charge(b, 1 + inputs.len() + bb.instructions.len())?;
        let mut frame = Frame {
            values: bb.parameters.iter().map(|p| p.id).zip(inputs).collect(),
            write,
        };
        let mut tail = false;
        for (i, inst) in bb.instructions.iter().enumerate() {
            if let VirInstruction::Call {
                target,
                arguments,
                results,
            } = &inst.instruction
            {
                // Only a strict tail handoff of the sole input fragment. No
                // effects before/after, no competing result or caller copy.
                let fail = |reason| E::Step { index: i, reason };
                let n = slot(Fragment).ok_or(fail(R::Effect))?;
                let [out] = results.as_slice() else {
                    return Err(fail(R::Effect));
                };
                let Some(&arg) = arguments.get(n) else {
                    return Err(fail(R::Input));
                };
                if root.is_some()
                    || !op.produces(Fragment)
                    || program.runtime().call_target_id(target) != Some(f.id)
                    || i + 1 != bb.instructions.len()
                    || frame.at(arg) != Some(Source::Input(n))
                    || !matches!(&bb.terminator.terminator,VirTerminator::Return{values} if values.as_slice()==[out.id])
                {
                    return Err(fail(R::Stale));
                }
                let location = VirLocation::Instruction {
                    function: f.id,
                    block: id,
                    ordinal: i as u64,
                };
                let instance = sites[&(id, i)];
                let summary = proof.summary();
                if !summary.recursion.as_ref().is_some_and(|r| {
                    r.members == [f.id]
                        && r.final_recheck
                        && r.outcome == crate::verifier::summary::SccOutcome::Closed
                }) {
                    return Err(fail(R::Input));
                }
                let cases = proof
                    .cfg()
                    .block(id)
                    .ok_or(E::Schema)?
                    .entry_conditional_state()
                    .cases();
                if cases.is_empty() {
                    return Err(fail(R::Input));
                }
                for case in 0..cases.len() {
                    charge(b, 1 + arguments.len() + summary.call_uses.len())?;
                    let mut uses = summary.call_uses.iter().filter(|c| {
                        c.observation.finding.map(|x| x.site())
                            == Some(ir::VerifierFindingSite::Runtime(location))
                            && c.observation.case_ordinal == case
                    });
                    let call = uses.next().ok_or(fail(R::Site))?;
                    let obs = &call.observation;
                    if uses.next().is_some()
                        || call.outcome != crate::verifier::summary::CallSummaryOutcome::Inductive
                        || obs.instance_site != instance
                        || obs.dependency.as_ref() != Some(&summary.binding)
                        || obs
                            .arguments
                            .iter()
                            .map(|x| x.0)
                            .ne(arguments.iter().copied())
                        || obs.worlds.is_empty()
                        || obs.mapping_loss.is_some()
                    {
                        return Err(fail(R::Site));
                    }
                    tails.push(Tail {
                        location,
                        case,
                        instance,
                        arg,
                        returned: out.id,
                    });
                }
                frame.values.insert(out.id, Source::Input(n));
                tail = true;
                continue;
            }
            frame
                .instruction(&inst.instruction, p.field, root)
                .map_err(|_| E::Step {
                    index: i,
                    reason: R::Effect,
                })?;
        }
        let mut edge = |t: &crate::VirBlockTarget| -> Result<(), E> {
            charge(b, t.arguments.len())?;
            let actual = t
                .arguments
                .iter()
                .map(|x| frame.at(*x))
                .collect::<Option<Vec<_>>>()
                .ok_or(E::Schema)?;
            pending.push_back((t.block, actual, frame.write));
            Ok(())
        };
        match &bb.terminator.terminator {
            VirTerminator::Branch {
                then_target,
                else_target,
                ..
            } => {
                edge(then_target)?;
                edge(else_target)?;
            }
            VirTerminator::Jump { target } => edge(target)?,
            VirTerminator::Return { values } => {
                let fail = |reason| E::Step {
                    index: id.get() as usize,
                    reason,
                };
                if frame.write != expected {
                    return Err(fail(R::Representation));
                }
                let returned = |i: usize| values.get(i).and_then(|v| frame.at(*v));
                if let Some(n) = root {
                    if expected.is_none() && returned(0) != Some(Source::Input(n)) {
                        return Err(fail(R::Owner));
                    }
                    if returned(1) != Some(Source::Input(n + 1)) {
                        return Err(fail(R::Owner));
                    }
                } else if returned(0) != slot(Fragment).map(Source::Input) {
                    return Err(fail(R::Stale));
                }
                base |= !tail;
                exits.push(VirLocation::Terminator {
                    function: f.id,
                    block: id,
                });
            }
        }
    }
    if visited.len() != blocks.len() || !base || tails.len() != proof.summary().call_uses.len() {
        return Err(E::Unsupported);
    }
    Ok(tails)
}

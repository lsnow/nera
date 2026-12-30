//! Check an actual, straight-line construction at the application entry,
//! then the first ABI discrimination and owner use. Stop at that boundary:
//! subsequent user code, cleanup and the whole application are not certified.
use super::*;
use crate::{VirBasicBlock, VirBlockTarget};

#[derive(Debug, PartialEq, Eq)]
pub struct ExtractionBoundary {
    pub body: ExtractionReplay,
    pub call: VirLocation,
    pub input_steps: usize,
    pub miss: OutputSites,
    pub hit: OutputSites,
}

/// The exact SSA pairs immediately after this instruction, not permissions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputSites {
    pub location: VirLocation,
    pub root: PredicateBinding,
    pub removed: Option<PredicateBinding>,
}

/// Read-only composition of the introduction, strict-child induction and
/// elimination checks. Always replays the actual resolved body; accepts no
/// caller-provided summary, diagnostics or previously generated report.
pub fn replay_extraction_boundary(
    unit: &ResolvedVirUnit<'_>,
    definition: &InductiveDefinition<VirMemoryAccess>,
    budget: &mut LogicBudget,
) -> Result<ExtractionBoundary, Error> {
    let runtime = unit.runtime();
    let function = unit.application_entry().ok_or(Error::Profile)?;
    charge(budget, runtime.functions.len())?;
    let main = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Error::Profile)?;
    charge(budget, main.blocks.len())?;
    let blocks: BTreeMap<_, _> = main.blocks.iter().map(|b| (b.id, b)).collect();
    let block = *blocks.get(&main.entry).ok_or(Error::Profile)?;
    if !block.parameters.is_empty() {
        return Err(Error::Profile);
    }
    let ops = &block.instructions;
    charge(budget, ops.len())?;
    let site = |i: usize| VirLocation::Instruction {
        function,
        block: block.id,
        ordinal: i as u64,
    };
    let edge = Error::Edge(VirLocation::Terminator {
        function,
        block: block.id,
    });
    let start = ops
        .iter()
        .position(|op| {
            matches!(
                op.instruction,
                I::PermissionAttach { .. } | I::PermissionMove { .. }
            )
        })
        .ok_or(edge)?;
    let call = ops
        .iter()
        .position(|op| matches!(op.instruction, I::Call { .. }))
        .filter(|i| *i > start)
        .ok_or(edge)?;
    let I::Call {
        target,
        arguments,
        results,
    } = &ops[call].instruction
    else {
        return Err(edge);
    };
    let callee = runtime.call_target_id(target).ok_or(Error::Profile)?;
    let body = replay_segment_extraction(unit, callee, definition, budget)?;
    let invalid = Error::Instruction(site(call));
    let ([root, permission, _], [answer, token]) = (arguments.as_slice(), results.as_slice())
    else {
        return Err(invalid);
    };
    let answer = PredicateBinding {
        pointer: answer.id,
        permission: token.id,
    };
    let Discriminator {
        old,
        compare,
        miss,
        hit,
        forwarded,
    } = discriminate(block, call, answer, function)?;
    let input_steps = check_input(
        unit,
        block,
        definition,
        start..call,
        PredicateBinding {
            pointer: *root,
            permission: *permission,
        },
        (old, compare),
        budget,
    )?;
    let mut arm = |target, hit| first_use(function, &blocks, target, forwarded, old, hit, budget);
    Ok(ExtractionBoundary {
        body,
        call: site(call),
        input_steps,
        miss: arm(miss, false)?.0,
        hit: arm(hit, true)?.0,
    })
}

fn check_input(
    unit: &ResolvedVirUnit<'_>,
    block: &VirBasicBlock,
    definition: &InductiveDefinition<VirMemoryAccess>,
    packing: std::ops::Range<usize>,
    binding: PredicateBinding,
    saved: (VirValueId, VirLocation),
    budget: &mut LogicBudget,
) -> Result<usize, Error> {
    let (start, call) = (packing.start, packing.end);
    let runtime = unit.runtime();
    let ops = &block.instructions;
    let site = |i: usize| VirLocation::Instruction {
        function: runtime.entry,
        block: block.id,
        ordinal: i as u64,
    };
    let invalid = Error::Instruction(site(call));
    let segment = segment_shape(definition).ok_or(Error::Profile)?;
    let mut owners = BTreeMap::new();
    // Only fresh whole allocations and ordinary field initialization before
    // packing. In particular no calls, borrows, storage or imported owners.
    for (i, op) in ops[..start].iter().enumerate() {
        match op.instruction {
            I::Allocate {
                pointer_result,
                permission_result,
                element,
                ..
            } if element == segment.ty => {
                owners.insert(permission_result.id, pointer_result.id);
            }
            I::Constant { .. }
            | I::RawAddress { .. }
            | I::FieldAddress { .. }
            | I::Initialize { .. } => (),
            _ => return Err(Error::Instruction(site(i))),
        }
    }
    let run = crate::verifier::transfer::transfer_instruction_sequence_with_memory(
        &ResourceState::new(),
        &ops[..start],
        runtime.memory,
    )
    .map_err(|_| invalid)?;
    let state = run.state();
    if !run.all_obligations_proven() || !state.path_condition().is_reachable() {
        return Err(invalid);
    }
    let mut live = BTreeMap::new();
    let mut allocations = BTreeSet::new();
    for (&key, &pointer) in &owners {
        charge(budget, state.values.len() + state.allocations.len())?;
        let id = check_head_owner(
            state,
            runtime.memory,
            segment.ty,
            PredicateBinding {
                pointer,
                permission: key,
            },
        )
        .map_err(|_| invalid)?;
        check_node_initialized(state, id).map_err(|_| invalid)?;
        if !allocations.insert(id) {
            return Err(invalid);
        }
        live.insert(key, id);
    }
    let mut slots = BTreeMap::new();
    // Keys are original token identities. A raw pointer cannot select the
    // chain; a spent SSA source cannot pay twice or serve as a parent.
    let mut available: BTreeMap<_, _> = owners.keys().map(|&k| (k, k)).collect();
    for (i, op) in ops.iter().enumerate().take(call).skip(start) {
        let fail = Error::Instruction(site(i));
        match op.instruction {
            I::PermissionAttach { parent, child } => {
                let nested = available.remove(&child).ok_or(fail)?;
                let parent = *available.get(&parent).ok_or(fail)?;
                if slots.insert(parent, nested).is_some() {
                    return Err(fail);
                }
            }
            I::PermissionMove { source, result } => {
                let original = available.remove(&source).ok_or(fail)?;
                if available.insert(result.id, original).is_some() {
                    return Err(fail);
                }
            }
            I::Constant {
                value: VirConstant::Bool(_),
                ..
            } => (),
            _ => return Err(fail),
        }
    }
    let mut key = *available.get(&binding.permission).ok_or(invalid)?;
    let pointer = |id| match state.value(id) {
        Some(AbstractValue::Pointer(p)) => Ok(*p),
        _ => Err(invalid),
    };
    let head = pointer(owners[&key])?;
    if pointer(binding.pointer)? != head {
        return Err(invalid);
    }
    let mut path = vec![];
    loop {
        charge(budget, 1)?;
        path.push((live[&key], pointer(owners[&key])?));
        let Some(next) = slots.remove(&key) else {
            break;
        };
        key = next;
    }
    if !slots.is_empty() {
        return Err(invalid);
    }
    // Independently check every Step with the real memory observations and
    // frozen arguments, then the exact null Base including its last equality.
    let schema = crate::vir::inductive_schema::Schema(runtime.memory);
    let shape = definition
        .validate(&schema, budget)
        .map_err(|e| branch_error(BranchError::Definition(e), invalid))?;
    let addr = |value| BranchValue::Address {
        pointee: segment.ty,
        value,
    };
    let (_, last) = segment.predecessor.ok_or(invalid)?;
    let mut params = vec![addr(AbstractPointer::null()); definition.parameters.len()];
    params[segment.root] = addr(head);
    params[last] = addr(path.last().ok_or(invalid)?.1);
    let mut obs = Observations {
        state,
        memory: runtime.memory,
        shape: &shape,
        head: None,
        retired_back_link: None,
    };
    for &(id, p) in &path {
        if !matches!(params[segment.root],BranchValue::Address{value,..} if current_address_equality(state,value,p)==Some(true))
        {
            return Err(invalid);
        }
        obs.head = Some(id);
        params = definition
            .evaluate_branch(
                &schema,
                BranchId::Step,
                &params,
                &vec![None; definition.step.witnesses.len()],
                &obs,
                budget,
            )
            .map_err(|e| branch_error(e, invalid))?
            .child_arguments
            .ok_or(invalid)?;
    }
    obs.head = None;
    definition
        .evaluate_branch(&schema, BranchId::Base, &params, &[], &obs, budget)
        .map_err(|e| branch_error(e, invalid))?;

    let (old, compare) = saved;
    let p = pointer(old).map_err(|_| Error::Instruction(compare))?;
    if p.provenance() != head.provenance() || p.offset_bytes() != U64Interval::exact(0) {
        return Err(Error::Instruction(compare));
    }
    Ok(path.len())
}

pub(super) struct Discriminator<'a> {
    pub old: VirValueId,
    pub compare: VirLocation,
    pub miss: &'a VirBlockTarget,
    pub hit: &'a VirBlockTarget,
    pub forwarded: PredicateBinding,
}

pub(super) fn discriminate(
    block: &VirBasicBlock,
    call: usize,
    mut answer: PredicateBinding,
    function: VirFunctionId,
) -> Result<Discriminator<'_>, Error> {
    let ops = &block.instructions;
    let site = |i: usize| VirLocation::Instruction {
        function,
        block: block.id,
        ordinal: i as u64,
    };
    let edge = Error::Edge(VirLocation::Terminator {
        function,
        block: block.id,
    });
    let T::Branch {
        condition,
        then_target,
        else_target,
    } = &block.terminator.terminator
    else {
        return Err(edge);
    };
    let mut raw = None;
    let mut test = None;
    for (i, op) in ops.iter().enumerate().skip(call + 1) {
        let fail = Error::Instruction(site(i));
        match op.instruction {
            I::Constant {
                value: VirConstant::Bool(_),
                ..
            } => (),
            // Until the discriminator, a move only changes the SSA carrier
            // of the unopened result. No other live permission may substitute.
            I::PermissionMove { source, result }
                if raw.is_none() && source == answer.permission =>
            {
                answer.permission = result.id;
            }
            I::RawAddress {
                result,
                base,
                source_permission,
                ..
            } if base == answer.pointer && source_permission == answer.permission => {
                raw = Some(result.id)
            }
            I::PointerCompare {
                result,
                predicate,
                left,
                right,
            } if result.id == *condition => {
                let old = if Some(left) == raw {
                    right
                } else if Some(right) == raw {
                    left
                } else {
                    return Err(fail);
                };
                test = Some((old, site(i), predicate));
            }
            _ => return Err(fail),
        }
    }
    let (old, compare, predicate) = test.ok_or(edge)?;
    let (miss, hit) = match predicate {
        VirIntegerPredicate::Equal => (then_target, else_target),
        VirIntegerPredicate::NotEqual => (else_target, then_target),
        _ => return Err(edge),
    };
    Ok(Discriminator {
        old,
        compare,
        miss,
        hit,
        forwarded: answer,
    })
}

fn branch_error(e: BranchError, invalid: Error) -> Error {
    match e {
        BranchError::Logic(LogicError::Budget)
        | BranchError::Definition(DefinitionError::Budget) => Error::Budget,
        _ => invalid,
    }
}

// Track the exact returned token and saved root coordinate through SSA
// forwarding. Do not turn a successful address comparison into a capability.
pub(super) fn first_use(
    function: VirFunctionId,
    blocks: &BTreeMap<VirBlockId, &VirBasicBlock>,
    target: &VirBlockTarget,
    mut answer: PredicateBinding,
    mut old: VirValueId,
    hit: bool,
    budget: &mut LogicBudget,
) -> Result<(OutputSites, BTreeSet<VirBlockId>), Error> {
    let mut target = target;
    let mut seen = BTreeSet::new();
    loop {
        charge(budget, 1 + target.arguments.len())?;
        let b = *blocks.get(&target.block).ok_or(Error::Profile)?;
        let edge = Error::Edge(VirLocation::Terminator {
            function,
            block: b.id,
        });
        if !seen.insert(b.id) {
            return Err(edge);
        }
        let forward = |id| {
            let mut ids = target
                .arguments
                .iter()
                .zip(&b.parameters)
                .filter(|(arg, _)| **arg == id)
                .map(|(_, p)| p.id);
            let value = ids.next().ok_or(edge)?;
            if ids.next().is_some() {
                return Err(edge);
            }
            Ok(value)
        };
        answer.pointer = forward(answer.pointer)?;
        answer.permission = forward(answer.permission)?;
        if hit {
            old = forward(old)?;
        }
        for (i, op) in b.instructions.iter().enumerate() {
            charge(budget, 1)?;
            let site = VirLocation::Instruction {
                function,
                block: b.id,
                ordinal: i as u64,
            };
            match op.instruction {
                I::Constant {
                    value: VirConstant::Bool(_),
                    ..
                } => (),
                I::PermissionDetach {
                    parent,
                    pointer,
                    result,
                } if hit && parent == answer.permission && pointer == old => {
                    return Ok((
                        OutputSites {
                            location: site,
                            root: PredicateBinding {
                                pointer,
                                permission: result.id,
                            },
                            removed: Some(answer),
                        },
                        seen,
                    ));
                }
                // Only a miss eliminates by moving the root. On a hit the
                // member still carries the root through every such move.
                I::PermissionMove { source, result } if hit && source == answer.permission => {
                    answer.permission = result.id;
                }
                I::PermissionMove { source, result } if !hit && source == answer.permission => {
                    return Ok((
                        OutputSites {
                            location: site,
                            root: PredicateBinding {
                                permission: result.id,
                                ..answer
                            },
                            removed: None,
                        },
                        seen,
                    ));
                }
                _ => return Err(Error::Instruction(site)),
            }
        }
        let T::Jump { target: next } = &b.terminator.terminator else {
            return Err(edge);
        };
        target = next;
    }
}

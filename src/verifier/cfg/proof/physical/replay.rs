//! Observe the same canonical instruction boundaries as the verifier. The
//! raw post-state is distinct from the state after trailing predicate actions.
use super::super::{Phase, source::one};
use super::*;
use crate::verifier::cfg::{
    AbstractProvenance, AbstractValue, BlockEvaluationContext, ResourceState, StepObservation,
    VerifierFindingSite, VirInstruction as I, assign_instruction_sites, evaluate_block_step,
    instantiate_contracts, predicate,
};
use crate::{
    VirPredicateActionKind as Action,
    verifier::{ByteRange, owner_sets::access::Mode, summary},
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

struct Snapshots<'a> {
    site: Site,
    before: ResourceState,
    raw: ResourceState,
    after: &'a ResourceState,
    op: &'a I,
    world: Option<(usize, usize)>,
}
fn instruction<'a>(
    v: &'a VerificationPreview,
    location: VirLocation,
    callee: Option<VirFunctionId>,
    row: Option<(usize, usize)>,
    b: &mut LogicBudget,
) -> Result<Snapshots<'a>, E> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = location
    else {
        return Err(E::Unsupported);
    };
    let i = usize::try_from(ordinal).map_err(|_| E::Unsupported)?;
    let unit = v.validated_unit().ok_or(E::Unchecked)?;
    let program = unit.resolve().map_err(|_| E::Unchecked)?;
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::Unsupported)?;
    let [body] = f.blocks.as_slice() else {
        return Err(E::Unsupported);
    };
    if body.id != block || f.entry != block {
        return Err(E::Unsupported);
    }
    let op = &body.instructions.get(i).ok_or(E::Unsupported)?.instruction;
    let proof = v
        .verification()
        .and_then(|p| p.functions().get(&function))
        .ok_or(E::Unchecked)?;
    let cfg = proof.cfg();
    if !proof.is_verified() || !cfg.loop_blocks().is_empty() {
        return Err(E::Unsupported);
    }
    let retained = cfg.block(block).ok_or(E::Unsupported)?;
    let states = retained.instruction_conditional_states();
    if states.len() != body.instructions.len() {
        return Err(E::Unsupported);
    }
    let single = |s| one(s).map_err(|_| E::Unsupported);
    let pre = if i == 0 {
        retained.entry_conditional_state()
    } else {
        &states[i - 1]
    };
    let (case, ordinal) = row.unwrap_or_default();
    let (input, posts) = if row.is_some() {
        if callee.is_none() || !pre.is_precise() {
            return Err(E::Unsupported);
        }
        (
            pre.cases().get(case).ok_or(E::Transfer(location))?,
            retained
                .indirect_outcomes(i, case)
                .ok_or(E::Transfer(location))?,
        )
    } else {
        (single(pre)?, std::slice::from_ref(single(&states[i])?))
    };
    let after = posts.get(ordinal).ok_or(E::Transfer(location))?;
    charge(b, 1 + body.instructions.len() + input.allocations().len())?;
    let registry = match (op, callee) {
        (I::Call { target, .. }, Some(id)) => Some(
            summary::SummaryRegistry::replay_leaf(v, function, id, target)
                .ok_or(E::Transfer(location))?,
        ),
        (I::Call { .. }, _) | (_, Some(_)) => return Err(E::Unsupported),
        _ => None,
    };
    let config = v.config();
    let blocks = BTreeMap::from([(block, body)]);
    let journal = RefCell::new(summary::EffectJournal::default());
    let contracts = instantiate_contracts(&program).map_err(|_| E::Unsupported)?;
    let context = BlockEvaluationContext {
        function_entry: cfg.function_entry_state(),
        loop_blocks: cfg.loop_blocks(),
        scalar_anchors: &[],
        summary_context: summary::SummaryTransferContext {
            site: None,
            case_ordinal: case,
            audit_limit: config.max_summary_evidence,
            registry: registry.as_ref(),
            journal: &journal,
            limit: config.max_relation_evidence,
        },
        relation_sources: &crate::verifier::relation::audit::SourceIndex::new(&program, f),
        program: &program,
        function: f,
        blocks: &blocks,
        contracts: Some(&contracts),
        instruction_sites: &assign_instruction_sites(&blocks).map_err(|_| E::Unsupported)?,
        loan_limits: config.loan_limits(),
        config,
    };
    let site = Site {
        location,
        incoming: None,
        case,
        instance: Some(context.instruction_sites[&(block, i)]),
        phase: Phase::Instruction,
    };
    let mut raw = None;
    let mut observed = 0;
    let eval = evaluate_block_step(&context, body, input, case, i, None, |event| {
        if let StepObservation::Instruction(pre, post) = event {
            if observed == ordinal {
                raw = Some((pre.clone(), post.clone()));
            }
            observed += 1;
        }
    })
    .map_err(|_| E::Transfer(location))?;
    let (before, raw) = raw.ok_or(E::Transfer(location))?;
    if !eval.obligations.iter().all(|o| o.obligation().is_proven())
        || observed != posts.len()
        || eval.outcomes.as_slice() != posts
    {
        return Err(E::Transfer(location));
    }
    let world = if callee.is_some() {
        let journal = journal.borrow();
        let [call] = journal.calls.as_slice() else {
            return Err(E::Transfer(location));
        };
        let mut matched = proof.summary().call_uses.iter().filter(|c| {
            c.observation.case_ordinal == case
                && c.observation
                    .finding
                    .is_some_and(|x| x.site() == VerifierFindingSite::Runtime(location))
        });
        if journal.audit_overflow
            || call.outcome != summary::CallSummaryOutcome::Applied
            || call.observation.worlds.len() != posts.len()
            || call.observation.case_ordinal != case
            || matched.next() != Some(call)
            || matched.next().is_some()
            || &raw != after
            || &before != input
        {
            return Err(E::Transfer(location));
        }
        if row.is_some()
            && (retained.indirect_exits(i, case) != Some(eval.exits.as_slice())
                || !eval.exits.iter().copied().eq(call
                    .observation
                    .worlds
                    .iter()
                    .map(|w| w.return_evidence)))
        {
            return Err(E::Transfer(location));
        }
        let world = &call.observation.worlds[ordinal];
        Some((world.alternative, world.return_evidence))
    } else {
        None
    };
    Ok(Snapshots {
        site,
        world,
        before,
        raw,
        after,
        op,
    })
}

pub(super) fn calls(
    v: &VerificationPreview,
    f: VirFunctionId,
    b: &mut LogicBudget,
) -> Result<Vec<(Point, Premise)>, E> {
    let mut out = vec![];
    for p in source::calls(v, f, b)? {
        let (at, row) = match p.at {
            Boundary::Application(at) => (at, None),
            Boundary::ApplicationWorld {
                site,
                case,
                outcome,
            } => (site, Some((case, outcome))),
            _ => return Err(E::Unsupported),
        };
        let snap = instruction(v, at, Some(f), row, b)?;
        let (alternative, exit) = snap.world.ok_or(E::Transfer(at))?;
        out.push((
            Point::Call {
                site: snap.site,
                alternative,
                exit,
            },
            p,
        ));
    }
    Ok(out)
}

pub(super) fn groups(
    v: &VerificationPreview,
    f: VirFunctionId,
    b: &mut LogicBudget,
) -> Result<Vec<(Point, Premise)>, E> {
    let unit = v.validated_unit().ok_or(E::Unchecked)?.as_unit();
    let mut sites = BTreeMap::<_, Vec<_>>::new();
    for a in unit.specs.predicate_actions() {
        charge(b, 1)?;
        if a.location.function() == f {
            sites.entry(a.location).or_default().push(a);
        }
    }
    let mut out = vec![];
    for (location, actions) in sites {
        if !actions
            .iter()
            .any(|a| matches!(a.kind, Action::Fold { .. }))
        {
            continue;
        }
        let snap = instruction(v, location, None, None, b)?;
        let first = actions[0];
        let def = unit
            .specs
            .predicates()
            .get(first.predicate.get() as usize)
            .ok_or(E::Unsupported)?;
        let module = unit
            .source_map
            .source_span_for_origin(def.origin)
            .ok_or(E::Unsupported)?
            .source
            .get();
        let folds = predicate::decode_folds(unit, &actions, module).map_err(|_| E::Unsupported)?;
        let p = snap
            .raw
            .regroup(&unit.memory, &folds, snap.after, out.len(), b)?;
        let at = Point::Group {
            first: Site {
                phase: Phase::AfterAction(first.id),
                ..snap.site
            },
            count: folds.len(),
        };
        out.push((at, p));
    }
    Ok(out)
}

pub(super) fn store(
    v: &VerificationPreview,
    f: VirFunctionId,
    location: VirLocation,
    b: &mut LogicBudget,
) -> Result<(Point, Premise), E> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = location
    else {
        return Err(E::Unsupported);
    };
    if function != f || ordinal == 0 {
        return Err(E::Unsupported);
    }
    let snap = instruction(v, location, None, None, b)?;
    let (I::Write {
        pointer,
        permission,
        access,
        ..
    }
    | I::Store {
        pointer,
        permission,
        access,
        ..
    }) = *snap.op
    else {
        return Err(E::Unsupported);
    };
    let prior = VirLocation::Instruction {
        function,
        block,
        ordinal: ordinal - 1,
    };
    let input = algebra::borrowed(v, prior, b)?;
    let output = algebra::borrowed(v, location, b)?;
    let Some(AbstractValue::Pointer(p)) = snap.before.value(pointer) else {
        return Err(E::Unsupported);
    };
    let AbstractProvenance::Known(id) = p.provenance() else {
        return Err(E::Unsupported);
    };
    let owner = input.owners.get(&id).ok_or(E::Unsupported)?;
    if !matches!(owner.carrier, algebra::Carrier::Direct(x) if x.permission == permission)
        || !input.loans.values().any(|l| l.allocation == id)
        || &snap.raw != snap.after
        || snap.before.loans() != snap.raw.loans()
        || snap
            .before
            .allocations()
            .iter()
            .any(|(&k, a)| k != id && snap.raw.allocation(k) != Some(a))
    {
        return Err(E::Transfer(location));
    }
    let memory = v.validated_unit().ok_or(E::Unchecked)?.runtime().memory;
    let size = memory
        .object_shape(access)
        .map_err(|_| E::Unsupported)?
        .size_bytes();
    let range = ByteRange::from_start_and_length(
        p.offset_bytes().exact_value().ok_or(E::Unsupported)?,
        size,
    )
    .map_err(|_| E::Unsupported)?;
    let required = ResourceDelta {
        flows: vec![algebra::Flow {
            source: id,
            destination: Some(owner.clone()),
        }],
        frame: input.owners.keys().copied().filter(|k| *k != id).collect(),
        accesses: vec![algebra::Access {
            allocation: id,
            range,
            mode: Mode::Write,
            field: None,
        }],
        returned_buffers: BTreeMap::new(),
        invalidated: BTreeSet::new(),
    };
    let mut premise = Premise {
        at: Boundary::Local(ordinal as usize),
        input,
        output,
        required,
        released: BTreeSet::new(),
    };
    premise.store(&snap.before, &snap.raw, memory, access, location, b)?;
    Ok((Point::Store(snap.site), premise))
}

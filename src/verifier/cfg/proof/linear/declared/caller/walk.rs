//! One visit per frozen (block, case), one obligation per actual arm.
//! Nothing here depends on the proposed proof, including reachability.
use super::*;
use crate::{
    VirBlockTarget,
    verifier::{algebra::Carrier, summary},
};
use std::{cell::RefCell, collections::VecDeque};

impl Frame {
    fn project(
        &self,
        target: &VirBlockTarget,
        dest: &crate::VirBasicBlock,
        owners: &[(Id, PredicateBinding)],
    ) -> Result<(Self, Vec<(Place, Place)>), R> {
        let mut out = Self {
            rows: self.rows.clone(),
            managers: self.managers.clone(),
            ..Self::default()
        };
        let mut moves = vec![];
        if self.rows.keys().copied().ne(owners.iter().map(|x| x.0)) {
            return Err(R::Owner);
        }
        for &(id, binding) in owners {
            out.rows.get_mut(&id).ok_or(R::Owner)?.binding = binding;
        }
        let mut pending = self.fragments.clone();
        for (&from, to) in target.arguments.iter().zip(&dest.parameters) {
            if self.fragments.contains(&from) {
                if !pending.remove(&from) {
                    return Err(R::Occupied);
                }
                moves.push((Place(from.get()), Place(to.id.get())));
                out.fragments.insert(to.id);
            }
            if self.spent.contains(&from) {
                out.spent.insert(to.id);
            }
        }
        if !pending.is_empty() {
            return Err(R::Outstanding);
        }
        Ok((out, moves))
    }
    fn compatible(&self, other: &Self) -> bool {
        self.managers == other.managers
            && self.fragments == other.fragments
            && self.spent == other.spent
            && self.rows.keys().eq(other.rows.keys())
            && self.rows.iter().all(|(id, r)| {
                r.words == other.rows[id].words && r.binding == other.rows[id].binding
            })
    }
}

// Prefer the identical whole case. Without an exact match a widened target
// must be unambiguous. Neither scalar sort order nor the proposal selects it.
fn destination(
    index: usize,
    from: ir::Incoming,
    edge: &ir::SuccessorState,
    candidates: &[ResourceState],
    cut: bool,
) -> Result<usize, E> {
    let exact = candidates.contains(&edge.state);
    let mut choices = candidates
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            if exact {
                *s == &edge.state
            } else {
                s.covers_cfg_case(&edge.state)
            }
        })
        .map(|(i, _)| i);
    match (choices.next(), choices.next()) {
        (Some(first), Some(second)) => Err(E::AmbiguousEdge {
            from,
            target: edge.block,
            cases: [first, second],
        }),
        (Some(i), None) => Ok(i),
        // An arbitrary scalar head is not necessarily a superset in the
        // ordinary join order. Only the audited cut establishes it.
        (None, None) if cut && candidates.len() == 1 => Ok(0),
        _ => Err(E::Step {
            index,
            reason: R::Frame,
        }),
    }
}

pub(in super::super) fn recover(
    program: &ResolvedVirUnit<'_>,
    checks: &Checks,
    p: &Declaration,
    env: &Environment<'_>,
    b: &mut LogicBudget,
) -> Result<Graph, E> {
    let unit = program.as_unit();
    let proof = &checks[&unit.runtime.entry];
    let cfg = proof.cfg();
    let f = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == unit.runtime.entry)
        .ok_or(E::Schema)?;
    if !f.signature.parameters.is_empty()
        || (!cfg.loop_blocks().is_empty() && !cfg.closure_audited())
        || !unit.specs.predicate_actions().is_empty()
    {
        return Err(E::Unsupported);
    }
    let slots = vec![Slot {
        field: p.field,
        empty: p.words[0],
        full: p.words[1],
    }];
    let mut uses = BTreeMap::<_, Vec<_>>::new();
    charge(b, proof.summary().call_uses.len())?;
    for call in &proof.summary().call_uses {
        let obs = &call.observation;
        let Some(VerifierFindingSite::Runtime(location)) = obs.finding.map(|x| x.site()) else {
            return Err(E::Unsupported);
        };
        uses.entry((location, obs.case_ordinal))
            .or_default()
            .push(call);
    }
    let mut body = Body {
        uses,
        program,
        checks,
        p,
        layout: Layout::resolve(&unit.memory, &slots)?,
        allocations: BTreeSet::new(),
        started: false,
    };
    let prefix = ir::Goal {
        binding: Binding {
            summary: proof.summary().binding.clone(),
            versions: crate::CompilerVersions::CURRENT,
        },
        entry: f.entry,
        objectives: vec![],
        instructions: 0,
        exits: 0,
    };
    let mut g = Graph {
        binders: BTreeMap::new(),
        tails: vec![],
        prefix,
        slots,
        events: vec![],
        objectives: vec![],
        edges: vec![],
        routes: vec![],
        dead: vec![],
        exits: 0,
    };
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|bb| (bb.id, bb)).collect();
    let config = env.config;
    // Only the final obligations identify selected clauses. Failed candidate
    // attempts are not assumptions. Keep arm identity even on a shared head.
    use ir::{CfgObligationOrigin as Origin, ResourceObligationKind as Kind};
    let mut selected = BTreeSet::new();
    let mut cut = BTreeMap::new();
    let mut preserved = BTreeSet::new();
    for ob in cfg.obligations() {
        let (arm, target) = match ob.origin() {
            Origin::Jump { target } | Origin::BranchThen { target } => (0, target),
            Origin::BranchElse { target } => (1, target),
            _ => continue,
        };
        let edge = (ob.block(), arm, target);
        match ob.obligation().kind() {
            Kind::LoopInvariantEstablished {
                invariant,
                back_edge,
            } => {
                selected.insert(invariant);
                cut.entry(edge).or_insert((invariant, back_edge));
            }
            Kind::LoopResourcesPreserved { invariant } => {
                preserved.insert((edge, invariant));
            }
            _ => (),
        }
    }
    let anchors = ir::loops::Induction::new(program, f, config, &selected, Some(env.registry))
        .map_err(|_| E::Unsupported)?
        .anchors();
    let journal = RefCell::new(summary::EffectJournal::default());
    let context = ir::BlockEvaluationContext {
        function_entry: cfg.function_entry_state(),
        loop_blocks: cfg.loop_blocks(),
        scalar_anchors: &anchors,
        summary_context: summary::SummaryTransferContext {
            site: None,
            case_ordinal: 0,
            audit_limit: config.max_summary_evidence,
            registry: Some(env.registry),
            journal: &journal,
            limit: config.max_relation_evidence,
        },
        relation_sources: &crate::verifier::relation::audit::SourceIndex::new(program, f),
        program,
        function: f,
        blocks: &blocks,
        contracts: Some(env.contracts),
        instruction_sites: &ir::assign_instruction_sites(&blocks).map_err(|_| E::Unsupported)?,
        loan_limits: config.loan_limits(),
        config,
    };
    let key = (f.entry, 0);
    let mut inputs = BTreeMap::from([(key, Frame::default())]);
    let mut queue = VecDeque::from([(key, None)]);
    charge(b, p.operations.len() + blocks.len())?;
    while let Some(((id, case), incoming)) = queue.pop_front() {
        let bb = blocks[&id];
        let frozen = cfg.block(id).ok_or(E::Schema)?;
        let entry = frozen.entry_conditional_state();
        let mut before = entry.cases().get(case).ok_or(E::Schema)?;
        let mut t = inputs[&(id, case)].clone();
        let start = g.events.len();
        g.binders.insert((id, case), revision(start));
        let err = |reason| E::Step {
            index: start,
            reason,
        };
        if id == f.entry && (before != context.function_entry || entry.cases().len() != 1) {
            return Err(err(R::Input));
        }
        charge(b, bb.instructions.len() + 1)?;
        let site = Site {
            location: VirLocation::Terminator {
                function: f.id,
                block: id,
            },
            case,
            incoming,
            instance: None,
            phase: Phase::Control,
        };
        for (i, op) in bb.instructions.iter().enumerate() {
            *journal.borrow_mut() = summary::EffectJournal::default();
            let location = VirLocation::Instruction {
                function: f.id,
                block: id,
                ordinal: i as u64,
            };
            let site = Site {
                location,
                instance: Some(context.instruction_sites[&(id, i)]),
                phase: Phase::Instruction,
                ..site
            };
            let eval = ir::evaluate_block_step(&context, bb, before, case, i, None, |_| {})
                .map_err(|_| ir::Failure::Transfer(location))?;
            let states = frozen
                .instruction_conditional_states()
                .get(i)
                .ok_or(E::Schema)?
                .cases();
            let after = states.get(case).ok_or(err(R::Frame))?;
            let j = journal.borrow();
            // No implicit permutation, collapse or choice of call outcomes.
            if states.len() != entry.cases().len()
                || eval.outcomes.as_slice() != std::slice::from_ref(after)
                || j.audit_overflow
                || j.incomplete
                || !eval.obligations.iter().all(|o| o.obligation().is_proven())
            {
                return Err(ir::Failure::Transfer(location).into());
            }
            if !body.started && !matches!(op.instruction, I::Call { .. }) {
                g.prefix.instructions += 1;
            }
            body.step(
                Instruction {
                    site,
                    inst: &op.instruction,
                    before,
                    after,
                    calls: &j.calls,
                },
                &mut t,
                &mut g,
                b,
            )?;
            before = after;
        }
        if t.loan.is_some()
            || !body.started
            || frozen.exit_conditional_state().cases().get(case) != Some(before)
        {
            return Err(err(R::Effect));
        }
        let eval = ir::evaluate_block_step(
            &context,
            bb,
            before,
            case,
            bb.instructions.len(),
            None,
            |_| {},
        )
        .map_err(|_| ir::Failure::Transfer(site.location))?;
        if !eval.obligations.iter().all(|o| o.obligation().is_proven()) {
            return Err(err(R::Effect));
        }
        let step = g.events.len();
        let mut site = site;
        let banned = |x: &VirValueId| t.fragments.contains(x) || t.spent.contains(x);
        let (effect, targets) = match &bb.terminator.terminator {
            VirTerminator::Return { values } => {
                if values.iter().any(banned) || !eval.successors.is_empty() {
                    return Err(err(R::Stale));
                }
                let result = eval.returned.ok_or(err(R::Effect))?;
                let n = cfg
                    .returns()
                    .iter()
                    .position(|r| r == &result)
                    .ok_or(err(R::Site))?;
                site.phase = Phase::Exit(n);
                g.exits += 1;
                (Effect::Return, vec![])
            }
            VirTerminator::Jump { target } => (Effect::Jump(target.block), vec![target]),
            VirTerminator::Branch {
                condition,
                then_target,
                else_target,
            } => {
                if banned(condition) {
                    return Err(err(R::Stale));
                }
                (
                    Effect::Branch([then_target.block, else_target.block]),
                    vec![then_target, else_target],
                )
            }
        };
        t.emit(&mut g, site, Action::Control, effect, b)?;
        let first = g.edges.len();
        for (arm, target) in targets.into_iter().enumerate() {
            let from = ir::Incoming {
                block: id,
                case,
                arm: arm as u8,
            };
            let Some(edge) = eval.successors.iter().find(|s| s.edge_ordinal == from.arm) else {
                if !matches!(effect, Effect::Branch(_)) {
                    return Err(err(R::Site));
                }
                g.dead.push(from);
                continue;
            };
            if edge.block != target.block || edge.block == f.entry {
                return Err(err(R::Site));
            }
            let candidates = cfg
                .block(edge.block)
                .ok_or(E::Schema)?
                .entry_conditional_state()
                .cases();
            charge(b, candidates.len() + target.arguments.len())?;
            let k = (id, from.arm, edge.block);
            let audited = cfg.closure_audited()
                && cut
                    .get(&k)
                    .is_some_and(|&(inv, back)| !back || preserved.contains(&(k, inv)));
            let dest = destination(step, from, edge, candidates, audited)?;
            let product = algebra::physical::direct_cut(&edge.state, &unit.memory, p.owner, b)?;
            let mut owners = vec![];
            for (&original, o) in &product.owners {
                let Carrier::Direct(binding) = o.carrier else {
                    return Err(err(R::Owner));
                };
                if direct_binding(&candidates[dest], &unit.memory, p.owner, binding)? != original {
                    return Err(err(R::Owner));
                }
                owners.push((original, binding));
            }
            let (frame, moves) = t
                .project(target, blocks[&edge.block], &owners)
                .map_err(err)?;
            let to = (edge.block, dest);
            if let Some(old) = inputs.get(&to) {
                if !old.compatible(&frame) {
                    return Err(err(R::Frame));
                }
            } else {
                inputs.insert(to, frame);
                queue.push_back((to, Some(from)));
            }
            g.edges.push(Edge {
                from,
                step,
                to,
                owners,
                moves,
            });
        }
        if g.edges.len() - first != eval.successors.len() {
            return Err(err(R::Site));
        }
        g.routes.push(Route {
            key: (id, case),
            steps: start..step + 1,
            edges: first..g.edges.len(),
        });
    }
    for (&block, bb) in cfg.blocks() {
        for case in 0..bb.entry_conditional_state().cases().len() {
            if !inputs.contains_key(&(block, case)) {
                return Err(E::Uncovered { block, case });
            }
        }
    }
    if g.exits == 0 || g.exits != cfg.returns().len() {
        return Err(E::Unsupported);
    }
    Ok(g)
}

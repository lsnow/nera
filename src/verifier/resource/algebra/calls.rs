//! Stored products pair each incoming case and each raw outcome. Other
//! transports require a unique pair. Rebind formal coordinates to actual
//! SSA and sealed slots; the substitution printed in an audit is not authority.
use super::*;
use crate::verifier::summary::{
    Knowledge::Known, ResourceName as Name, SummaryEffects, SummaryRange,
};
use crate::{
    VirFunctionId, VirInstruction, VirMemorySchema, VirValue, verification::VerificationPreview,
};
use boundary::{Application, Destination, Frame, Outcome, Partition};

mod lifetime;
mod positions;
mod transport;
pub(crate) use lifetime::Lifetime;
use transport::Transport;

#[cfg(test)]
fn preview(lib: &str, src: &str, client: &str, app: &str) -> VerificationPreview {
    use crate::{
        SourceFile,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let files = [(lib, src), (client, app)]
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        format!("{client}::main"),
    )
    .unwrap()
    .verify(client)
    .unwrap();
    assert!(v.is_checked());
    v
}

#[derive(Clone, Copy)]
pub(super) enum Source<'a> {
    Independent(&'a VerificationPreview),
    Linked(&'a crate::session::LinkedApplication<'a>),
}
pub(in crate::verifier) fn capture(
    state: &ResourceState,
    memory: &VirMemorySchema,
    b: &mut LogicBudget,
) -> Check<ResourceFootprint> {
    project(state, memory, b, ResourceState::forest_footprint)
}
fn project(
    state: &ResourceState,
    memory: &VirMemorySchema,
    b: &mut LogicBudget,
    forest: fn(&ResourceState, &mut ResourceFootprint, &mut LogicBudget) -> Check<()>,
) -> Check<ResourceFootprint> {
    if !state.predicates.inductive.is_empty()
        || !state.predicates.sealed_inductive.is_empty()
        || state.predicates.extraction.is_some()
    {
        return Err(E::Unsupported);
    }
    let mut out = ResourceFootprint::default();
    state.finite_footprint(memory, &mut out, b)?;
    forest(state, &mut out, b)?;
    out.loans_from(state, b)?;
    for (&id, a) in state.allocations() {
        if a.ownership() != OwnershipState::Unowned && !out.owners.contains_key(&id) {
            return Err(E::Source(id));
        }
    }
    Ok(out)
}

struct Pair<'a> {
    before: &'a ResourceState,
    after: &'a ResourceState,
    args: &'a [VirValueId],
    results: &'a [VirValue],
}

impl Pair<'_> {
    fn buffer(
        &self,
        id: Id,
        port: PredicateBinding,
        output: u32,
    ) -> Check<(VirValueId, VirValueId)> {
        let PredicateBinding {
            pointer,
            permission: src,
        } = port;
        let dest = self.results.get(output as usize).ok_or(E::Storage)?.id;
        let Some(AbstractValue::Pointer(p)) = self.before.value(pointer).copied() else {
            return Err(E::Storage);
        };
        let a = self.before.allocation(id).ok_or(E::Storage)?;
        let range = ByteRange::new(0, a.size_bytes()).map_err(|_| E::Storage)?;
        let q = AbstractPermission::new(
            AbstractProvenance::Known(id),
            AbstractByteRange::Exact(range),
            AccessPermission::Write,
            FreeCapability::No,
        );
        if p.provenance() != q.provenance()
            || p.offset_bytes().exact_value() != Some(0)
            || p.domain() != crate::VirPointerDomain::Allocation
            || a.liveness() != LivenessState::Live
            || a.ownership() != OwnershipState::Unowned
            || self.before.value(src) != Some(&AbstractValue::Permission(q))
            || self.before.value(dest).is_some()
            || self.after.value(src)
                != Some(&AbstractValue::Permission(
                    q.with_availability(PermissionAvailability::Consumed),
                ))
            || self.after.value(dest) != Some(&AbstractValue::Permission(q))
            || self.after.allocation(id).is_none_or(|x| {
                x.liveness() != LivenessState::Live || x.size_bytes() != a.size_bytes()
            })
        {
            return Err(E::Storage);
        }
        Ok((src, dest))
    }

    fn frame(
        &self,
        participants: &BTreeSet<Id>,
        input: &ResourceFootprint,
        output: &ResourceFootprint,
        fresh: &BTreeSet<Id>,
    ) -> Check<()> {
        if fresh
            .iter()
            .any(|id| self.before.allocation(*id).is_some() || self.after.allocation(*id).is_none())
            || !self.before.allocations().keys().eq(self
                .after
                .allocations()
                .keys()
                .filter(|id| !fresh.contains(id)))
            || self.before.loans() != self.after.loans()
            || self.before.values().len() + self.results.len() != self.after.values().len()
            || output.buffers.len()
                != self
                    .results
                    .iter()
                    .filter(|r| r.ty == crate::VirType::Permission)
                    .count()
        {
            return Err(E::Effect);
        }
        for (&id, a) in self.before.allocations() {
            if !participants.contains(&id) && self.after.allocation(id) != Some(a) {
                return Err(E::Frame(id));
            }
        }
        let changed = input.buffers.values().copied().collect::<BTreeSet<_>>();
        for (&ssa, v) in self.before.values() {
            if !changed.contains(&ssa) && self.after.value(ssa) != Some(v) {
                return Err(E::Storage);
            }
        }
        for (&id, row) in &input.owners {
            if participants.contains(&id) {
                continue;
            }
            let same = match row.seal {
                Seal::Finite { holder, .. } => {
                    self.before.predicates.finite.get(&holder)
                        == self.after.predicates.finite.get(&holder)
                }
                Seal::Recursive { holder, .. } => {
                    self.before.predicates.compositions.get(&holder)
                        == self.after.predicates.compositions.get(&holder)
                }
                Seal::Local => false,
            };
            if !same {
                return Err(E::Frame(id));
            }
        }
        Ok(())
    }
}

fn effects(
    resources: &[crate::verifier::summary::audit::ResourceSubstitution],
    effects: &SummaryEffects,
    b: &mut LogicBudget,
) -> Check<Vec<Access>> {
    let (Known(read), Known(write), Known(free)) =
        (&effects.may_read, &effects.may_write, &effects.may_free)
    else {
        return Err(E::Effect);
    };
    if !free.is_empty() {
        return Err(E::Effect);
    }
    let mut accesses = vec![];
    for (mode, items) in [(Mode::Read, read), (Mode::Write, write)] {
        for item in items {
            charge(b, 1 + resources.len())?;
            let SummaryRange::Exact(range) = item.range else {
                return Err(E::Effect);
            };
            let mut matched = false;
            for s in resources.iter().filter(|s| s.formal == item.resource) {
                if s.base != 0 || range.end() > s.size || range.is_empty() {
                    return Err(E::Range(s.allocation));
                }
                accesses.push(Access {
                    allocation: s.allocation,
                    range,
                    mode,
                    field: None,
                });
                matched = true;
            }
            // A verified empty child set has no cells. No other missing
            // substitution can discharge an effect.
            if !matched {
                let Name::InductiveChild { parameter } = item.resource else {
                    return Err(E::Effect);
                };
                let root = Name::Input {
                    parameter,
                    payload_offsets: vec![],
                };
                if range.is_empty()
                    || !resources
                        .iter()
                        .any(|s| s.formal == root && range.end() <= s.size)
                {
                    return Err(E::Effect);
                }
            }
        }
    }
    Ok(accesses)
}

fn bind(
    transport: &Transport<'_>,
    o: &Outcome<'_>,
    pair: &Pair<'_>,
    input: &mut ResourceFootprint,
    output: &mut ResourceFootprint,
    b: &mut LogicBudget,
) -> Check<ResourceDelta> {
    let mut participants = BTreeSet::new();
    // Root destinations come from the formal world, not a search for any
    // compatible post-state payload. Hidden slots were replayed by apply.
    let mut routes = BTreeMap::new();
    let mut returned_buffers = BTreeMap::new();
    let root = |parameter| Name::Input {
        parameter,
        payload_offsets: vec![],
    };
    let actual = |name: &Name| transport.actuals.get(name).copied().ok_or(E::Storage);
    let port = |parameter: &usize| transport.ports.get(parameter).copied().ok_or(E::Storage);
    for s in &transport.rows {
        let id = s.allocation;
        if !participants.insert(id)
            || s.base != 0
            || pair
                .before
                .allocation(id)
                .is_none_or(|x| x.size_bytes() != s.size)
        {
            return Err(E::Source(id));
        }
        if let Name::InductiveChild { parameter } = s.formal {
            let mut cursor = id;
            while let Some(Owner {
                carrier: Carrier::Attached { parent, .. },
                ..
            }) = input.owners.get(&cursor)
            {
                charge(b, 1)?;
                cursor = *parent;
            }
            if cursor == id || cursor != actual(&root(parameter))? {
                return Err(E::Source(id));
            }
            let Some(carrier @ Carrier::Attached { .. }) =
                output.owners.get(&id).map(|r| r.carrier)
            else {
                return Err(E::Destination(id));
            };
            routes.insert(id, carrier);
        }
    }
    for (&formal, &destination) in &o.destinations {
        let Name::Input {
            parameter,
            payload_offsets,
        } = formal
        else {
            return Err(E::Unsupported);
        };
        let id = actual(formal)?;
        match destination {
            Destination::Storage { permission } if payload_offsets.is_empty() => {
                let (old, new) = pair.buffer(id, port(parameter)?, permission)?;
                input.buffers.insert(id, old);
                output.buffers.insert(id, new);
                returned_buffers.insert(id, new);
            }
            Destination::Stored { buffer, key } => {
                let row = input.owners.get(&id).ok_or(E::Source(id))?;
                match (payload_offsets.as_slice(), row.carrier) {
                    ([], Carrier::Direct(binding)) if port(parameter)? == binding => {}
                    ([offset], Carrier::Stored(storage, slot))
                        if storage == actual(&root(*parameter))?
                            && slot.offset_bytes() == *offset =>
                    {
                        if pair
                            .after
                            .allocation(storage)
                            .is_none_or(|x| x.resource_payload(slot) != MovePathState::Moved)
                        {
                            return Err(E::Storage);
                        }
                    }
                    _ => return Err(E::Source(id)),
                }
                let storage = actual(buffer)?;
                if pair
                    .before
                    .allocation(storage)
                    .is_none_or(|x| x.resource_payload(key) != MovePathState::Moved)
                    || routes.insert(id, Carrier::Stored(storage, key)).is_some()
                {
                    return Err(E::Destination(id));
                }
            }
            _ => return Err(E::Unsupported),
        }
    }
    for (&id, row) in &input.owners {
        let parent = match row.carrier {
            Carrier::Stored(storage, _) => storage,
            Carrier::Attached { parent, .. } => parent,
            Carrier::Direct(_) => continue,
        };
        if participants.contains(&id) != participants.contains(&parent) {
            return Err(E::Source(id));
        }
    }
    if output.buffers.len() != pair.results.len() {
        return Err(E::Storage);
    }
    pair.frame(&participants, input, output, &BTreeSet::new())?;
    if routes.is_empty() || routes.len() + returned_buffers.len() != participants.len() {
        return Err(E::Unsupported);
    }
    let mut flows = Vec::with_capacity(routes.len());
    for (source, carrier) in routes {
        let mut destination = input.owners.get(&source).ok_or(E::Source(source))?.clone();
        destination.carrier = carrier;
        // Local holder names are not part of an ABI. Bind the new seal to
        // the checked ledger, retaining the original source's type and size.
        destination.seal = output
            .owners
            .get(&source)
            .ok_or(E::Destination(source))?
            .seal;
        flows.push(Flow {
            source,
            destination: Some(destination),
        });
    }
    Ok(ResourceDelta {
        flows,
        returned_buffers,
        frame: input
            .owners
            .keys()
            .filter(|id| !participants.contains(id))
            .copied()
            .collect(),
        accesses: effects(&transport.rows, &o.world.effects, b)?,
        invalidated: BTreeSet::new(),
    })
}

/// Check every uniquely paired world of a packed redistribution
/// in this preview. A successful report does not authorize the next call.
pub fn calls(v: &VerificationPreview, callee: VirFunctionId, b: &mut LogicBudget) -> Check<Report> {
    verify(Source::Independent(v), callee, b)
}

/// Only the live link can use the committed transfer. Both Selection::select
/// calls check the *whole* pre-forest and graft::apply checks the post-forest.
/// Use that exact pair, never a snapshot or a caller-selected replacement.
pub(crate) fn linked_calls(
    link: &crate::session::LinkedApplication<'_>,
    callee: VirFunctionId,
    b: &mut LogicBudget,
) -> Check<Report> {
    verify(Source::Linked(link), callee, b)
}
impl<'a> Source<'a> {
    fn preview(self) -> &'a VerificationPreview {
        match self {
            Source::Independent(v) => v,
            Source::Linked(link) => link.preview(),
        }
    }
}
fn verify(source: Source<'_>, callee: VirFunctionId, b: &mut LogicBudget) -> Check<Report> {
    let start = b.remaining();
    let mut steps = Vec::new();
    walk(source, callee, b, &mut ledger::Sink::Record(&mut steps))?;
    Ok(Report {
        steps,
        logic_steps: start - b.remaining(),
    })
}

pub(super) fn walk(
    source: Source<'_>,
    callee: VirFunctionId,
    b: &mut LogicBudget,
    sink: &mut ledger::Sink<'_>,
) -> Check<()> {
    let v = source.preview();
    let t = boundary::observe(v, callee).map_err(E::Boundary)?;
    if t.applications.is_empty() {
        return Err(E::Unpaired);
    }
    let unit = v.validated_unit().ok_or(E::Unsupported)?;
    let runtime = unit.runtime();
    let resolved = unit.resolve().map_err(|_| E::Unpaired)?;
    let report = v.verification().ok_or(E::Unsupported)?;
    let verified = report.functions();
    let mut coverage = boundary::stored_product(t.abi, &t.outcomes)
        .then(|| transport::Coverage::new(&resolved, report, callee))
        .transpose()?;
    for a in &t.applications {
        let Frame::Compared { changed, .. } = &a.frame else {
            return Err(E::Unpaired);
        };
        if let Some(id) = changed.first() {
            return Err(E::Frame(*id));
        }
        let VirLocation::Instruction {
            function,
            block,
            ordinal,
        } = a.site
        else {
            return Err(E::Unpaired);
        };
        let i = usize::try_from(ordinal).map_err(|_| E::Unpaired)?;
        let cfg = verified[&function].cfg().block(block).ok_or(E::Unpaired)?;
        let states = cfg.instruction_conditional_states();
        let before = if i == 0 {
            cfg.entry_conditional_state()
        } else {
            &states[i - 1]
        };
        let (before, after, at, o) = if let Some(coverage) = &mut coverage {
            let case = a.case_ordinal;
            let (ordinal, exit) = coverage.take(a.site, case)?;
            let posts = cfg.indirect_outcomes(i, case).ok_or(E::Unpaired)?;
            let formal = t
                .outcomes
                .iter()
                .find(|o| o.world.return_evidence == exit)
                .ok_or(E::Unpaired)?;
            let at = if before.cases().len() == 1 && posts.len() == 1 {
                Boundary::Application(a.site)
            } else {
                Boundary::ApplicationWorld {
                    site: a.site,
                    case,
                    outcome: ordinal,
                }
            };
            (
                before.cases().get(case).ok_or(E::Unpaired)?,
                &posts[ordinal],
                at,
                formal,
            )
        } else {
            let ([before], [after]) = (before.cases(), states[i].cases()) else {
                return Err(E::Unpaired);
            };
            let o = t
                .outcomes
                .iter()
                .find(|o| {
                    o.alternative == a.instance.alternative
                        && o.world.return_evidence == a.instance.return_evidence
                })
                .ok_or(E::Unpaired)?;
            (before, after, Boundary::Application(a.site), o)
        };
        let op = &runtime
            .functions
            .iter()
            .find(|f| f.id == function)
            .and_then(|f| f.blocks.iter().find(|x| x.id == block))
            .and_then(|x| x.instructions.get(i))
            .ok_or(E::Unpaired)?
            .instruction;
        let VirInstruction::Call {
            arguments: args,
            results,
            target,
        } = op
        else {
            return Err(E::Unpaired);
        };
        if resolved.runtime().call_target_id(target) != Some(callee) {
            return Err(E::Unpaired);
        }
        let pair = Pair {
            before,
            after,
            args,
            results,
        };
        charge(b, 1 + before.allocations().len() + before.values().len())?;
        let summary = verified[&callee].summary();
        let transport = pair.recover(&t, o, summary, runtime.memory, a)?;
        charge(b, transport.rows.len())?;
        match o.partition {
            Partition::Positions { .. } => {
                let proof = summary.graft.as_ref().ok_or(E::Unsupported)?;
                match source {
                    Source::Linked(_) => {
                        if proof.exits.get(o.world.return_evidence).is_none() {
                            return Err(E::Generation);
                        }
                    }
                    Source::Independent(_) => {
                        let replayed = inductive::composition::graft::apply(
                            before, &resolved, callee, args, results, summary, b,
                        )
                        .map_err(|e| {
                            if e == inductive::extraction::ExtractionFailure::Budget {
                                E::Budget
                            } else {
                                E::Generation
                            }
                        })?;
                        if replayed.evidence != o.world.return_evidence || &replayed.state != after
                        {
                            return Err(E::Generation);
                        }
                    }
                }
            }
            Partition::Ordinary
                if before.predicates.compositions.is_empty()
                    && after.predicates.compositions.is_empty()
                    && before.next_predicate_scope == after.next_predicate_scope => {}
            _ => return Err(E::Unsupported),
        }
        let mut snapshot = |state: &ResourceState| match source {
            Source::Independent(_) => capture(state, runtime.memory, b),
            Source::Linked(_) => project(state, runtime.memory, b, ResourceState::forest_rows),
        };
        let mut input = snapshot(before)?;
        let mut output = snapshot(after)?;
        if matches!(source, Source::Linked(_)) && matches!(o.partition, Partition::Positions { .. })
        {
            positions::check(&t, &transport.actuals, o, &input, &output, b)?;
            before.closed_frame(after, b)?;
        }
        let delta = bind(&transport, o, &pair, &mut input, &mut output, b)?;
        if matches!(sink, ledger::Sink::Gather(_)) {
            physical::initialized(before, &input, b)?;
            physical::initialized(after, &output, b)?;
        }
        ledger::record(sink, at, &mut input, &output, delta, &BTreeSet::new(), b)?;
    }
    if let Some(coverage) = coverage {
        coverage.finish()?;
    }
    Ok(())
}

#[test]
fn unknown_effects_or_an_unmapped_child_are_not_an_empty_frame() {
    use crate::verifier::summary::{Knowledge::Unknown, SummaryFootprint};
    let mut e = SummaryEffects {
        may_read: Known(vec![]),
        may_write: Known(vec![]),
        may_free: Known(vec![]),
    };
    let check = |e: &SummaryEffects| effects(&[], e, &mut LogicBudget::default());
    assert_eq!(check(&e), Ok(vec![]));
    for bad in [
        SummaryEffects {
            may_read: Unknown,
            ..e.clone()
        },
        SummaryEffects {
            may_write: Unknown,
            ..e.clone()
        },
        SummaryEffects {
            may_free: Unknown,
            ..e.clone()
        },
    ] {
        assert_eq!(check(&bad), Err(E::Effect));
    }
    e.may_write = Known(vec![SummaryFootprint {
        resource: Name::InductiveChild { parameter: 0 },
        range: SummaryRange::Exact(ByteRange::new(0, 8).unwrap()),
    }]);
    assert_eq!(check(&e), Err(E::Effect));
}

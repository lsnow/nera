//! Opaque input identity and checked return disposition. This adapter records
//! interface coordinates; resource checks retain allocation and package IDs.
//! These diagnostic records cannot authorize an ordinary call on their own.
use super::*;
use crate::predicate_logic::{LogicType, WitnessInput};
use crate::verifier::contract::inductive::Interface;
use crate::verifier::{AbstractValue, FunctionCfgAnalysis, ResourceState};
use crate::{VirAbiSignature, VirFunction, VirMemoryAccess, VirMemorySchema, VirPredicateId};
#[cfg(test)]
mod calls;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveInput {
    /// Scoped by the summary's exact unit binding, including the declaration.
    pub predicate: VirPredicateId,
    pub pointer: usize,
    pub permission: usize,
    /// Frozen pre-state arguments, in declaration order; types remain nominal.
    pub arguments: Vec<(LogicType<VirMemoryAccess>, ValueReference)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveReturn {
    pub return_evidence: usize,
    /// Index into `InductiveSummary.inputs`, never a callee-local package ID.
    pub input: usize,
    pub pointer: usize,
    pub permission: usize,
    pub arguments: Vec<(LogicType<VirMemoryAccess>, ValueReference)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveSummary {
    /// A sealed branching input is not an exposable single-tail segment.
    pub branching: bool,
    pub in_place: bool,
    /// Every normal world retires the ABI owner. The caller keeps its own
    /// sealed direct child, not a newly produced result package.
    pub consumes_head: bool,
    /// Full footprint is the separated attached segment. The ordinary ABI
    /// resource records describe its root only, never a list of descendants.
    pub consumes_segment: bool,
    /// Raw address only: the pre-state recursive field, or end on Base.
    /// All normal exits replay this relation against their own opening.
    pub returns_successor: bool,
    pub inputs: Vec<InductiveInput>,
    /// One disposition per unchanged world; empty for consuming leaves.
    pub returns: Vec<InductiveReturn>,
}

fn arguments(
    metadata: &crate::VirPredicateInterface,
) -> Result<Vec<(LogicType<VirMemoryAccess>, ValueReference)>, SummaryValidationError> {
    metadata
        .arguments
        .inputs
        .iter()
        .map(|(ty, input)| {
            let reference = match input {
                WitnessInput::Scalar(slot) => ValueReference {
                    epoch: ValueEpoch::Pre,
                    coordinate: ValueCoordinate::Parameter(*slot as usize),
                },
                WitnessInput::Result(slot) if metadata.ensures => ValueReference {
                    epoch: ValueEpoch::Post,
                    coordinate: ValueCoordinate::Result(*slot as usize),
                },
                _ => return Err(SummaryValidationError::Resource),
            };
            Ok((*ty, reference))
        })
        .collect()
}

fn layout(
    interface: &Interface,
    return_count: usize,
) -> Result<InductiveSummary, SummaryValidationError> {
    let (requires, ensures) = interface.metadata();
    let [(pointer, permission)] = requires.bindings.as_slice() else {
        return Err(SummaryValidationError::Resource);
    };
    let input = InductiveInput {
        predicate: requires.predicate,
        pointer: *pointer as usize,
        permission: *permission as usize,
        arguments: arguments(requires)?,
    };
    let Some(ensures) = ensures else {
        return Ok(InductiveSummary {
            branching: false,
            in_place: false,
            consumes_head: interface.consumes_head(),
            consumes_segment: interface.consumes_segment,
            returns_successor: interface.returns_successor,
            inputs: vec![input],
            returns: Vec::new(),
        });
    };
    let [(pointer, permission)] = ensures.bindings.as_slice() else {
        return Err(SummaryValidationError::Resource);
    };
    let arguments = arguments(ensures)?;
    Ok(InductiveSummary {
        branching: interface.branching(),
        in_place: interface.is_borrowed(),
        consumes_head: false,
        consumes_segment: false,
        returns_successor: false,
        inputs: vec![input],
        returns: (0..return_count)
            .map(|return_evidence| InductiveReturn {
                return_evidence,
                input: 0,
                pointer: *pointer as usize,
                permission: *permission as usize,
                arguments: arguments.clone(),
            })
            .collect(),
    })
}

/// The first callable profile returns only the same sealed owner and has no
/// externally visible mutation. The input head and authenticated descendants
/// may be temporarily written through checked local loans. Body
/// verification proves exact restoration before returning the package. All
/// return worlds must agree; guards do not let a caller select a convenient
/// disposition. SCC hypotheses stay out.
pub(super) fn callable_profile(summary: &FunctionSummary) -> bool {
    let Some(package) = &summary.inductive else {
        return false;
    };
    if summary.inductive != summary.inductive_shape || summary.recursion.is_some() {
        return false;
    }
    let [input] = package.inputs.as_slice() else {
        return false;
    };
    if package.branching
        && (package.consumes_head
            || package.consumes_segment
            || package.in_place
            || summary.effects.may_write != Knowledge::Known(vec![]))
    {
        return false;
    }
    if package.consumes_head || package.consumes_segment {
        return !(package.consumes_segment && (package.consumes_head || package.returns_successor))
            && consuming_callable(summary, package, input);
    }
    if package.returns_successor {
        return false;
    }
    if package.in_place {
        return borrowed_callable(summary, package);
    }
    let [VirType::Pointer { .. }, VirType::Permission] = summary.results.as_slice() else {
        return false;
    };
    if summary.parameters.get(input.permission) != Some(&VirType::Permission)
        || !matches!(
            summary.parameters.get(input.pointer),
            Some(VirType::Pointer { .. })
        )
        || summary
            .parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count()
            != 1
    {
        return false;
    }
    let Knowledge::Known(alternatives) = &summary.normal_returns else {
        return false;
    };
    let root = ResourceName::Input {
        parameter: input.pointer,
        payload_offsets: vec![],
    };
    let size = summary
        .input_resources
        .iter()
        .find(|r| r.name == root)
        .map(|r| r.size);
    let head_effects = |effects: &SummaryEffects| {
        [&effects.may_read, &effects.may_write]
            .iter()
            .all(|effects| {
                matches!(effects, Knowledge::Known(ranges) if ranges.iter().all(|r|
            (r.resource == root || r.resource == ResourceName::InductiveChild { parameter: input.pointer })
                && matches!(r.range, SummaryRange::Exact(range)
                if size.is_some_and(|size| range.end() <= size))))
            })
            && matches!(&effects.may_free, Knowledge::Known(e) if e.is_empty())
    };
    if !head_effects(&summary.effects)
        || summary.effects != summary.effects_shape
        || package.returns.len() != summary.return_count
        || package.returns.is_empty()
    {
        return false;
    }
    let resource = Knowledge::Known(ResourceName::Input {
        parameter: input.pointer,
        payload_offsets: vec![],
    });
    let mut seen = std::collections::BTreeSet::new();
    alternatives.iter().all(|a| !a.worlds.is_empty() && a.worlds.iter().all(|world| {
        let Some(disposition) = package.returns.get(world.return_evidence) else { return false; };
        disposition.return_evidence == world.return_evidence
            && seen.insert(world.return_evidence)
            && disposition.input == 0 && disposition.pointer == 0 && disposition.permission == 1
            && disposition.arguments.len() == input.arguments.len()
            && disposition.arguments.iter().zip(&input.arguments).all(|((ty, post), (pre_ty, pre))| {
                ty == pre_ty && (*post == *pre || (post.epoch == ValueEpoch::Post
                    && post.coordinate == ValueCoordinate::Result(0)
                    && pre.epoch == ValueEpoch::Pre && pre.coordinate == ValueCoordinate::Parameter(input.pointer)))
            })
            && world.effects == summary.effects
            && matches!(world.values.as_slice(), [ValueMapping { value: SummaryValue::Pointer(p), .. }, ValueMapping { value: SummaryValue::Permission(q), .. }]
                if p.resource == resource && p.offset == U64Interval::exact(0)
                    && q.resource == resource && q.authority == SummaryAuthority::Owner
                    && q.availability == PermissionAvailability::Available)
    })) && seen.len() == package.returns.len()
}

/// Publication checks the actual callee worlds, independently of the event
/// journal. For a pure relay only the physical input coordinate may change.
pub(super) fn relay_matches(
    relay: &FunctionSummary,
    body: &FunctionSummary,
    edge: &audit::CallObservation,
) -> bool {
    let (Some(outer), Some(inner)) = (&relay.inductive, &body.inductive) else {
        return false;
    };
    let ([to], [from]) = (outer.inputs.as_slice(), inner.inputs.as_slice()) else {
        return false;
    };
    if outer.in_place
        || inner.in_place
        || from.predicate != to.predicate
        || !body.closed
        || body.state != SummaryState::Closed
        || !body.audit_complete
        || edge.concatenation.is_some()
        || edge.mapping_loss.is_some()
        || edge.worlds.len() != body.return_count
        || edge.worlds.is_empty()
    {
        return false;
    }
    let Knowledge::Known(alternatives) = &body.normal_returns else {
        return false;
    };
    use crate::verifier::{AbstractProvenance, AbstractValue};
    let Some((_, Some(AbstractValue::Pointer(root)))) = edge.arguments.get(from.pointer) else {
        return false;
    };
    let AbstractProvenance::Known(allocation) = root.provenance() else {
        return false;
    };
    let formal = ResourceName::Input {
        parameter: from.pointer,
        payload_offsets: vec![],
    };
    let Some(input) = body.input_resources.iter().find(|r| r.name == formal) else {
        return false;
    };
    let mapping = audit::ResourceSubstitution {
        formal,
        allocation,
        base: 0,
        size: input.size,
    };
    let mut observed = edge.worlds.iter();
    for (index, alternative) in alternatives.iter().enumerate() {
        for world in &alternative.worlds {
            let Some(actual) = observed.next() else {
                return false;
            };
            if actual.resources.as_slice() != std::slice::from_ref(&mapping)
                || !matches!(actual.results.as_slice(), [AbstractValue::Pointer(p), AbstractValue::Permission(q)]
                    if p == root && q.provenance() == root.provenance() && q.availability() == PermissionAvailability::Available)
                || actual.alternative != index
                || actual.return_evidence != world.return_evidence
                || actual.guard != alternative.guard
                || actual.effects != world.effects
                || world.effects != body.effects
            {
                return false;
            }
        }
    }
    let mut expected = body.effects.clone();
    for effects in [&mut expected.may_read, &mut expected.may_write] {
        let Knowledge::Known(ranges) = effects else {
            return false;
        };
        for range in ranges {
            match &mut range.resource {
                ResourceName::Input { parameter, .. }
                | ResourceName::InductiveChild { parameter }
                    if *parameter == from.pointer =>
                {
                    *parameter = to.pointer
                }
                _ => return false,
            }
        }
    }
    observed.next().is_none()
        && relay.effects == expected
        && matches!(&relay.normal_returns, Knowledge::Known(returns) if returns.iter().flat_map(|a| &a.worlds).all(|w| w.effects == expected))
}

pub(in crate::verifier) fn authorizes_call(
    summary: &FunctionSummary,
    interface: &Interface,
) -> bool {
    summary.binding.function == interface.metadata().0.function
        && interface
            .metadata()
            .1
            .is_none_or(|post| summary.binding.function == post.function)
        && summary.state == SummaryState::Closed
        && summary.closed
        && summary.audit_complete
        && summary
            .faults
            .requirements
            .iter()
            .all(|r| r.status.is_proven())
        && layout(interface, summary.return_count).ok().as_ref() == summary.inductive.as_ref()
        && callable_profile(summary)
}

/// Canonical CFG evidence is required, not just a requires/ensures layout or an
/// owner result at the same allocation. Replays every exit, retaining all worlds.
pub(in crate::verifier) fn project_interface(
    interface: &Interface,
    function: &VirFunction,
    abi: &VirAbiSignature,
    memory: &VirMemorySchema,
    cfg: &FunctionCfgAnalysis,
) -> Result<(InductiveSummary, ResourceState), SummaryValidationError> {
    if cfg
        .function_entry_state()
        .inductive_predicate_holders()
        .count()
        != 1
        || cfg.returns().iter().any(|returned| {
            !returned.replay_inductive_exit(
                interface,
                cfg.function_entry_state(),
                function,
                abi,
                memory,
            )
        })
    {
        return Err(SummaryValidationError::Resource);
    }
    if interface.consumes_segment && cfg.all_obligations_proven() {
        // An exit-only summary cannot certify a recursive disposition.
        // Replay the actual tuple at each frozen cut case as well.
        let mut cuts = 0;
        for b in &function.blocks {
            if let crate::VirTerminator::Jump { target } = &b.terminator.terminator
                && target.block == function.entry
            {
                for state in cfg.blocks()[&b.id].exit_conditional_state().cases() {
                    interface
                        .check_segment_backedge(
                            state,
                            cfg.function_entry_state(),
                            &target.arguments,
                        )
                        .map_err(|_| SummaryValidationError::Resource)?;
                    cuts += 1;
                }
            }
        }
        let holder = crate::verifier::PredicateHolder(interface.metadata().0.holder);
        if !cfg.closure_audited()
            || cuts == 0
            || ![false, true].into_iter().all(|step| {
                cfg.returns()
                    .iter()
                    .any(|r| r.observation_state().drain_exit_is_step(holder) == Some(step))
            })
        {
            return Err(SummaryValidationError::Resource);
        }
    }
    let inputs = function
        .blocks
        .iter()
        .find(|b| b.id == function.entry)
        .ok_or(SummaryValidationError::Binding)?
        .parameters
        .iter()
        .map(|p| p.id)
        .collect::<Vec<_>>();
    let entry = interface
        .entry_abi_view(cfg.function_entry_state(), &inputs)
        .map_err(|_| SummaryValidationError::Resource)?;
    if entry.predicate_instance_count() != 0 {
        return Err(SummaryValidationError::Resource);
    }
    Ok((layout(interface, cfg.returns().len())?, entry))
}

pub(super) fn validate(
    summary: &FunctionSummary,
    program: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
) -> Result<(), SummaryValidationError> {
    let interface = Interface::instantiate(program.as_unit(), function)
        .map_err(|_| SummaryValidationError::Resource)?;
    let expected = interface
        .as_ref()
        .map(|i| layout(i, summary.return_count))
        .transpose()?;
    if summary.inductive != expected || summary.inductive != summary.inductive_shape {
        return Err(SummaryValidationError::Resource);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inductive_summary_dto_cannot_relabel_or_publish_an_owner_only_summary() {
        crate::verifier::contract::inductive::tests::with_conditional_cfg(
            false,
            |program, function, interface, cfg| {
                let abi = &program
                    .runtime()
                    .abis
                    .function(function.id)
                    .unwrap()
                    .signature;
                let (boundary, _) =
                    project_interface(interface, function, abi, program.runtime().memory, cfg)
                        .unwrap();
                let report = crate::verify_program(program, Default::default()).unwrap();
                let original = report.functions()[&function.id].summary();
                assert!(original.inductive.is_none());
                assert_eq!(original.state, SummaryState::Closed);
                let mut changed = original.clone();
                changed.inductive = Some(boundary.clone());
                assert_eq!(
                    changed.validate_structure(program, function.id, Default::default()),
                    Err(SummaryValidationError::Resource)
                );

                // Adding public DTO data cannot supply the private projection
                // evidence required by publication or the SCC domain.
                changed.closed = false;
                changed.state = SummaryState::Candidate;
                changed.projected_state = SummaryState::Candidate;
                let mut registry = SummaryRegistry::new(changed.binding.clone());
                registry.close(
                    &function.name,
                    &mut changed,
                    report.functions()[&function.id].cfg(),
                );
                assert_eq!(changed.state, SummaryState::Candidate);
                assert!(!changed.closed);
                assert!(recursive::seed(&changed).is_none());
                assert!(!recursive::covers(&changed, &changed));

                // Removing the public disposition cannot erase its private
                // projection shape to make an owner-only diagnostic valid.
                changed.inductive_shape = Some(boundary);
                changed.inductive = None;
                assert_eq!(
                    changed.validate_structure(program, function.id, Default::default()),
                    Err(SummaryValidationError::Resource)
                );
                assert!(
                    original
                        .validate_structure(program, function.id, Default::default())
                        .is_ok()
                );
            },
        );
    }
}

pub(in crate::verifier) fn covers_factory(
    factory: &crate::verifier::inductive::boundary::caller::factory::Factory,
    links: &[RawLink],
) -> bool {
    use crate::verifier::inductive::boundary::caller::factory::Factory;
    let factory = match factory {
        Factory::Empty(_) => return links.is_empty(),
        Factory::Positions(group) => return group.covers(links),
        Factory::Chain(spine) => spine,
    };
    let n = factory.allocations().count();
    // Physical allocation order need not agree with logical spine order.
    let mut ordered = links.iter().collect::<Vec<_>>();
    ordered.sort_unstable();
    let covers = |(range, access), reverse: bool| {
        let mut slots = ordered
            .iter()
            .copied()
            .filter(|l| l.range == range && l.access == access);
        (0..n).all(|i| {
            let target = if reverse {
                i.checked_sub(1)
            } else {
                (i + 1 < n).then_some(i + 1)
            };
            slots.next()
                == Some(&RawLink {
                    source: ResourceName::Fresh(i),
                    range,
                    access,
                    target: target.map_or(LinkTarget::Null, |i| {
                        LinkTarget::Base(ResourceName::Fresh(i))
                    }),
                })
        }) && slots.next().is_none()
    };
    n > 0
        && covers(factory.link(), false)
        && factory.back_link().is_none_or(|cell| covers(cell, true))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TreeExit {
    PairCreated,
    Transferred,
    Created,
    Returned,
    Released,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SegmentExit {
    Created,
    Inserted,
    Returned,
    Released,
}

impl FunctionSummary {
    #[cfg(test)]
    pub(super) fn insertion_worlds(&self) -> bool {
        let Some(proof) = &self.insertion else {
            return false;
        };
        let Knowledge::Known(alts) = &self.normal_returns else {
            return false;
        };
        let [a] = alts.as_slice() else { return false };
        let [root, item] = self.input_resources.as_slice() else {
            return false;
        };
        let input = |parameter| ResourceName::Input {
            parameter,
            payload_offsets: vec![],
        };
        let live = |r: &ResourcePostState| {
            r.storage == ResourceStorage::Input
                && r.region == root.region
                && r.size == root.size
                && r.alignment == root.alignment
                && r.ownership == OwnershipState::Owned
                && r.liveness == LivenessState::Live
                && r.object_precise
                && r.payloads
                    .iter()
                    .all(|p| matches!(p.state, SummaryMovePath::Moved))
        };
        let Some(shape) = &self.insertion_shape else {
            return false;
        };
        if !self.audit_complete
            || self.parameters.len() != 4
            || self.results.len() != 2
            || self.inductive.is_some()
            || self.extraction.is_some()
            || self.factory.is_some()
            || self.recursion.is_some()
            || !self.dependencies.is_empty()
            || !self.call_uses.is_empty()
            || !self.link_requirements.is_empty()
            || self.effects != proof.effects
            || self.effects != self.effects_shape
            || self.effects.may_free != Knowledge::Known(vec![])
            || self.faults.requirements != self.evidence_shape
            || self
                .faults
                .requirements
                .iter()
                .any(|r| !r.status.is_proven())
            || shape.inputs != self.inputs
            || shape.resources != self.input_resources
            || shape
                .exits
                .iter()
                .map(|&(block, _)| block)
                .ne(proof.exits.map(|e| e.1))
            || root.name != input(0)
            || item.name != input(2)
            || !live(root)
            || !live(item)
            || !a.guard.is_empty()
            || self.return_count != 2
            || a.worlds.len() != 2
            || self.world_shapes != a.worlds
        {
            return false;
        }
        // The second owner stays live inside the first, not released or
        // replaced with a fresh allocation. The return token names input 0.
        for (index, world) in a.worlds.iter().enumerate() {
            let [r, x] = world.resources.as_slice() else {
                return false;
            };
            let [ptr, perm] = world.values.as_slice() else {
                return false;
            };
            let (SummaryValue::Pointer(p), SummaryValue::Permission(t)) = (&ptr.value, &perm.value)
            else {
                return false;
            };
            if world.return_evidence != index
                || !world.links.is_empty()
                || world.effects != proof.effects
                || r.name != root.name
                || x.name != item.name
                || !live(r)
                || !live(x)
                || p.resource != Knowledge::Known(input(0))
                || p.domain != SummaryDomain::Allocation
                || p.slice_range.is_some()
                || p.offset != U64Interval::exact(0)
                || t.resource != p.resource
                || t.authority != SummaryAuthority::Owner
                || t.availability != PermissionAvailability::Available
                || t.free != FreeCapability::Yes
                || t.access != AccessPermission::Write
                || !matches!(t.range, SummaryRange::Exact(bytes) if bytes.start() == 0 && bytes.end() == root.size)
            {
                return false;
            }
        }
        true
    }

    /// A branching package has no tail disposition. The only recursive
    /// operation we can export is the frozen structural consumption proof.
    pub(crate) fn tree_exit(&self) -> Option<TreeExit> {
        use crate::verifier::inductive::boundary::caller::factory::Factory;
        if !self.closed
            || self.state != SummaryState::Closed
            || self.projected_state != self.state
            || !self.audit_complete
            || self.effects != self.effects_shape
            || !self.link_requirements.is_empty()
            || self.insertion.is_some()
            || self.extraction.is_some()
        {
            return None;
        }
        if self.graft.is_some() {
            return self.delivery_profile().then_some(TreeExit::Transferred);
        }
        if self.drain.is_some() {
            return super::drain::authorized(self).then_some(TreeExit::Released);
        }
        if self.recursion.is_some() {
            return None;
        }
        if let Some(factory) = &self.factory {
            if let Factory::Positions(group) = factory
                && group.pair.is_some()
            {
                return self
                    .factory_world(group.allocations().count())
                    .then_some(TreeExit::PairCreated);
            }
            return (matches!(factory, Factory::Positions(_))
                && matches!(self.results.as_slice(), [VirType::Pointer { .. }, VirType::Permission])
                && matches!(&self.normal_returns, Knowledge::Known(alts) if alts.iter().all(|a| a.guard.is_empty()))
                && self.factory_world(factory.allocations().count()))
            .then_some(TreeExit::Created);
        }
        let package = self.inductive.as_ref()?;
        let [input] = package.inputs.as_slice() else {
            return None;
        };
        if !package.branching
            || input.pointer != 0
            || input.permission != 1
            || !callable_profile(self)
            || !matches!(
                self.parameters.as_slice(),
                [
                    VirType::Pointer { .. },
                    VirType::Permission,
                    VirType::Pointer { .. },
                    VirType::Pointer { .. },
                    VirType::U64,
                    VirType::U64
                ]
            )
        {
            return None;
        }
        self.returned_root()?;
        Some(TreeExit::Returned)
    }

    /// Only a verified creation, insertion, exact restoration or whole-segment
    /// consumption can be sealed. An ordinary owner ABI is insufficient.
    pub(crate) fn segment_exit(&self) -> Option<SegmentExit> {
        if self.inductive.as_ref().is_some_and(|p| p.branching) {
            return None;
        }
        if self.state != SummaryState::Closed
            || !self.audit_complete
            || self.recursion.is_some()
            || self.effects != self.effects_shape
            || !self.link_requirements.is_empty()
        {
            return None;
        }
        if self.insertion.is_some() {
            return (self.closed && self.projected_state == self.state && self.delivery_profile())
                .then_some(SegmentExit::Inserted);
        }
        if let Some(factory) = &self.factory {
            if !matches!(
                factory,
                crate::verifier::inductive::boundary::caller::factory::Factory::Chain(_)
            ) {
                return None;
            }
            return self
                .factory_world(factory.allocations().count())
                .then_some(SegmentExit::Created);
        }
        let package = self.inductive.as_ref()?;
        let input = package.inputs.first()?;
        if input.pointer != 0 || input.permission != 1 || !callable_profile(self) {
            return None;
        }
        if package.consumes_segment {
            return matches!(self.parameters.len(), 3 | 4).then_some(SegmentExit::Released);
        }
        if package.in_place
            || package.consumes_head
            || self.parameters.len() != 5
            || self.parameters.last() != Some(&VirType::U64)
            || self.effects.may_write != Knowledge::Known(vec![])
            || self.effects.may_free != Knowledge::Known(vec![])
        {
            return None;
        }
        self.returned_root()?;
        Some(SegmentExit::Returned)
    }

    // Both reader profiles must restore the exact whole input on every exit.
    fn returned_root(&self) -> Option<()> {
        let Knowledge::Known(returns) = &self.normal_returns else {
            return None;
        };
        let [source] = self.input_resources.as_slice() else {
            return None;
        };
        let expected = ResourceName::Input {
            parameter: 0,
            payload_offsets: vec![],
        };
        // callable_profile already pairs every disposition with a distinct
        // exit and the same pointer/permission. Check the complete allocation
        // and the frozen per-exit facts before abstracting any child reads.
        if source.name != expected || self.world_shapes.len() != self.return_count {
            return None;
        }
        for world in returns.iter().flat_map(|a| &a.worlds) {
            let [r] = world.resources.as_slice() else {
                return None;
            };
            let [pointer, permission] = world.values.as_slice() else {
                return None;
            };
            let (SummaryValue::Pointer(p), SummaryValue::Permission(q)) =
                (&pointer.value, &permission.value)
            else {
                return None;
            };
            if self.world_shapes.get(world.return_evidence) != Some(world)
                || r.name != expected
                || r.storage != ResourceStorage::Input
                || r.size != source.size
                || r.liveness != LivenessState::Live
                || r.ownership != OwnershipState::Owned
                || !r.object_precise
                || p.domain != SummaryDomain::Allocation
                || p.slice_range.is_some()
                || q.free != FreeCapability::Yes
                || q.access != AccessPermission::Write
                || !matches!(q.range,SummaryRange::Exact(range) if range.start()==0 && range.end()==source.size)
            {
                return None;
            }
        }
        Some(())
    }

    fn pair_world(
        &self,
        world: &ReturnWorld,
        pair: [(usize, crate::verifier::ResourcePayloadKey); 2],
        n: usize,
    ) -> bool {
        let [buffer, root, rest @ ..] = world.resources.as_slice() else {
            return false;
        };
        let [input] = self.input_resources.as_slice() else {
            return false;
        };
        let [result] = world.values.as_slice() else {
            return false;
        };
        let target = ResourceName::Input {
            parameter: 0,
            payload_offsets: vec![],
        };
        let Knowledge::Known(writes) = &world.effects.may_write else {
            return false;
        };
        let whole = |q: &SummaryPermission, size, free| {
            q.authority == SummaryAuthority::Owner
                && q.availability == PermissionAvailability::Available
                && q.access == AccessPermission::Write
                && q.free == free
                && matches!(q.range,SummaryRange::Exact(r) if r.start()==0 && r.end()==size)
        };
        let output = input.name == target
            && input.storage == ResourceStorage::Input
            && input.payloads.is_empty()
            && buffer.name == target
            && buffer.size == input.size
            && buffer.storage == ResourceStorage::Input
            && buffer.liveness == LivenessState::Live
            && buffer.ownership == OwnershipState::Unowned
            && buffer.object_precise
            && matches!(&result.value, SummaryValue::Permission(p)
                if p.resource == Knowledge::Known(target.clone()) && whole(p, buffer.size, FreeCapability::No))
            && writes.iter().any(|w| w.resource == target);
        let roots = pair[0].0 == 0
            && pair[1].0 > 0
            && pair[1].0 < n
            && pair[0].1 < pair[1].1
            && buffer.payloads.len() == 2
            && buffer
                .payloads
                .iter()
                .zip(pair)
                .all(|(slot, (index, key))| {
                    let name = Knowledge::Known(ResourceName::Fresh(index));
                    let SummaryMovePath::Available {
                        pointer,
                        permission,
                    } = &slot.state
                    else {
                        return false;
                    };
                    slot.offset == key.offset_bytes()
                        && slot.access == key.access()
                        && pointer.resource == name
                        && pointer.offset.exact_value() == Some(0)
                        && pointer.domain == SummaryDomain::Allocation
                        && pointer.slice_range.is_none()
                        && permission.resource == name
                        && whole(permission, root.size, FreeCapability::Yes)
                });
        output
            && roots
            && rest.len() + 1 == n
            && self.return_count == 1
            && world.return_evidence == 0
            && self.world_shapes.as_slice() == std::slice::from_ref(world)
            && self.effects == self.effects_shape
            && self.effects == world.effects
            && self.effects.may_free == Knowledge::Known(vec![])
            && self.inductive.is_none()
            && self.drain.is_none()
            && self.insertion.is_none()
            && self.extraction.is_none()
            && self.recursion.is_none()
            && self.link_requirements.is_empty()
            && self
                .factory
                .as_ref()
                .is_some_and(|g| covers_factory(g, &world.links))
            && matches!(
                self.parameters.as_slice(),
                [VirType::Pointer { .. }, VirType::Permission]
            )
            && self.results == [VirType::Permission]
            && world.resources[1..].iter().enumerate().all(|(i, r)| {
                r.name == ResourceName::Fresh(i)
                    && r.size == root.size
                    && r.alignment == root.alignment
                    && r.storage == ResourceStorage::Heap
                    && r.liveness == LivenessState::Live
                    && r.ownership == OwnershipState::Owned
                    && r.object_precise
                    && r.payloads
                        .iter()
                        .all(|p| matches!(p.state, SummaryMovePath::Moved))
                    && writes.iter().any(|w| w.resource == r.name)
            })
    }

    pub(super) fn factory_world(&self, n: usize) -> bool {
        let Knowledge::Known(returns) = &self.normal_returns else {
            return false;
        };
        let [alternative] = returns.as_slice() else {
            return false;
        };
        let [world] = alternative.worlds.as_slice() else {
            return false;
        };
        if let Some(crate::verifier::inductive::boundary::caller::factory::Factory::Empty(base)) =
            &self.factory
        {
            return n == 0
                && self.parameters.is_empty()
                && self.inputs.is_empty()
                && self.input_resources.is_empty()
                && self.inductive.is_none()
                && self.extraction.is_none()
                && self.insertion.is_none()
                && self.recursion.is_none()
                && self.return_count == 1
                && world.return_evidence == 0
                && alternative.guard.is_empty()
                && self.world_shapes.as_slice() == std::slice::from_ref(world)
                && world.resources.is_empty()
                && world.links.is_empty()
                && self.link_requirements.is_empty()
                && matches!(self.results.as_slice(),[ty] if Some(*ty)==base.result_type())
                && matches!(
                    world.values.as_slice(),
                    [ValueMapping {
                        coordinate: ValueReference {
                            epoch: ValueEpoch::Post,
                            coordinate: ValueCoordinate::Result(0)
                        },
                        value: SummaryValue::Null
                    }]
                )
                && self.effects == self.effects_shape
                && world.effects == self.effects
                && self.effects.may_free == Knowledge::Known(vec![])
                && self.effects.may_read == Knowledge::Known(vec![])
                && self.effects.may_write == Knowledge::Known(vec![]);
        }
        if let Some(crate::verifier::inductive::boundary::caller::factory::Factory::Positions(
            group,
        )) = &self.factory
            && let Some(pair) = group.pair
        {
            return alternative.guard.is_empty() && self.pair_world(world, pair, n);
        }
        let [root, ..] = world.resources.as_slice() else {
            return false;
        };
        let [pointer, permission] = world.values.as_slice() else {
            return false;
        };
        let id = Knowledge::Known(ResourceName::Fresh(0));
        let Knowledge::Known(writes) = &self.effects.may_write else {
            return false;
        };
        let written = writes
            .iter()
            .map(|w| &w.resource)
            .collect::<std::collections::BTreeSet<_>>();
        self.factory
            .as_ref()
            .is_some_and(|factory| covers_factory(factory, &world.links))
            && self.parameters.is_empty()
            && self.inputs.is_empty()
            && self.input_resources.is_empty()
            && self.inductive.is_none()
            && self.extraction.is_none()
            && self.return_count == 1
            && world.return_evidence == 0
            && self.world_shapes.as_slice() == std::slice::from_ref(world)
            && self.effects == self.effects_shape
            && world.effects == self.effects
            && self.effects.may_free == Knowledge::Known(vec![])
            && world.resources.len() == n
            && n > 0
            && world.resources.iter().enumerate().all(|(i, r)| {
                r.name == ResourceName::Fresh(i)
                    && written.contains(&r.name)
                    && r.liveness == LivenessState::Live
                    && r.ownership == OwnershipState::Owned
                    && r.storage == ResourceStorage::Heap
                    && r.size == root.size
                    && r.alignment == root.alignment
                    && r.object_precise
                    && r.payloads
                        .iter()
                        .all(|p| matches!(p.state, SummaryMovePath::Moved))
            })
            && matches!(&pointer.value,SummaryValue::Pointer(p) if p.resource==id && p.offset.exact_value()==Some(0) && p.domain==SummaryDomain::Allocation && p.slice_range.is_none())
            && matches!(&permission.value,SummaryValue::Permission(p) if p.resource==id && p.authority==SummaryAuthority::Owner && p.free==FreeCapability::Yes && p.access==AccessPermission::Write && p.availability==PermissionAvailability::Available && matches!(p.range,SummaryRange::Exact(r) if r.start()==0 && r.end()==root.size))
    }
}

fn consuming_callable(
    summary: &FunctionSummary,
    package: &InductiveSummary,
    input: &InductiveInput,
) -> bool {
    let Knowledge::Known(alternatives) = &summary.normal_returns else {
        return false;
    };
    let root = ResourceName::Input {
        parameter: input.pointer,
        payload_offsets: vec![],
    };
    let Some(storage) = summary.input_resources.iter().find(|r| r.name == root) else {
        return false;
    };
    let Some(ValueMapping {
        value: SummaryValue::Permission(owner),
        ..
    }) = summary.inputs.get(input.permission)
    else {
        return false;
    };
    let child = ResourceName::InductiveChild {
        parameter: input.pointer,
    };
    let mut frees = vec![root.clone()];
    if package.consumes_segment {
        frees.push(child.clone());
    }
    let effects = |e: &SummaryEffects| {
        matches!(&e.may_free, Knowledge::Known(v) if v==&frees)
            && [&e.may_read, &e.may_write].iter().all(|ranges| {
                matches!(ranges, Knowledge::Known(v) if v.iter().all(|x|
                    frees.contains(&x.resource) && matches!(x.range, SummaryRange::Exact(r) if r.end() <= storage.size)
                    && (!package.consumes_segment || v.iter().any(|y|y.resource!=x.resource && y.range==x.range))))
            })
    };
    let result_shape = if package.returns_successor {
        matches!(summary.results.as_slice(), [ty @ VirType::Pointer { .. }] if summary.parameters.get(input.pointer) == Some(ty))
    } else {
        summary.results == [VirType::U64]
    };
    if package.in_place
        || !package.returns.is_empty()
        || summary.return_count == 0
        || (package.consumes_segment
            && (summary.return_count < 2 || summary.effects != summary.effects_shape))
        || !result_shape
        || !summary.call_uses.is_empty()
        || summary.parameters.get(input.permission) != Some(&VirType::Permission)
        || summary
            .parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count()
            != 1
        || owner.authority != SummaryAuthority::Owner
        || owner.free != FreeCapability::Yes
        || owner.access != AccessPermission::Write
        || owner.availability != PermissionAvailability::Available
        || owner.resource != Knowledge::Known(root.clone())
        || !effects(&summary.effects)
    {
        return false;
    }
    // A may-free footprint alone cannot discharge a linear obligation.
    let mut seen = std::collections::BTreeSet::new();
    for alternative in alternatives {
        if alternative.worlds.is_empty() {
            return false;
        }
        for world in &alternative.worlds {
            let [result] = world.values.as_slice() else {
                return false;
            };
            let result_matches = match &result.value {
                SummaryValue::Word { .. } => !package.returns_successor,
                SummaryValue::Pointer(p) => {
                    package.returns_successor && p.resource == Knowledge::Unknown
                }
                _ => false,
            };
            if world.return_evidence >= summary.return_count
                || !seen.insert(world.return_evidence)
                || !effects(&world.effects)
                || (package.consumes_segment && world.effects != summary.effects)
                || !result_matches
                || !matches!(world.resources.as_slice(), [r] if r.name == root && r.liveness == LivenessState::Dead && r.ownership == OwnershipState::Unowned)
            {
                return false;
            }
        }
    }
    seen.len() == summary.return_count
}

fn borrowed_callable(summary: &FunctionSummary, package: &InductiveSummary) -> bool {
    let [input] = package.inputs.as_slice() else {
        return false;
    };
    let [VirType::U64, VirType::Permission] = summary.results.as_slice() else {
        return false;
    };
    let Some(ValueMapping {
        value: SummaryValue::Permission(input_permission),
        ..
    }) = summary.inputs.get(input.permission)
    else {
        return false;
    };
    if input_permission.authority != SummaryAuthority::InputLoan(input.permission)
        || input_permission.free != FreeCapability::No
        || input_permission.access != AccessPermission::Write
        || summary
            .parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count()
            != 1
        || summary.parameters.get(input.permission) != Some(&VirType::Permission)
        || !matches!(
            summary.parameters.get(input.pointer),
            Some(VirType::Pointer { .. })
        )
    {
        return false;
    }
    let empty = |effects: &SummaryEffects| {
        matches!(&effects.may_read, Knowledge::Known(e) if e.is_empty())
            && matches!(&effects.may_write, Knowledge::Known(e) if e.is_empty())
            && matches!(&effects.may_free, Knowledge::Known(e) if e.is_empty())
    };
    let Knowledge::Known(alternatives) = &summary.normal_returns else {
        return false;
    };
    if !empty(&summary.effects)
        || package.returns.len() != summary.return_count
        || package.returns.is_empty()
    {
        return false;
    }
    let mut seen = std::collections::BTreeSet::new();
    alternatives.iter().all(|a| a.guard.is_empty() && !a.worlds.is_empty() && a.worlds.iter().all(|world| {
        let Some(d) = package.returns.get(world.return_evidence) else { return false; };
        d.return_evidence == world.return_evidence && seen.insert(world.return_evidence)
            && d.input == 0 && d.pointer == input.pointer && d.permission == 1 && d.arguments == input.arguments
            && empty(&world.effects)
            && matches!(world.values.as_slice(), [ValueMapping { value: SummaryValue::Word { .. }, .. }, ValueMapping { value: SummaryValue::Permission(q), .. }]
                if q.as_ref() == input_permission.as_ref())
    })) && seen.len() == package.returns.len()
}

/// Called only after `authorizes_call`: the whole segment has the same
/// disposition and effects on every return. Preserve different word ranges
/// if the entire disjunction fits. Otherwise use the conservative hull.
pub(in crate::verifier) fn split_retirement(
    summary: &FunctionSummary,
    hull: AbstractValue,
) -> bool {
    let Knowledge::Known(alts) = &summary.normal_returns else {
        return false;
    };
    summary.inductive.as_ref().is_some_and(|p| p.consumes_segment)
        && summary.return_count > 1
        && summary.return_count <= summary.binding.config.max_guarded_cases_per_block
        && alts.iter().all(|a| a.guard.is_empty())
        && alts.iter().flat_map(|a| &a.worlds).any(|w| {
            matches!(w.values[0].value, SummaryValue::Word { interval, .. } if hull != AbstractValue::U64(interval))
        })
}

/// Conservative union of the verified scalar returns. Symbolic expressions
/// are deliberately not substituted by this bounded package-call adapter.
pub(in crate::verifier) fn scalar_result(summary: &FunctionSummary) -> Option<U64Interval> {
    let profile = summary.inductive.as_ref()?;
    if profile.returns_successor
        || !(profile.in_place || profile.consumes_head || profile.consumes_segment)
        || !callable_profile(summary)
    {
        return None;
    }
    let Knowledge::Known(alternatives) = &summary.normal_returns else {
        return None;
    };
    let mut result: Option<U64Interval> = None;
    for world in alternatives.iter().flat_map(|a| &a.worlds) {
        let SummaryValue::Word { interval, .. } = world.values.first()?.value else {
            return None;
        };
        result = Some(result.map_or(interval, |before| before.join(interval)));
    }
    result
}

#[cfg(test)]
mod borrowed_tests {
    use super::*;
    #[test]
    fn borrowed_summary_requires_canonical_mode_disposition_and_real_loan_authority() {
        let source = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/spec/cases/verify/inductive-borrow-call.nera"
        ));
        let output = crate::analyze(&crate::SourceFile::from_text("borrow-call.nera", source));
        let program = output.vir().unwrap().resolve().unwrap();
        let report = crate::verify_program(&program, Default::default()).unwrap();
        assert!(report.is_memory_checked_core0());
        let id = crate::VirFunctionId::new(1);
        let interface = Interface::instantiate(program.as_unit(), id)
            .unwrap()
            .unwrap();
        let original = report.functions()[&id].summary();
        assert!(authorizes_call(original, &interface));
        for fault in 0..5 {
            let mut changed = original.clone();
            match fault {
                0 => changed.inductive.as_mut().unwrap().in_place = false,
                1 => changed.inductive.as_mut().unwrap().returns.clear(),
                2 => changed.inductive.as_mut().unwrap().returns[0].permission = 0,
                3 => {
                    let Knowledge::Known(a) = &mut changed.normal_returns else {
                        panic!();
                    };
                    let SummaryValue::Permission(q) = &mut a[0].worlds[0].values[1].value else {
                        panic!();
                    };
                    q.authority = SummaryAuthority::Owner;
                }
                4 => {
                    let Knowledge::Known(a) = &mut changed.normal_returns else {
                        panic!();
                    };
                    let SummaryValue::Permission(q) = &mut a[0].worlds[0].values[1].value else {
                        panic!();
                    };
                    q.availability = PermissionAvailability::Consumed;
                }
                _ => unreachable!(),
            }
            assert!(!authorizes_call(&changed, &interface), "fault {fault}");
        }
        let mut missing = original.clone();
        missing.state = SummaryState::Candidate;
        missing.closed = false;
        assert!(!authorizes_call(&missing, &interface));
    }
}

//! Local induction cuts: establish on entry, havoc the scalar head, check each
//! transferred back edge and stop it. Runtime instruction semantics stay in
//! the canonical CFG transfer. All findings participate in summary publication.
use super::*;
use crate::verifier::relation::{
    RelationComparison as C, RelationTerm as R, difference::DifferencePremise,
};
use crate::verifier::vc::{
    SnapshotValues, VcLimits, VcNormalizer, VcQueryBudget, VcTermId, evaluate_bool,
};
use crate::vir::{ScalarLoopAtom as Atom, ScalarOperand as Operand, scalar_atoms};
pub(super) mod candidates;
mod cursor;
pub(super) mod partitions;
mod predicates;
mod resources;
mod scalars;
pub use candidates::LoopCandidateAttempt;

pub(super) struct Induction<'a, 'u> {
    loops: Vec<LoopInduction<'a, 'u>>,
}

impl<'a, 'u> Induction<'a, 'u> {
    pub(super) fn preheaders(&self) -> BTreeSet<VirBlockId> {
        self.loops
            .iter()
            .map(|i| i.clauses[0].0.boundary.as_ref().unwrap().preheader)
            .collect()
    }

    pub(super) fn prime(
        &mut self,
        id: VirBlockId,
        block: &VirBasicBlock,
        raw: &ConditionalBlockEvaluation,
    ) -> Result<(), CfgAnalysisError> {
        for induction in &mut self.loops {
            if induction.clauses[0].0.boundary.as_ref().unwrap().preheader == id {
                induction.cut_edges(block, &mut raw.clone())?;
            }
        }
        Ok(())
    }
    pub(super) fn new(
        unit: &'a ResolvedVirUnit<'u>,
        function: &'a VirFunction,
        config: CfgAnalysisConfig,
        selected: &BTreeSet<crate::VirSpecLoopInvariantId>,
        registry: Option<&'a super::super::summary::SummaryRegistry>,
    ) -> Result<Self, CfgAnalysisError> {
        let headers: BTreeSet<_> = unit
            .as_unit()
            .specs
            .loop_invariants()
            .iter()
            .filter(|i| i.function == function.id)
            .filter(|i| candidates::enabled(unit, i, selected))
            .map(|i| i.boundary.as_ref().unwrap().header)
            .collect();
        if headers.len() > 64 {
            return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
        }
        Ok(Self {
            loops: headers
                .into_iter()
                .map(|header| {
                    LoopInduction::new(unit, function, config, header, selected, registry)
                })
                .collect::<Result<_, _>>()?,
        })
    }

    pub(super) fn anchors(&self) -> Vec<VirValueId> {
        self.loops
            .first()
            .map_or_else(Vec::new, LoopInduction::anchors)
    }

    pub(super) fn cut_edges(
        &mut self,
        block: &VirBasicBlock,
        evaluated: &mut ConditionalBlockEvaluation,
    ) -> Result<(), CfgAnalysisError> {
        for induction in &mut self.loops {
            induction.cut_edges(block, evaluated)?;
        }
        Ok(())
    }
}

struct LoopInduction<'a, 'u> {
    conditional_guards: BTreeMap<crate::VirSpecLoopInvariantId, VcTermId>,
    helper_premises: BTreeMap<crate::VirSpecLoopInvariantId, VcTermId>,
    registry: Option<&'a super::super::summary::SummaryRegistry>,
    unit: &'a ResolvedVirUnit<'u>,
    function: &'a VirFunction,
    clauses: Vec<(&'a crate::VirSpecLoopInvariant, Option<VcTermId>)>,
    resource_entry: Option<ResourceState>,
    predicate_parameters: super::super::resource::LoopPredicateParameters,
    repacked_predicates: BTreeSet<crate::verifier::PredicateHolder>,
    repacked_declarations: BTreeSet<crate::VirPredicateId>,
    normalizer: VcNormalizer,
    budget: VcQueryBudget,
    config: CfgAnalysisConfig,
}

fn helper_premise(
    unit: &ResolvedVirUnit<'_>,
    invariant: &crate::VirSpecLoopInvariant,
    normalizer: &mut VcNormalizer,
) -> Result<Option<VcTermId>, CfgAnalysisError> {
    use crate::predicate_logic::auxiliary::{Claim, Target, substitute};
    let specs = &unit.as_unit().specs;
    let Some(app) = specs
        .helper_applications
        .iter()
        .find(|a| a.target == Target::Loop(invariant.clause.get()))
    else {
        return Ok(None);
    };
    let invalid = || CfgAnalysisError::ContractInstantiation;
    let helper = &specs.helpers[app.helper as usize].definition;
    let snapshot = |local| {
        let binding = invariant
            .boundary
            .as_ref()?
            .bindings
            .iter()
            .find(|b| b.local == local)?;
        Some(crate::VirSpecSnapshot::Value {
            function: invariant.function,
            value: binding.head,
        })
    };
    match substitute(&helper.premise, &app.parameters) {
        Some(Claim::True) => Ok(None),
        Some(Claim::Equal(a, b)) => normalizer
            .snapshot_equality(
                snapshot(a).ok_or_else(invalid)?,
                snapshot(b).ok_or_else(invalid)?,
            )
            .map(Some)
            .map_err(|_| CfgAnalysisError::LoopInvariantBudgetExceeded(invariant.id)),
        _ => Err(invalid()),
    }
}

impl<'a, 'u> LoopInduction<'a, 'u> {
    pub(super) fn anchors(&self) -> Vec<VirValueId> {
        if self.clauses.is_empty() {
            return Vec::new();
        }
        self.function
            .blocks
            .iter()
            .find(|b| b.id == self.function.entry)
            .unwrap()
            .parameters
            .iter()
            .filter(|p| matches!(p.ty, VirType::U64 | VirType::Bool))
            .map(|p| p.id)
            .collect()
    }
    pub(super) fn new(
        unit: &'a ResolvedVirUnit<'u>,
        function: &'a VirFunction,
        config: CfgAnalysisConfig,
        header: VirBlockId,
        selected: &BTreeSet<crate::VirSpecLoopInvariantId>,
        registry: Option<&'a super::super::summary::SummaryRegistry>,
    ) -> Result<Self, CfgAnalysisError> {
        let mut normalizer = VcNormalizer::new(VcLimits::default());
        let mut clauses = Vec::new();
        let mut conditional_guards = BTreeMap::new();
        let mut helper_premises = BTreeMap::new();
        for invariant in unit.as_unit().specs.loop_invariants().iter().filter(|i| {
            i.function == function.id
                && i.boundary.as_ref().unwrap().header == header
                && candidates::enabled(unit, i, selected)
        }) {
            let root = match unit.as_unit().specs.clause(invariant.clause).unwrap().kind {
                crate::VirSpecClauseKind::Logic { root } => Some(
                    normalizer
                        .normalize(unit, root)
                        .map_err(|_| CfgAnalysisError::LoopInvariantBudgetExceeded(invariant.id))?,
                ),
                crate::VirSpecClauseKind::Assertion { root }
                    if crate::vir::resource_atom(&unit.as_unit().specs, root).is_some()
                        || crate::vir::conditional_resource_atom(&unit.as_unit().specs, root)
                            .is_some() =>
                {
                    if let Some((guard, _)) =
                        crate::vir::conditional_resource_atom(&unit.as_unit().specs, root)
                    {
                        conditional_guards.insert(
                            invariant.id,
                            normalizer.normalize(unit, guard).map_err(|_| {
                                CfgAnalysisError::LoopInvariantBudgetExceeded(invariant.id)
                            })?,
                        );
                    }
                    None
                }
                _ => return Err(CfgAnalysisError::ContractInstantiation),
            };
            if let Some(premise) = helper_premise(unit, invariant, &mut normalizer)? {
                helper_premises.insert(invariant.id, premise);
            }
            clauses.push((invariant, root));
        }
        let mut budget = VcQueryBudget::new(VcLimits::default());
        budget.relation_limits = config.relation_limits;
        let boundary = clauses[0].0.boundary.as_ref().unwrap();
        let repacked_declarations = predicates::repacked_declarations(unit, function, boundary)?;
        Ok(Self {
            repacked_declarations,
            repacked_predicates: BTreeSet::new(),
            conditional_guards,
            helper_premises,
            registry,
            unit,
            function,
            clauses,
            resource_entry: None,
            predicate_parameters: Default::default(),
            normalizer,
            budget,
            config,
        })
    }

    pub(super) fn cut_edges(
        &mut self,
        block: &VirBasicBlock,
        evaluated: &mut ConditionalBlockEvaluation,
    ) -> Result<(), CfgAnalysisError> {
        let Some((first, _)) = self.clauses.first() else {
            return Ok(());
        };
        let first_id = first.id;
        let boundary = first.boundary.clone().expect("validated boundary");
        let resource_values: Vec<_> = self
            .function
            .blocks
            .iter()
            .find(|b| b.id == boundary.header)
            .unwrap()
            .parameters
            .iter()
            .filter(|p| !matches!(p.ty, VirType::U64 | VirType::Bool))
            .map(|p| p.id)
            .collect();
        let mut successors = Vec::new();
        for mut successor in std::mem::take(&mut evaluated.successors) {
            if successor.block != boundary.header {
                successors.push(successor);
                continue;
            }
            let back_edge = block.id != boundary.preheader;
            let mut ledgers: Vec<_> = successor
                .state
                .cases()
                .iter()
                .map(|_| {
                    super::super::spec::separation::MatchLedger::new(
                        self.config.max_region_pairs_per_instruction,
                    )
                })
                .collect();
            for (invariant, root) in &self.clauses {
                let finding = VerifierFinding::loop_invariant(self.unit, invariant, block.id)
                    .ok_or(CfgAnalysisError::InvalidFinding {
                        location: VirLocation::Terminator {
                            function: self.function.id,
                            block: block.id,
                        },
                    })?;
                for (case_ordinal, state) in successor.state.cases().iter().enumerate() {
                    let status = if let Some(root) = root {
                        // The helper premise is an edge obligation, never a new
                        // assumption on the abstract loop head. Check even if
                        // the goal itself simplifies to true.
                        let mut check = |term| {
                            evaluate_bool(
                                self.normalizer.arena(),
                                term,
                                &BTreeSet::new(),
                                SnapshotValues::State(state),
                                self.function,
                                &mut self.budget,
                            )
                        };
                        let result = match self.helper_premises.get(&invariant.id) {
                            Some(premise) => match check(*premise) {
                                Some(AbstractBool::True) => check(*root),
                                other => other,
                            },
                            None => check(*root),
                        };
                        match result {
                            Some(AbstractBool::True) => ObligationStatus::Proven,
                            Some(AbstractBool::False) => ObligationStatus::Refuted,
                            _ => ObligationStatus::Unknown,
                        }
                    } else {
                        let crate::VirSpecClauseKind::Assertion { root } = self
                            .unit
                            .as_unit()
                            .specs
                            .clause(invariant.clause)
                            .unwrap()
                            .kind
                        else {
                            unreachable!()
                        };
                        let guard = self.conditional_guards.get(&invariant.id).map(|guard| {
                            evaluate_bool(
                                self.normalizer.arena(),
                                *guard,
                                &BTreeSet::new(),
                                SnapshotValues::State(state),
                                self.function,
                                &mut self.budget,
                            )
                        });
                        if guard == Some(Some(AbstractBool::False)) {
                            ObligationStatus::Proven
                        } else if guard.is_some() && guard != Some(Some(AbstractBool::True)) {
                            ObligationStatus::Unknown
                        } else {
                            resources::check(
                                self.unit,
                                crate::vir::resource_atom(&self.unit.as_unit().specs, root)
                                    .or_else(|| {
                                        crate::vir::conditional_resource_atom(
                                            &self.unit.as_unit().specs,
                                            root,
                                        )
                                        .map(|(_, atom)| atom)
                                    })
                                    .unwrap(),
                                state,
                                &mut ledgers[case_ordinal],
                                self.config,
                                &mut self.budget,
                            )
                        }
                    };
                    let queries = std::mem::take(&mut self.budget.relations)
                        .finish()
                        .ok_or(CfgAnalysisError::LoopInvariantBudgetExceeded(invariant.id))?;
                    if self.budget.exhausted
                        || queries.len()
                            > self
                                .config
                                .max_relation_evidence
                                .saturating_sub(evaluated.relation_queries.len())
                    {
                        return Err(CfgAnalysisError::LoopInvariantBudgetExceeded(invariant.id));
                    }
                    evaluated
                        .relation_queries
                        .extend(
                            queries
                                .into_iter()
                                .enumerate()
                                .map(|(query_ordinal, query)| {
                                    super::super::relation::audit::QueryEvidence {
                                        config: self.config,
                                        finding,
                                        sources: vec![finding],
                                        sources_truncated: true,
                                        case_ordinal,
                                        edge_ordinal: Some(successor.edge_ordinal),
                                        query_ordinal,
                                        query,
                                    }
                                }),
                        );
                    let record = CfgObligation {
                        block: block.id,
                        origin: match &block.terminator.terminator {
                            VirTerminator::Jump { .. } => CfgObligationOrigin::Jump {
                                target: successor.block,
                            },
                            _ if successor.edge_ordinal == 0 => CfgObligationOrigin::BranchThen {
                                target: successor.block,
                            },
                            _ => CfgObligationOrigin::BranchElse {
                                target: successor.block,
                            },
                        },
                        finding,
                        obligation: ResourceObligation::new(
                            ResourceObligationKind::LoopInvariantEstablished {
                                invariant: invariant.id,
                                back_edge,
                            },
                            status,
                            finding.source_span(),
                        ),
                    };
                    merge_case_obligation(&mut evaluated.obligations, record);
                    if back_edge && invariant.id == first_id && self.conditional_guards.is_empty() {
                        let preserved = self.resource_entry.as_ref().is_some_and(|entry| {
                            let mut values = resource_values.clone();
                            if let Some(cut) = self.segment_window(entry) {
                                if !cut.advanced(state) {
                                    return false;
                                }
                                values.retain(|v| cut.pointer(*v).is_none());
                            }
                            state.loop_resources_match_with_parameters(
                                entry,
                                &values,
                                &self.repacked_predicates,
                                &self.predicate_parameters,
                            )
                        });
                        let mut resource_record = record;
                        resource_record.obligation = ResourceObligation::new(
                            ResourceObligationKind::LoopResourcesPreserved {
                                invariant: invariant.id,
                            },
                            if preserved {
                                ObligationStatus::Proven
                            } else {
                                // Abstract inequality can be precision loss,
                                // not a concrete resource counterexample.
                                ObligationStatus::Unknown
                            },
                            finding.source_span(),
                        );
                        merge_case_obligation(&mut evaluated.obligations, resource_record);
                    }
                }
            }
            if !self.conditional_guards.is_empty() {
                // Conditional lifecycle clauses describe inferred whole cases.
                // Check them on actual entry/backedges, never assume a resource
                // phase or cut an edge whose state has not been covered.
                successors.push(successor);
            } else if !back_edge {
                // Havoc the head, then restore only independently established
                // immutable scalar aliases and loop-local premises. Never copy
                // a modified parameter's initial value/path facts into the head.
                if successor.state.is_reachable() {
                    let states = successor
                        .state
                        .cases()
                        .iter()
                        .map(|state| {
                            // One fixed resource identity mapping, even when
                            // scalar/content entry facts have alternatives.
                            // Switching mappings could import another case's
                            // untouched frame at a later back edge.
                            if let Some(entry) = &self.resource_entry {
                                if !state.loop_resources_match_with_parameters(
                                    entry,
                                    &resource_values,
                                    &self.repacked_predicates,
                                    &self.predicate_parameters,
                                ) {
                                    return Err(
                                        CfgAnalysisError::LoopInvariantResourceStateUnsupported,
                                    );
                                }
                            } else {
                                // Bind fold/call declaration candidates to the actual
                                // first-entry packages, never to fresh return
                                // holders or a different conditional world.
                                self.repacked_predicates = predicates::repacked_holders(
                                    state,
                                    &self.repacked_declarations,
                                );
                                if self.repacked_predicates.len()
                                    > crate::verifier::MAX_PREDICATE_INSTANCES
                                {
                                    return Err(
                                        CfgAnalysisError::LoopInvariantResourceStateUnsupported,
                                    );
                                }
                                self.predicate_parameters = state
                                    .loop_predicate_parameters(
                                        &self.changing_scalar_parameters(),
                                        &self.retained_scalar_parameters(),
                                        &self.repacked_predicates,
                                    )
                                    .map_err(|_| {
                                        CfgAnalysisError::LoopInvariantResourceStateUnsupported
                                    })?;
                                self.resource_entry = Some(state.clone());
                            }
                            self.arbitrary_head(state)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    successor.state = ConditionalResourceState::from_cases(
                        states,
                        successor.state.precision_losses().clone(),
                        self.config.guarded_limits(),
                        GuardedReduction::Selective,
                    )
                    .map_err(|error| CfgAnalysisError::ResourceJoin {
                        block: successor.block,
                        error,
                    })?;
                }
                successors.push(successor);
            }
            // Back edges are checked above, never unrolled or merged into the
            // arbitrary head. Unknown/Refuted remain publication barriers.
        }
        evaluated.successors = successors;
        Ok(())
    }

    fn retained_scalar_parameters(&self) -> BTreeSet<VirValueId> {
        let boundary = self.clauses[0].0.boundary.as_ref().unwrap();
        scalars::unchanged(self.function, boundary)
            .into_iter()
            .chain(self.anchors())
            .collect()
    }

    fn changing_scalar_parameters(&self) -> BTreeSet<VirValueId> {
        let boundary = self.clauses[0].0.boundary.as_ref().unwrap();
        let retained = self.retained_scalar_parameters();
        self.function
            .blocks
            .iter()
            .find(|b| b.id == boundary.header)
            .unwrap()
            .parameters
            .iter()
            .filter(|p| matches!(p.ty, VirType::U64 | VirType::Bool) && !retained.contains(&p.id))
            .map(|p| p.id)
            .collect()
    }

    // Only checked views can expose a sealed segment. Raw-field writes owe
    // complete restoration at each loan end. No observing call, independent
    // owner, permission transfer into a view or synthetic address escape.
    fn segment_window(&self, entry: &ResourceState) -> Option<cursor::Cut> {
        use VirInstruction as I;
        let boundary = self.clauses[0].0.boundary.as_ref()?;
        if entry.inductive_predicate_holders().next().is_none()
            || boundary.preheader != self.function.entry
            || boundary.header != boundary.condition
            || self
                .unit
                .as_unit()
                .specs
                .predicate_actions()
                .iter()
                .any(|a| a.location.function() == self.function.id)
        {
            return None;
        }
        let mut guard = None;
        let mut site = None;
        for block in &self.function.blocks {
            for instr in &block.instructions {
                match instr.instruction {
                    I::PointerCompare {
                        predicate: VirIntegerPredicate::NotEqual,
                        left,
                        right,
                        ..
                    } if block.id == boundary.header && guard.is_none() => {
                        guard = Some((left, right))
                    }
                    I::LoanBeginChecked { effect, .. } if boundary.blocks.contains(&block.id) => {
                        site.get_or_insert(effect.loan);
                    }
                    I::Write { access, .. } | I::Store { access, .. }
                        if boundary.blocks.contains(&block.id)
                            && matches!(
                                self.unit.as_unit().memory.kind(access.ty),
                                Some(crate::VirMemoryTypeKind::Pointer {
                                    kind: crate::VirPointerKind::Raw,
                                    ..
                                })
                            ) => {}
                    I::PointerCompare {
                        predicate: VirIntegerPredicate::Equal | VirIntegerPredicate::NotEqual,
                        ..
                    }
                    | I::Check { .. }
                    | I::Constant { .. }
                    | I::WordAdd { .. }
                    | I::Compare { .. }
                    | I::Load { .. }
                    | I::FieldAddress { .. }
                    | I::LoanEnd { .. }
                    | I::PermissionMove { .. } => (),
                    I::RawAddress { .. } if block.id == boundary.preheader => (),
                    _ => return None,
                }
            }
        }
        let (a, b) = guard?;
        let header = self
            .function
            .blocks
            .iter()
            .find(|block| block.id == boundary.header)?;
        if ![a, b]
            .iter()
            .all(|id| header.parameters.iter().any(|p| p.id == *id))
        {
            return None;
        }
        [(a, b), (b, a)].into_iter().find_map(|(cursor, end)| {
            cursor::Cut::infer(
                self.function,
                boundary.header,
                entry,
                cursor,
                entry.segment_cut(boundary.header, site?, cursor, end)?,
            )
        })
    }

    fn arbitrary_head(&self, entry: &ResourceState) -> Result<ResourceState, CfgAnalysisError> {
        let boundary = self.clauses[0].0.boundary.as_ref().unwrap();
        if scalars::reachable_blocks(self.function, boundary).is_some_and(|blocks| {
            boundary
                .back_edges
                .iter()
                .all(|edge| !blocks.contains(&edge.source))
        }) {
            // A dead generated latch is not an iteration. Keep the actual
            // entry facts (including uninitializedness) for this acyclic body.
            return Ok(entry.clone());
        }
        let header = self
            .function
            .blocks
            .iter()
            .find(|b| b.id == boundary.header)
            .unwrap();
        let mut state = ResourceState::new();
        if !entry.allocations().is_empty()
            && !header
                .parameters
                .iter()
                .any(|p| matches!(p.ty, VirType::Pointer { .. }))
        {
            return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
        }
        let repacked = predicates::repacked_holders(entry, &self.repacked_declarations);
        // Every entry world must select the same inductive scalar slots. A
        // different mapping cannot silently change the backedge obligation.
        if entry
            .loop_predicate_parameters(
                &self.changing_scalar_parameters(),
                &self.retained_scalar_parameters(),
                &repacked,
            )
            .map_err(|_| CfgAnalysisError::LoopInvariantResourceStateUnsupported)?
            != self.predicate_parameters
        {
            return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
        }
        let modified = resources::modified_allocations(
            self.unit,
            self.function,
            boundary,
            entry,
            self.registry,
        )?;
        if !state.inherit_loop_resources_with_predicates(entry, &modified, &repacked) {
            return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
        }
        let anchors = self.anchors();
        let stable = scalars::unchanged(self.function, boundary);
        let retained: BTreeSet<_> = stable
            .iter()
            .copied()
            .chain(anchors.iter().copied())
            .collect();
        let cut = self.segment_window(entry);
        state.inherit_loop_scalar_frame(entry, &retained);
        state.inherit_loop_initialization_frame(entry, &retained);
        for &id in &anchors {
            state
                .define_value(id, *entry.value(id).expect("entry scalar anchor"))
                .map_err(|error| CfgAnalysisError::StateDefinition {
                    block: header.id,
                    error,
                })?;
            if matches!(state.value(id), Some(AbstractValue::U64(_))) {
                state.set_word_expression(id, crate::AffineExpression::identity(id));
            }
        }
        for parameter in &header.parameters {
            if !matches!(parameter.ty, VirType::U64 | VirType::Bool)
                && !entry
                    .value(parameter.id)
                    .copied()
                    .is_some_and(ResourceState::stable_loop_value)
            {
                return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
            }
            state
                .define_value(
                    parameter.id,
                    if let Some(pointer) = cut.and_then(|cut| cut.pointer(parameter.id)) {
                        AbstractValue::Pointer(pointer)
                    } else if matches!(parameter.ty, VirType::U64 | VirType::Bool)
                        && !stable.contains(&parameter.id)
                    {
                        unknown_value(parameter.ty)
                    } else {
                        *entry
                            .value(parameter.id)
                            .ok_or(CfgAnalysisError::LoopInvariantResourceStateUnsupported)?
                    },
                )
                .map_err(|error| CfgAnalysisError::StateDefinition {
                    block: header.id,
                    error,
                })?;
            if parameter.ty == VirType::U64 {
                state.set_word_expression(
                    parameter.id,
                    crate::AffineExpression::identity(parameter.id),
                );
            }
        }
        let mut premises = Vec::new();
        let aliases = super::super::summary::scalar_aliases(self.function);
        for parameter in header
            .parameters
            .iter()
            .filter(|p| matches!(p.ty, VirType::U64 | VirType::Bool))
        {
            use super::super::summary::ScalarTerm;
            match aliases.get(&parameter.id) {
                Some(ScalarTerm::Input(slot)) => {
                    // Alias slots refer to the full ABI, not the filtered
                    // scalar-anchor list. Never pin pointer/permission copies.
                    let anchor = self
                        .function
                        .blocks
                        .iter()
                        .find(|b| b.id == self.function.entry)
                        .unwrap()
                        .parameters[*slot]
                        .id;
                    if parameter.ty == VirType::Bool {
                        if let Some(AbstractValue::Bool(value)) = entry.value(anchor) {
                            match value {
                                AbstractBool::True => {
                                    state.narrow_bool_value(parameter.id, true);
                                }
                                AbstractBool::False => {
                                    state.narrow_bool_value(parameter.id, false);
                                }
                                AbstractBool::Unknown => {}
                            }
                        }
                    } else {
                        premises.push(DifferencePremise::EqualOffset {
                            left: R::Value {
                                value: parameter.id,
                                ty: VirType::U64,
                            },
                            right: R::Value {
                                value: anchor,
                                ty: VirType::U64,
                            },
                            offset: 0,
                        });
                    }
                }
                Some(ScalarTerm::Constant(n)) => {
                    state.narrow_word_interval(parameter.id, U64Interval::exact(*n));
                }
                None => {}
            }
        }
        let operand = |o, state: &ResourceState| match o {
            Operand::Value(value) => Some(R::Value {
                value,
                ty: VirType::U64,
            }),
            Operand::Constant(n) => Some(R::Constant(n)),
            Operand::Opened(crate::VirSpecSnapshot::Opened {
                action,
                holder,
                binder,
                ..
            }) => {
                let (AbstractValue::U64(value), expression) =
                    state.opened_predicate_snapshot(action, holder, binder)?
                else {
                    return None;
                };
                value.exact_value().map(R::Constant).or_else(|| {
                    let expression = expression?;
                    state
                        .values()
                        .keys()
                        .copied()
                        .find(|id| expression == crate::AffineExpression::identity(*id))
                        .map(|value| R::Value {
                            value,
                            ty: VirType::U64,
                        })
                })
            }
            Operand::Opened(_) => None,
        };
        for (invariant, _) in &self.clauses {
            let crate::VirSpecClauseKind::Logic { root } = self
                .unit
                .as_unit()
                .specs
                .clause(invariant.clause)
                .unwrap()
                .kind
            else {
                continue;
            };
            for atom in
                scalar_atoms(&self.unit.as_unit().specs, root).expect("admitted scalar clauses")
            {
                match atom {
                    // False/contradictory assumptions do not erase a path here.
                    // Their failed establishment check must remain observable.
                    Atom::Constant | Atom::OpenedCheck => {}
                    Atom::Boolean(id, expected) => {
                        state.narrow_bool_value(id, expected);
                    }
                    Atom::Compare {
                        left,
                        right,
                        strict,
                        equal,
                    } => {
                        // Abstract existentials are not runtime SSA roots. Only
                        // exact constants or surviving origin aliases enter the
                        // existing difference kernel; otherwise keep the check
                        // without inventing a havoc premise.
                        let (Some(left), Some(right)) =
                            (operand(left, &state), operand(right, &state))
                        else {
                            continue;
                        };
                        premises.push(DifferencePremise::Compare {
                            comparison: if equal {
                                C::Equal
                            } else if strict {
                                C::LessThan
                            } else {
                                C::LessOrEqual
                            },
                            left,
                            right,
                        });
                    }
                }
            }
        }
        // These are provisional loop-local premises, not proven global facts.
        // Every escape is contingent on the establishment and preservation
        // obligations in this same analysis; none enter the trust table.
        state.learn_relations(&premises, self.config.relation_limits);
        state.reduce_relation_intervals();
        // Expression parameters use arbitrary-head bounds, never the captured
        // entry intervals. Establish the scalar induction premises first so
        // checked affine domains (e.g. count + 1) can be rebuilt. Only sealed
        // repacked packages are abstracted; opened invariant operands retain
        // their exact epoch throughout the scalar-premise construction above.
        state
            .abstract_loop_predicates_after_havoc_with_parameters(
                entry,
                &modified,
                &repacked,
                &self.predicate_parameters,
            )
            .map_err(|_| CfgAnalysisError::LoopInvariantResourceStateUnsupported)?;
        for (invariant, _) in &self.clauses {
            if let crate::VirSpecClauseKind::Assertion { root } = self
                .unit
                .as_unit()
                .specs
                .clause(invariant.clause)
                .unwrap()
                .kind
            {
                resources::assume_initialized(
                    self.unit,
                    crate::vir::resource_atom(&self.unit.as_unit().specs, root).unwrap(),
                    &mut state,
                    self.config,
                );
            }
        }
        // Havoc may have removed the scalar origin of a logical prefix or
        // captured field guarantee. Recheck sealed packages against the head;
        // copied ghost metadata alone cannot restore such a fact.
        if state
            .closed_predicate_checks()
            .iter()
            .any(|(_, valid)| !valid)
        {
            return Err(CfgAnalysisError::LoopInvariantResourceStateUnsupported);
        }
        Ok(state)
    }
}

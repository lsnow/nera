//! Type-derived interface contracts and typed Spec HIR to Spec VIR conversion.
//! This producer never derives or trusts body-derived verifier summaries.
use super::{
    ByteSpan, FrontendFailure, HirProgram, HirSpecBinderOwner, HirSpecClauseOwner,
    HirSpecContractPosition, HirSpecLocation, HirSpecSnapshot, HirSpecTermKind, HirTrustPolicyKind,
    HirTrustScope, HirTypeId, HirTypeKind, LoweredMemorySchema, RuntimeVirProgram, VirAbiValue,
    VirContractAccess, VirContractFree, VirContractId, VirContractInitialization,
    VirContractLiveness, VirContractOwnership, VirContractPermission, VirContractPointer,
    VirContractPosition, VirContractResourceSummary, VirFunctionId, VirLocation, VirPredicate,
    VirPredicateId, VirRegionId, VirSourceId, VirSourceMap, VirSpecBinder, VirSpecBinderId,
    VirSpecBinderOwner, VirSpecClause, VirSpecClauseId, VirSpecClauseKind, VirSpecClauseOrigin,
    VirSpecClauseOwner, VirSpecEnvironment, VirSpecLocation, VirSpecProve, VirSpecProveId,
    VirSpecSnapshot, VirSpecTerm, VirSpecTermId, VirSpecTermKind, VirSpecType, VirTrustEntry,
    VirTrustEntryId, VirTrustPolicyKind, VirTrustScope, hir_parameter_abi_slot, invalid_hir,
};

mod predicate_inputs;

pub(super) fn infer_contracts(
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    runtime: &RuntimeVirProgram,
    source_map: &VirSourceMap,
    local_specs: &[super::local_spec::LocalSpec],
    loop_specs: &[super::loop_spec::LoopSpec],
    spec_sources: &std::collections::BTreeMap<crate::HirModuleId, VirSourceId>,
) -> Result<VirSpecEnvironment, FrontendFailure> {
    let mut specs = VirSpecEnvironment::implicit(runtime);
    for function in hir
        .functions()
        .iter()
        .filter(|function| function.generic_parameters.is_empty())
    {
        let runtime_function = runtime
            .functions
            .iter()
            .find(|candidate| candidate.id.get() == function.id.get())
            .ok_or_else(|| invalid_hir(function.span))?;
        let origin = source_map
            .origin_at(VirLocation::FunctionEntry {
                function: runtime_function.id,
            })
            .ok_or_else(|| invalid_hir(function.span))?
            .id;
        if specs.contract(runtime_function.contract).is_none() {
            return Err(invalid_hir(function.span));
        }

        let function_abi = runtime
            .abis
            .function(runtime_function.id)
            .ok_or_else(|| invalid_hir(function.span))?;
        for (parameter_index, binding) in function_abi.signature.parameters().iter().enumerate() {
            if binding.interface().transfer == crate::VirInterfaceTransfer::Move
                && let VirAbiValue::Pointer { access, pointee } = binding.value()
                && matches!(
                    memory.schema().kind(access.ty),
                    Some(crate::VirMemoryTypeKind::Pointer {
                        kind: crate::VirPointerKind::Own,
                        ..
                    })
                )
            {
                let [pointer_slot, _permission_slot] = binding.parameter_slots() else {
                    return Err(invalid_hir(function.span));
                };
                add_inferred_own_clause(
                    &mut specs,
                    InferredOwnClause {
                        contract: runtime_function.contract,
                        position: VirContractPosition::Requires,
                        predicate: hir.specs().predicate_interfaces.iter().any(|i| {
                            i.function == function.id
                                && !i.ensures
                                && i.parameters.contains(&(parameter_index as u32))
                        }),
                        pointer_slot: *pointer_slot as usize,
                        pointee: *pointee,
                        origin,
                        source_span: function.span,
                    },
                    memory,
                )?;
            }
            if binding.interface().storage == crate::VirInterfaceStorage::Indirect
                && let VirAbiValue::IndirectAggregate { access } = binding.value()
            {
                let result_initialization = if binding.consumes_indirect_contents(memory.schema()) {
                    VirContractInitialization::Uninitialized
                } else {
                    VirContractInitialization::Initialized
                };
                add_inferred_indirect_abi_clauses(
                    &mut specs,
                    InferredIndirectAbiClauses {
                        contract: runtime_function.contract,
                        access: *access,
                        parameter_slots: binding.parameter_slots(),
                        result_slots: binding.result_slots(),
                        parameter_initialization: VirContractInitialization::Initialized,
                        result_initialization,
                        origin,
                        source_span: function.span,
                    },
                    memory,
                )?;
            }
        }
        if let Some(binding) = function_abi.signature.results().first()
            && binding.interface().transfer == crate::VirInterfaceTransfer::Move
            && let VirAbiValue::Pointer { access, pointee } = binding.value()
            && matches!(
                memory.schema().kind(access.ty),
                Some(crate::VirMemoryTypeKind::Pointer {
                    kind: crate::VirPointerKind::Own,
                    ..
                })
            )
        {
            let [pointer_slot, _permission_slot] = binding.result_slots() else {
                return Err(invalid_hir(function.span));
            };
            add_inferred_own_clause(
                &mut specs,
                InferredOwnClause {
                    contract: runtime_function.contract,
                    position: VirContractPosition::Ensures,
                    predicate: hir
                        .specs()
                        .predicate_interfaces
                        .iter()
                        .any(|i| i.function == function.id && i.ensures),
                    pointer_slot: *pointer_slot as usize,
                    pointee: *pointee,
                    origin,
                    source_span: function.span,
                },
                memory,
            )?;
        }
        if let Some(binding) = function_abi.signature.results().first()
            && binding.interface().storage == crate::VirInterfaceStorage::Indirect
            && let VirAbiValue::IndirectAggregate { access } = binding.value()
        {
            add_inferred_indirect_abi_clauses(
                &mut specs,
                InferredIndirectAbiClauses {
                    contract: runtime_function.contract,
                    access: *access,
                    parameter_slots: binding.parameter_slots(),
                    result_slots: binding.result_slots(),
                    parameter_initialization: VirContractInitialization::Uninitialized,
                    result_initialization: VirContractInitialization::Initialized,
                    origin,
                    source_span: function.span,
                },
                memory,
            )?;
        }
    }
    lower_hir_specs(
        runtime,
        hir,
        memory,
        source_map,
        &mut specs,
        local_specs,
        loop_specs,
        spec_sources,
    )?;
    for invariant in &hir.specs().loop_invariants {
        let id = crate::VirSpecLoopInvariantId::new(invariant.id.get());
        let mapped = loop_specs
            .iter()
            .find(|s| {
                s.function.get() == invariant.function.get() && s.loop_id == invariant.loop_id
            })
            .ok_or_else(|| invalid_hir(invariant.span))?;
        let mut boundary = mapped.boundary.clone();
        let function = runtime
            .functions
            .iter()
            .find(|f| f.id == mapped.function)
            .ok_or_else(|| invalid_hir(invariant.span))?;
        (boundary.entries, boundary.back_edges, boundary.exits) = boundary.edges(function);
        let clause = specs
            .clauses()
            .iter()
            .find(|c| c.owner == VirSpecClauseOwner::LoopInvariant(id))
            .ok_or_else(|| invalid_hir(invariant.span))?;
        let lowered = crate::VirSpecLoopInvariant {
            id,
            function: mapped.function,
            location: clause.location,
            clause: clause.id,
            origin: source_map
                .user_origin(
                    *spec_sources
                        .get(&hir.function_by_id(invariant.function).unwrap().module)
                        .unwrap(),
                    invariant.span,
                )
                .ok_or_else(|| invalid_hir(invariant.span))?,
            boundary: Some(boundary),
        };
        specs.loop_invariants_mut().push(lowered);
    }
    Ok(specs)
}

#[derive(Clone, Copy)]
struct InferredOwnClause {
    predicate: bool,
    contract: VirContractId,
    position: VirContractPosition,
    pointer_slot: usize,
    pointee: crate::VirMemoryAccess,
    origin: crate::VirOriginId,
    source_span: ByteSpan,
}

fn add_inferred_own_clause(
    specs: &mut VirSpecEnvironment,
    clause: InferredOwnClause,
    memory: &LoweredMemorySchema,
) -> Result<(), FrontendFailure> {
    let layout = memory
        .schema()
        .layout(clause.pointee.layout)
        .filter(|layout| layout.ty == clause.pointee.ty)
        .ok_or_else(|| invalid_hir(clause.source_span))?;
    let (pointer, permission) = {
        let contract = specs
            .contract(clause.contract)
            .ok_or_else(|| invalid_hir(clause.source_span))?;
        (
            contract
                .binder(clause.position, clause.pointer_slot)
                .ok_or_else(|| invalid_hir(clause.source_span))?,
            contract
                .binder(clause.position, clause.pointer_slot + 1)
                .ok_or_else(|| invalid_hir(clause.source_span))?,
        )
    };
    let resource = specs
        .contract_mut(clause.contract)
        .ok_or_else(|| invalid_hir(clause.source_span))?
        .add_resource();
    specs
        .add_contract_clause(
            clause.contract,
            clause.position,
            VirSpecClauseOrigin::InferredType {
                origin: clause.origin,
            },
            VirSpecClauseKind::Resource(VirContractResourceSummary {
                resource,
                region: VirRegionId::new(0),
                size_bytes: layout.size_bytes,
                alignment: layout.alignment,
                liveness: VirContractLiveness::Live,
                ownership: VirContractOwnership::Owned,
                initialization: if clause.predicate {
                    VirContractInitialization::Unknown
                } else {
                    VirContractInitialization::Initialized
                },
                pointers: vec![VirContractPointer {
                    binder: pointer,
                    offset_lower: 0,
                    offset_upper: 0,
                    alignment: layout.alignment,
                }],
                permissions: vec![VirContractPermission {
                    binder: permission,
                    start_byte: 0,
                    end_byte: layout.size_bytes,
                    access: VirContractAccess::Write,
                    free: VirContractFree::Yes,
                }],
            }),
        )
        .ok_or_else(|| invalid_hir(clause.source_span))?;
    Ok(())
}

#[derive(Clone, Copy)]
struct InferredIndirectAbiClauses<'slots> {
    contract: VirContractId,
    access: crate::VirMemoryAccess,
    parameter_slots: &'slots [u32],
    result_slots: &'slots [u32],
    parameter_initialization: VirContractInitialization,
    result_initialization: VirContractInitialization,
    origin: crate::VirOriginId,
    source_span: ByteSpan,
}

fn add_inferred_indirect_abi_clauses(
    specs: &mut VirSpecEnvironment,
    clauses: InferredIndirectAbiClauses<'_>,
    memory: &LoweredMemorySchema,
) -> Result<(), FrontendFailure> {
    let [pointer_slot, permission_slot] = clauses.parameter_slots else {
        return Err(invalid_hir(clauses.source_span));
    };
    let [result_permission_slot] = clauses.result_slots else {
        return Err(invalid_hir(clauses.source_span));
    };
    let layout = memory
        .schema()
        .layout(clauses.access.layout)
        .filter(|layout| layout.ty == clauses.access.ty)
        .ok_or_else(|| invalid_hir(clauses.source_span))?;
    let (pointer, parameter_permission, result_permission) = {
        let contract = specs
            .contract(clauses.contract)
            .ok_or_else(|| invalid_hir(clauses.source_span))?;
        (
            contract
                .binder(VirContractPosition::Requires, *pointer_slot as usize)
                .ok_or_else(|| invalid_hir(clauses.source_span))?,
            contract
                .binder(VirContractPosition::Requires, *permission_slot as usize)
                .ok_or_else(|| invalid_hir(clauses.source_span))?,
            contract
                .binder(
                    VirContractPosition::Ensures,
                    *result_permission_slot as usize,
                )
                .ok_or_else(|| invalid_hir(clauses.source_span))?,
        )
    };
    let resource = specs
        .contract_mut(clauses.contract)
        .ok_or_else(|| invalid_hir(clauses.source_span))?
        .add_resource();
    let origin = VirSpecClauseOrigin::InferredType {
        origin: clauses.origin,
    };
    specs
        .add_contract_clause(
            clauses.contract,
            VirContractPosition::Requires,
            origin,
            VirSpecClauseKind::Resource(VirContractResourceSummary {
                resource,
                region: VirRegionId::new(0),
                size_bytes: layout.size_bytes,
                alignment: layout.alignment,
                liveness: VirContractLiveness::Live,
                ownership: VirContractOwnership::Local,
                initialization: clauses.parameter_initialization,
                pointers: vec![VirContractPointer {
                    binder: pointer,
                    offset_lower: 0,
                    offset_upper: 0,
                    alignment: layout.alignment,
                }],
                permissions: vec![VirContractPermission {
                    binder: parameter_permission,
                    start_byte: 0,
                    end_byte: layout.size_bytes,
                    access: VirContractAccess::Write,
                    free: VirContractFree::No,
                }],
            }),
        )
        .ok_or_else(|| invalid_hir(clauses.source_span))?;
    specs
        .add_contract_clause(
            clauses.contract,
            VirContractPosition::Ensures,
            origin,
            VirSpecClauseKind::Resource(VirContractResourceSummary {
                resource,
                region: VirRegionId::new(0),
                size_bytes: layout.size_bytes,
                alignment: layout.alignment,
                liveness: VirContractLiveness::Live,
                ownership: VirContractOwnership::Local,
                initialization: clauses.result_initialization,
                pointers: Vec::new(),
                permissions: vec![VirContractPermission {
                    binder: result_permission,
                    start_byte: 0,
                    end_byte: layout.size_bytes,
                    access: VirContractAccess::Write,
                    free: VirContractFree::No,
                }],
            }),
        )
        .ok_or_else(|| invalid_hir(clauses.source_span))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_hir_specs(
    runtime: &RuntimeVirProgram,
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    source_map: &VirSourceMap,
    specs: &mut VirSpecEnvironment,
    local_specs: &[super::local_spec::LocalSpec],
    loop_specs: &[super::loop_spec::LoopSpec],
    spec_sources: &std::collections::BTreeMap<crate::HirModuleId, VirSourceId>,
) -> Result<(), FrontendFailure> {
    let spec_source_origin =
        |module, span| source_map.user_origin(*spec_sources.get(&module)?, span);
    let clause_base =
        u32::try_from(specs.clauses().len()).map_err(|_| invalid_hir(hir.entry_function().span))?;

    for predicate in hir.predicates() {
        let origin = spec_source_origin(predicate.module, predicate.span)
            .ok_or_else(|| invalid_hir(predicate.span))?;
        specs.predicates_mut().push(VirPredicate {
            representation: predicate
                .representation
                .as_ref()
                .map(|body| {
                    let body = match body {
                        crate::PredicateBody::Finite(body) => body,
                        crate::PredicateBody::Inductive(body) => {
                            return Ok(crate::PredicateBody::Inductive(Box::new(
                                body.try_map_types(&mut |ty| memory.access(ty, predicate.span))?
                            )));
                        }
                    };
                    Ok(crate::PredicateBody::Finite(crate::PredicateRepresentation {
                        logic: body
                            .logic
                            .map_access(&mut |ty| {
                                memory
                                    .access(ty, predicate.span)
                                    .map_err(|_| crate::predicate_logic::LogicError::TypeMismatch)
                            })
                            .map_err(|_| invalid_hir(predicate.span))?,
                        resources: body
                            .resources
                            .iter()
                            .map(|r| {
                                Ok(crate::PredicateStorage {
                                    name: r.name.clone(),
                                    pointee: memory.access(r.pointee, predicate.span)?,
                                    initialized: r.initialized.clone(),
                                })
                            })
                            .collect::<Result<Vec<_>, FrontendFailure>>()?,
                        witnesses: body
                            .witnesses
                            .iter()
                            .map(|w| {
                                Ok(crate::PredicateWitness {
                                    name: w.name.clone(),
                                    ty: memory.access(w.ty, predicate.span)?,
                                    resource: w.resource,
                                    offset: w.offset,
                                })
                            })
                            .collect::<Result<Vec<_>, FrontendFailure>>()?,
                        bounds: body.bounds.clone(),
                        links: body.links.iter().map(|l| Ok(crate::PredicateLink { source:l.source,offset:l.offset,access:memory.access(l.access,predicate.span)?,target:l.target })).collect::<Result<Vec<_>, FrontendFailure>>()?,
                        prefixes: body
                            .prefixes
                            .iter()
                            .map(|p| {
                                Ok(crate::PredicateInitializedPrefix {
                                    resource: p.resource,
                                    array_offset: p.array_offset,
                                    element: memory.access(p.element, predicate.span)?,
                                    length: p.length,
                                    stride: p.stride,
                                    count: match &p.count {
                                        crate::PredicatePrefixCount::Stored { offset } => crate::PredicatePrefixCount::Stored { offset: *offset },
                                        crate::PredicatePrefixCount::Logical(expression) => crate::PredicatePrefixCount::Logical(expression.map_access(&mut |ty| memory.access(ty, predicate.span).map_err(|_| crate::predicate_logic::LogicError::TypeMismatch)).map_err(|_| invalid_hir(predicate.span))?),
                                    },
                                })
                            })
                            .collect::<Result<Vec<_>, FrontendFailure>>()?,
                    }))
                })
                .transpose()?,
            id: VirPredicateId::new(predicate.id.get()),
            name: predicate.name.clone(),
            binders: predicate
                .binders
                .iter()
                .map(|binder| VirSpecBinderId::new(binder.get()))
                .collect(),
            origin,
            body: match predicate.body {
                Some(clause) => Some(
                    shifted_clause_id(clause_base, clause)
                        .ok_or_else(|| invalid_hir(predicate.span))?,
                ),
                None => None,
            },
        });
    }

    if let Some(p) = &hir.specs().protocol {
        use crate::predicate_logic::protocol::{Operation, Protocol};
        let module = hir
            .function_by_id(p.operations[0].function)
            .ok_or_else(|| invalid_hir(p.origin))?
            .module;
        let origin = |s| spec_source_origin(module, s).ok_or_else(|| invalid_hir(s));
        specs.protocol = Some(Protocol {
            name: p.name.clone(),
            states: p.states.clone(),
            fragment: p.fragment.clone(),
            owner: memory.access(p.owner, p.origin)?,
            field: memory.field(p.field, p.origin)?,
            words: p.words,
            origin: origin(p.origin)?,
            operations: p
                .operations
                .iter()
                .map(|op| {
                    Ok(Operation {
                        function: VirFunctionId::new(op.function.get()),
                        requires: op.requires.clone(),
                        ensures: op.ensures.clone(),
                        origin: origin(op.origin)?,
                    })
                })
                .collect::<Result<Vec<_>, FrontendFailure>>()?,
        });
    }
    for helper in &hir.specs().helpers {
        use crate::predicate_logic::{
            LogicType as T,
            auxiliary::{CheckedDeclaration, Definition},
        };
        let d = &helper.definition;
        let span = hir.entry_function().span;
        let parameters = d
            .parameters
            .iter()
            .map(|t| {
                Ok(match t {
                    T::U64 => T::U64,
                    T::Usize => T::Usize,
                    T::Bool => T::Bool,
                    T::Resource(t) => T::Resource(memory.access(*t, span)?),
                    T::Address(t) => T::Address(memory.access(*t, span)?),
                })
            })
            .collect::<Result<Vec<_>, FrontendFailure>>()?;
        specs.helpers.push(CheckedDeclaration {
            definition: Definition {
                name: d.name.clone(),
                module: spec_sources
                    .get(&crate::HirModuleId::new(d.module))
                    .ok_or_else(|| invalid_hir(span))?
                    .get(),
                parameters,
                premise: d.premise.clone(),
                conclusion: d.conclusion.clone(),
                dependencies: d.dependencies.clone(),
                induction: d.induction,
            },
            proof: helper.proof.clone(),
        });
    }
    for application in &hir.specs().helper_applications {
        let mut application = application.clone();
        use crate::predicate_logic::auxiliary::Target;
        if let Target::Clause(id) | Target::Loop(id) = &mut application.target {
            *id = id
                .checked_add(clause_base)
                .ok_or_else(|| invalid_hir(hir.entry_function().span))?;
        }
        specs.helper_applications.push(application);
    }

    for binder in &hir.specs().binders {
        let origin = spec_source_origin(binder_module(hir, binder.owner), binder.span)
            .ok_or_else(|| invalid_hir(binder.span))?;
        specs.binders_mut().push(VirSpecBinder {
            id: VirSpecBinderId::new(binder.id.get()),
            owner: match binder.owner {
                HirSpecBinderOwner::Clause(clause) => VirSpecBinderOwner::Clause(
                    shifted_clause_id(clause_base, clause)
                        .ok_or_else(|| invalid_hir(binder.span))?,
                ),
                HirSpecBinderOwner::Predicate(predicate) => {
                    VirSpecBinderOwner::Predicate(VirPredicateId::new(predicate.get()))
                }
            },
            name: binder.name.clone(),
            ty: lower_spec_type(hir, binder.ty).ok_or_else(|| invalid_hir(binder.span))?,
            origin,
        });
    }

    for term in &hir.specs().terms {
        let origin = spec_source_origin(clause_module(hir, term.clause), term.span)
            .ok_or_else(|| invalid_hir(term.span))?;
        specs.terms_mut().push(VirSpecTerm {
            id: VirSpecTermId::new(term.id.get()),
            clause: shifted_clause_id(clause_base, term.clause)
                .ok_or_else(|| invalid_hir(term.span))?,
            ty: lower_spec_type(hir, term.ty).ok_or_else(|| invalid_hir(term.span))?,
            kind: if let HirSpecTermKind::Snapshot(HirSpecSnapshot::Local { local, .. }) = term.kind
                && let HirSpecLocation::Statement { prove, .. } =
                    hir.specs().clauses[term.clause.index()].location
            {
                let binding = local_specs
                    .iter()
                    .find(|s| s.prove == Some(prove))
                    .ok_or_else(|| invalid_hir(term.span))?;
                VirSpecTermKind::Snapshot(binding.scalar(
                    local,
                    lower_spec_type(hir, term.ty).ok_or_else(|| invalid_hir(term.span))?,
                    term.span,
                )?)
            } else if let HirSpecTermKind::Snapshot(HirSpecSnapshot::LoopEntry {
                function,
                loop_id,
                local,
            }) = term.kind
            {
                let binding = loop_specs
                    .iter()
                    .find(|s| s.function.get() == function.get() && s.loop_id == loop_id)
                    .and_then(|s| s.boundary.bindings.iter().find(|b| b.local == local.get()))
                    .ok_or_else(|| {
                        let mut failure = FrontendFailure::unsupported(
                            term.span,
                            "loop entry scalar is not retained at the header",
                        );
                        failure.source = hir
                            .function_by_id(function)
                            .map(|f| VirSourceId::new(f.module.get()));
                        failure
                    })?;
                VirSpecTermKind::Snapshot(VirSpecSnapshot::Value {
                    function: VirFunctionId::new(function.get()),
                    value: binding.entry,
                })
            } else if let HirSpecTermKind::Snapshot(HirSpecSnapshot::Local { local, function }) =
                term.kind
                && let HirSpecLocation::LoopHead { loop_id, .. } =
                    hir.specs().clauses[term.clause.index()].location
            {
                let binding = loop_specs
                    .iter()
                    .find(|s| s.function.get() == function.get() && s.loop_id == loop_id)
                    .and_then(|s| s.boundary.bindings.iter().find(|b| b.local == local.get()))
                    .ok_or_else(|| {
                        let mut failure = FrontendFailure::unsupported(
                            term.span,
                            "loop snapshot is not retained as a scalar head parameter",
                        );
                        failure.source = hir
                            .function_by_id(function)
                            .map(|f| VirSourceId::new(f.module.get()));
                        failure
                    })?;
                VirSpecTermKind::Snapshot(VirSpecSnapshot::Value {
                    function: VirFunctionId::new(function.get()),
                    value: binding.head,
                })
            } else {
                lower_spec_term_kind(hir, memory, &term.kind, term.span)?
            },
            origin,
        });
    }

    for assertion in &hir.specs().assertions {
        specs.assertions_mut().push(crate::VirSpecAssertion {
            id: crate::VirSpecAssertionId::new(assertion.id.get()),
            clause: shifted_clause_id(clause_base, assertion.clause)
                .ok_or_else(|| invalid_hir(assertion.span))?,
            kind: lower_assertion(
                hir,
                memory,
                &assertion.kind,
                assertion.span,
                if let HirSpecLocation::Statement { prove, .. } =
                    hir.specs().clauses[assertion.clause.index()].location
                {
                    Some(
                        local_specs
                            .iter()
                            .find(|s| s.prove == Some(prove))
                            .ok_or_else(|| invalid_hir(assertion.span))?,
                    )
                } else {
                    None
                },
                if let HirSpecLocation::LoopHead { function, loop_id } =
                    hir.specs().clauses[assertion.clause.index()].location
                {
                    Some(
                        loop_specs
                            .iter()
                            .find(|s| s.function.get() == function.get() && s.loop_id == loop_id)
                            .ok_or_else(|| invalid_hir(assertion.span))?,
                    )
                } else {
                    None
                },
            )?,
            origin: spec_source_origin(clause_module(hir, assertion.clause), assertion.span)
                .ok_or_else(|| invalid_hir(assertion.span))?,
        });
    }

    for clause in &hir.specs().clauses {
        let origin = spec_source_origin(clause_module(hir, clause.id), clause.span)
            .ok_or_else(|| invalid_hir(clause.span))?;
        specs.clauses_mut().push(VirSpecClause {
            id: shifted_clause_id(clause_base, clause.id)
                .ok_or_else(|| invalid_hir(clause.span))?,
            owner: match clause.owner {
                HirSpecClauseOwner::Contract { contract, position } => {
                    VirSpecClauseOwner::Contract {
                        contract: VirContractId::new(contract.get()),
                        position: match position {
                            HirSpecContractPosition::Requires => VirContractPosition::Requires,
                            HirSpecContractPosition::Ensures => VirContractPosition::Ensures,
                        },
                    }
                }
                HirSpecClauseOwner::Prove(prove) => {
                    VirSpecClauseOwner::Prove(VirSpecProveId::new(prove.get()))
                }
                HirSpecClauseOwner::TrustEntry(entry) => {
                    VirSpecClauseOwner::TrustEntry(VirTrustEntryId::new(entry.get()))
                }
                HirSpecClauseOwner::LoopInvariant(invariant) => VirSpecClauseOwner::LoopInvariant(
                    crate::VirSpecLoopInvariantId::new(invariant.get()),
                ),
            },
            location: lower_spec_location(clause.location, local_specs, loop_specs)
                .ok_or_else(|| invalid_hir(clause.span))?,
            origin: VirSpecClauseOrigin::Explicit { origin },
            kind: match clause.root {
                crate::HirSpecRoot::Pure(root) => VirSpecClauseKind::Logic {
                    root: VirSpecTermId::new(root.get()),
                },
                crate::HirSpecRoot::Assertion(root) => VirSpecClauseKind::Assertion {
                    root: crate::VirSpecAssertionId::new(root.get()),
                },
            },
        });
    }

    for contract in hir.contracts() {
        let lowered = specs
            .contract_mut(VirContractId::new(contract.id.get()))
            .ok_or_else(|| invalid_hir(contract.span))?;
        for clause in &contract.clauses {
            lowered.clauses.push(
                shifted_clause_id(clause_base, *clause)
                    .ok_or_else(|| invalid_hir(contract.span))?,
            );
        }
    }

    for (interface_index, interface) in hir.specs().predicate_interfaces.iter().enumerate() {
        let function = hir
            .function_by_id(interface.function)
            .ok_or_else(|| invalid_hir(interface.span))?;
        let abi = &runtime
            .abis
            .function(VirFunctionId::new(function.id.get()))
            .ok_or_else(|| invalid_hir(interface.span))?
            .signature;
        let mut bindings = Vec::new();
        for parameter in &interface.parameters {
            let binding = if interface.ensures && !interface.in_place {
                abi.results().get(*parameter as usize)
            } else {
                abi.parameters().get(*parameter as usize)
            }
            .ok_or_else(|| invalid_hir(interface.span))?;
            if interface.in_place
                || (interface.ensures
                    && matches!(
                        binding.value(),
                        crate::VirAbiValue::IndirectAggregate { .. }
                    ))
            {
                let [pointer, _] = binding.parameter_slots() else {
                    return Err(invalid_hir(interface.span));
                };
                let [permission] = binding.result_slots() else {
                    return Err(invalid_hir(interface.span));
                };
                bindings.push((*pointer, *permission));
                continue;
            }
            let slots = if interface.ensures {
                binding.result_slots()
            } else {
                binding.parameter_slots()
            };
            let [pointer, permission] = slots else {
                return Err(invalid_hir(interface.span));
            };
            bindings.push((*pointer, *permission));
        }
        specs
            .predicate_interfaces_mut()
            .push(crate::VirPredicateInterface {
                predicate: crate::VirPredicateId::new(interface.predicate.get()),
                function: VirFunctionId::new(interface.function.get()),
                ensures: interface.ensures,
                in_place: interface.in_place,
                holder: if interface.fields.iter().any(|p| !p.is_empty()) {
                    0x8000_0000 + interface_index as u32
                } else if interface.ensures {
                    0
                } else {
                    function
                        .body()
                        .ok_or_else(|| invalid_hir(interface.span))?
                        .parameters[interface.parameters[0] as usize]
                        .get()
                },
                bindings,
                fields: interface
                    .fields
                    .iter()
                    .map(|path| {
                        path.iter()
                            .map(|id| memory.field(*id, interface.span))
                            .collect()
                    })
                    .collect::<Result<_, _>>()?,
                arguments: crate::predicate_logic::WitnessArguments {
                    values: vec![],
                    inputs: interface
                        .arguments
                        .inputs
                        .iter()
                        .map(|(ty, input)| {
                            predicate_inputs::lower(
                                *ty,
                                *input,
                                abi,
                                memory,
                                interface.ensures,
                                interface.span,
                            )
                        })
                        .collect::<Result<_, FrontendFailure>>()?,
                    arguments: interface
                        .arguments
                        .arguments
                        .iter()
                        .map(|expr| {
                            expr.map_access(&mut |ty| {
                                memory
                                    .access(ty, interface.span)
                                    .map_err(|_| crate::predicate_logic::LogicError::TypeMismatch)
                            })
                            .map_err(|_| invalid_hir(interface.span))
                        })
                        .collect::<Result<_, _>>()?,
                },
                origin: spec_source_origin(function.module, interface.span)
                    .ok_or_else(|| invalid_hir(interface.span))?,
            });
    }
    for action in &hir.specs().predicate_actions {
        let span = action.span;
        let local = local_specs
            .iter()
            .find(|s| s.predicate_action == Some(action.id))
            .ok_or_else(|| invalid_hir(span))?;
        let crate::VirSpecLocation::Runtime(location) = local.location() else {
            return Err(invalid_hir(span));
        };
        let origin = spec_source_origin(
            hir.function_by_id(action.function)
                .ok_or_else(|| invalid_hir(span))?
                .module,
            span,
        )
        .ok_or_else(|| invalid_hir(span))?;
        let bindings = |locals: &[crate::HirLocalId]| {
            locals
                .iter()
                .map(|id| {
                    let v = local.values.get(id).ok_or_else(|| invalid_hir(span))?;
                    Ok(crate::VirPredicateBinding {
                        pointer: v.value,
                        permission: v.permission.ok_or_else(|| invalid_hir(span))?,
                    })
                })
                .collect::<Result<Vec<_>, FrontendFailure>>()
        };
        use crate::{HirPredicateActionKind as H, VirPredicateActionKind as V};
        let kind = match &action.kind {
            H::Compose {
                open,
                head,
                arguments,
                positions,
            } => V::Compose {
                open: *open,
                // PermissionMove preserves the pointer SSA across local
                // renaming. This coordinate is not an owner or a generation.
                holder: local
                    .values
                    .get(head)
                    .ok_or_else(|| invalid_hir(span))?
                    .value
                    .get(),
                head: bindings(&[*head])?[0],
                arguments: arguments
                    .iter()
                    .map(|id| {
                        local
                            .values
                            .get(id)
                            .map(|v| v.value)
                            .ok_or_else(|| invalid_hir(span))
                    })
                    .collect::<Result<_, _>>()?,
                children: positions
                    .iter()
                    .map(|(_, id)| {
                        id.map(|h| {
                            local
                                .values
                                .get(&h)
                                .map(|v| v.value.get())
                                .ok_or_else(|| invalid_hir(span))
                        })
                        .transpose()
                    })
                    .collect::<Result<_, _>>()?,
            },
            H::Inductive(request) => {
                let mut mapped = request.map(
                    |id| {
                        local
                            .values
                            .get(&id)
                            .map(|v| v.value)
                            .ok_or_else(|| invalid_hir(span))
                    },
                    |id| {
                        let v = local.values.get(&id).ok_or_else(|| invalid_hir(span))?;
                        Ok(crate::VirPredicateBinding {
                            pointer: v.value,
                            permission: v.permission.ok_or_else(|| invalid_hir(span))?,
                        })
                    },
                )?;
                if request.position_base() && hir.predicate(action.predicate).is_some_and(|p|matches!(&p.representation,Some(crate::PredicateBody::Inductive(body)) if body.step.children.len()>1)) {
                mapped.holder=mapped.parameters.first().ok_or_else(||invalid_hir(span))?.get();
            }
                V::Inductive(mapped)
            }
            H::Fold { holder, locals } => V::Fold {
                holder: *holder,
                bindings: bindings(locals)?,
            },
            H::Unfold { holder, locals } => V::Unfold {
                holder: *holder,
                bindings: bindings(locals)?,
            },
            H::Move {
                source,
                destination,
            } => V::Move {
                source: *source,
                destination: *destination,
            },
            H::Finish { holder } => V::Finish { holder: *holder },
        };
        let map_type = |ty| match ty {
            crate::predicate_logic::LogicType::U64 => Ok(crate::predicate_logic::LogicType::U64),
            crate::predicate_logic::LogicType::Usize => {
                Ok(crate::predicate_logic::LogicType::Usize)
            }
            crate::predicate_logic::LogicType::Bool => Ok(crate::predicate_logic::LogicType::Bool),
            crate::predicate_logic::LogicType::Resource(ty) => Ok(
                crate::predicate_logic::LogicType::Resource(memory.access(ty, span)?),
            ),
            crate::predicate_logic::LogicType::Address(_) => Err(invalid_hir(span)),
        };
        let witnesses = crate::predicate_logic::WitnessArguments {
            arguments: action
                .witnesses
                .arguments
                .iter()
                .map(|expr| {
                    expr.map_access(&mut |ty| {
                        memory
                            .access(ty, span)
                            .map_err(|_| crate::predicate_logic::LogicError::TypeMismatch)
                    })
                    .map_err(|_| invalid_hir(span))
                })
                .collect::<Result<_, _>>()?,
            inputs: action
                .witnesses
                .inputs
                .iter()
                .map(|(ty, id)| {
                    Ok((
                        map_type(*ty)?,
                        match id {
                            crate::predicate_logic::WitnessInput::Result(_)
                            | crate::predicate_logic::WitnessInput::ResultField { .. } => {
                                return Err(invalid_hir(span));
                            }
                            crate::predicate_logic::WitnessInput::Memory {
                                base,
                                offset,
                                access,
                                time,
                            } => crate::predicate_logic::WitnessInput::Memory {
                                base: local
                                    .values
                                    .get(base)
                                    .ok_or_else(|| invalid_hir(span))?
                                    .value,
                                offset: *offset,
                                access: memory.access(*access, span)?,
                                time: *time,
                            },
                            crate::predicate_logic::WitnessInput::Scalar(id) => {
                                crate::predicate_logic::WitnessInput::Scalar(
                                    local.values.get(id).ok_or_else(|| invalid_hir(span))?.value,
                                )
                            }
                            crate::predicate_logic::WitnessInput::Opened {
                                action,
                                holder,
                                binder,
                            } => crate::predicate_logic::WitnessInput::Opened {
                                action: *action,
                                holder: *holder,
                                binder: *binder,
                            },
                        },
                    ))
                })
                .collect::<Result<_, FrontendFailure>>()?,
            values: action
                .witnesses
                .values
                .iter()
                .map(|(id, expr)| {
                    Ok((
                        *id,
                        expr.map_access(&mut |ty| {
                            memory
                                .access(ty, span)
                                .map_err(|_| crate::predicate_logic::LogicError::TypeMismatch)
                        })
                        .map_err(|_| invalid_hir(span))?,
                    ))
                })
                .collect::<Result<_, FrontendFailure>>()?,
        };
        specs
            .predicate_actions_mut()
            .push(crate::VirPredicateAction {
                id: action.id,
                predicate: crate::VirPredicateId::new(action.predicate.get()),
                location,
                origin,
                kind,
                witnesses,
            });
    }
    for prove in &hir.specs().proves {
        let origin = spec_source_origin(clause_module(hir, prove.clause), prove.span)
            .ok_or_else(|| invalid_hir(prove.span))?;
        specs.proves_mut().push(VirSpecProve {
            id: VirSpecProveId::new(prove.id.get()),
            function: VirFunctionId::new(prove.function.get()),
            location: lower_spec_location(prove.location, local_specs, loop_specs)
                .ok_or_else(|| invalid_hir(prove.span))?,
            clause: shifted_clause_id(clause_base, prove.clause)
                .ok_or_else(|| invalid_hir(prove.span))?,
            origin,
        });
    }
    for entry in &hir.specs().trust_entries {
        let origin = spec_source_origin(clause_module(hir, entry.clause), entry.span)
            .ok_or_else(|| invalid_hir(entry.span))?;
        specs.trust_entries_mut().push(VirTrustEntry {
            id: VirTrustEntryId::new(entry.id.get()),
            scope: match entry.scope {
                HirTrustScope::FunctionEntry { function } => VirTrustScope::FunctionEntry {
                    function: VirFunctionId::new(function.get()),
                },
                HirTrustScope::FunctionResult { function } => VirTrustScope::FunctionResult {
                    function: VirFunctionId::new(function.get()),
                },
            },
            policy: match entry.policy {
                HirTrustPolicyKind::EntryPointAssumption => {
                    VirTrustPolicyKind::EntryPointAssumption
                }
                HirTrustPolicyKind::ForeignContract => VirTrustPolicyKind::ForeignContract,
                HirTrustPolicyKind::ExternallyVerified => VirTrustPolicyKind::ExternallyVerified,
            },
            clause: shifted_clause_id(clause_base, entry.clause)
                .ok_or_else(|| invalid_hir(entry.span))?,
            origin,
        });
    }
    Ok(())
}

fn clause_module(hir: &HirProgram, clause: crate::HirSpecClauseId) -> crate::HirModuleId {
    hir.function_by_id(hir.specs().clauses[clause.index()].location.function())
        .expect("validated clause owner")
        .module
}

fn binder_module(hir: &HirProgram, owner: HirSpecBinderOwner) -> crate::HirModuleId {
    match owner {
        HirSpecBinderOwner::Clause(clause) => clause_module(hir, clause),
        HirSpecBinderOwner::Predicate(predicate) => hir.predicates()[predicate.index()].module,
    }
}

pub(super) fn spec_source_spans(hir: &HirProgram, module: crate::HirModuleId) -> Vec<ByteSpan> {
    hir.predicates()
        .iter()
        .filter(|predicate| predicate.module == module)
        .map(|predicate| predicate.span)
        .chain(
            hir.specs()
                .protocol
                .iter()
                .filter(|p| {
                    hir.function_by_id(p.operations[0].function)
                        .is_some_and(|f| f.module == module)
                })
                .flat_map(|p| {
                    std::iter::once(p.origin).chain(p.operations.iter().map(|o| o.origin))
                }),
        )
        .chain(
            hir.specs()
                .predicate_interfaces
                .iter()
                .filter(|i| {
                    hir.function_by_id(i.function)
                        .is_some_and(|f| f.module == module)
                })
                .map(|i| i.span),
        )
        .chain(
            hir.specs()
                .predicate_actions
                .iter()
                .filter(|a| {
                    hir.function_by_id(a.function)
                        .is_some_and(|f| f.module == module)
                })
                .map(|a| a.span),
        )
        .chain(
            hir.specs()
                .binders
                .iter()
                .filter(|binder| binder_module(hir, binder.owner) == module)
                .map(|binder| binder.span),
        )
        .chain(
            hir.specs()
                .terms
                .iter()
                .filter(|term| clause_module(hir, term.clause) == module)
                .map(|term| term.span),
        )
        .chain(
            hir.specs()
                .assertions
                .iter()
                .filter(|assertion| clause_module(hir, assertion.clause) == module)
                .map(|assertion| assertion.span),
        )
        .chain(
            hir.specs()
                .clauses
                .iter()
                .filter(|clause| clause_module(hir, clause.id) == module)
                .map(|clause| clause.span),
        )
        .chain(
            hir.specs()
                .proves
                .iter()
                .filter(|prove| clause_module(hir, prove.clause) == module)
                .map(|prove| prove.span),
        )
        .chain(
            hir.specs()
                .trust_entries
                .iter()
                .filter(|entry| clause_module(hir, entry.clause) == module)
                .map(|entry| entry.span),
        )
        .chain(
            hir.specs()
                .loop_invariants
                .iter()
                .filter(|invariant| clause_module(hir, invariant.clause) == module)
                .map(|invariant| invariant.span),
        )
        .collect()
}

fn shifted_clause_id(
    base: u32,
    clause: crate::frontend::hir::HirSpecClauseId,
) -> Option<VirSpecClauseId> {
    base.checked_add(clause.get()).map(VirSpecClauseId::new)
}

fn lower_spec_type(hir: &HirProgram, ty: HirTypeId) -> Option<VirSpecType> {
    match hir.type_kind(ty)? {
        HirTypeKind::Bool => Some(VirSpecType::Bool),
        HirTypeKind::Integer(crate::frontend::hir::HirIntegerType::U64) => Some(VirSpecType::U64),
        HirTypeKind::Integer(crate::frontend::hir::HirIntegerType::Usize)
            if hir.data_layout().usize_size_bytes == 8 =>
        {
            Some(VirSpecType::U64)
        }
        _ => None,
    }
}

fn lower_assertion(
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    kind: &crate::HirSpecAssertionKind,
    span: ByteSpan,
    local: Option<&super::local_spec::LocalSpec>,
    loop_spec: Option<&super::loop_spec::LoopSpec>,
) -> Result<crate::VirSpecAssertionKind, FrontendFailure> {
    use crate::SpecAssertionKind as A;
    let term = |id: crate::HirSpecTermId| VirSpecTermId::new(id.get());
    let assertion = |id: crate::HirSpecAssertionId| crate::VirSpecAssertionId::new(id.get());
    let snapshot = |s, authority| {
        if let Some(local) = local {
            local.pointer(s, authority, span)
        } else if let Some(loop_spec) = loop_spec {
            super::local_spec::pointer_snapshot(
                loop_spec.function,
                &loop_spec.values,
                s,
                authority,
                span,
            )
        } else if authority {
            lower_authority_snapshot(hir, memory, s, span)
        } else {
            lower_snapshot(hir, memory, s, span)
        }
    };
    let claim = |c: &crate::SpecMemoryClaim<HirSpecSnapshot, crate::HirSpecTermId, HirTypeId>| -> Result<_, FrontendFailure> {
        Ok(crate::SpecMemoryClaim {
            pointer: snapshot(c.pointer, false)?,
            authority: snapshot(c.authority, true)?,
            start_bytes: term(c.start_bytes), end_bytes: term(c.end_bytes),
            layout: memory.access(c.layout, span)?, access: c.access,
        })
    };
    Ok(match kind {
        A::Footprint { write, range } => A::Footprint {
            write: *write,
            range: range
                .as_ref()
                .map(|r| {
                    Ok::<_, FrontendFailure>(crate::SpecMemoryRange {
                        pointer: snapshot(r.pointer, false)?,
                        start_bytes: term(r.start_bytes),
                        end_bytes: term(r.end_bytes),
                        layout: memory.access(r.layout, span)?,
                    })
                })
                .transpose()?,
        },
        A::Disjoint { left, right } => {
            let range = |r: &crate::SpecMemoryRange<
                HirSpecSnapshot,
                crate::HirSpecTermId,
                HirTypeId,
            >|
             -> Result<_, FrontendFailure> {
                Ok(crate::SpecMemoryRange {
                    pointer: snapshot(r.pointer, false)?,
                    start_bytes: term(r.start_bytes),
                    end_bytes: term(r.end_bytes),
                    layout: memory.access(r.layout, span)?,
                })
            };
            A::Disjoint {
                left: range(left)?,
                right: range(right)?,
            }
        }
        A::Alive(pointer) => A::Alive(snapshot(*pointer, false)?),
        A::SameAllocation { left, right } => A::SameAllocation {
            left: snapshot(*left, false)?,
            right: snapshot(*right, false)?,
        },
        A::Initialized {
            pointer,
            start_bytes,
            end_bytes,
            layout,
        } => A::Initialized {
            pointer: snapshot(*pointer, false)?,
            start_bytes: term(*start_bytes),
            end_bytes: term(*end_bytes),
            layout: memory.access(*layout, span)?,
        },
        A::Pure(id) => A::Pure(term(*id)),
        A::Permission(c) => A::Permission(claim(c)?),
        A::PointsTo { memory, value } => A::PointsTo {
            memory: claim(memory)?,
            value: value.map(term),
        },
        A::Conditional { guard, body } => A::Conditional {
            guard: crate::VirSpecTermId::new(guard.get()),
            body: assertion(*body),
        },
        A::Separation(ids) => A::Separation(ids.iter().copied().map(assertion).collect()),
        A::Exists {
            binder,
            body,
            witness,
        } => A::Exists {
            binder: VirSpecBinderId::new(binder.get()),
            body: assertion(*body),
            witness: witness.map(term),
        },
    })
}

fn lower_authority_snapshot(
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    snapshot: HirSpecSnapshot,
    span: ByteSpan,
) -> Result<VirSpecSnapshot, FrontendFailure> {
    let ty = match snapshot {
        HirSpecSnapshot::Local { function, local } => hir
            .function_by_id(function)
            .and_then(|f| f.body())
            .and_then(|b| b.locals.get(local.get() as usize))
            .map(|l| l.ty),
        HirSpecSnapshot::Result { function } => hir
            .function_by_id(function)
            .map(|f| f.signature.return_type),
        _ => None,
    }
    .ok_or_else(|| invalid_hir(span))?;
    let target = match hir.type_kind(ty) {
        Some(crate::HirTypeKind::Reference { pointee, .. }) => *pointee,
        _ => ty,
    };
    let offset = if matches!(
        hir.type_kind(target),
        Some(crate::HirTypeKind::Slice { .. })
    ) {
        2
    } else {
        1
    };
    // Validated sized Own/reference ABI is exactly [pointer, permission]. Raw
    // pointers cannot supply authority; HIR validation rejects that case.
    Ok(match lower_snapshot(hir, memory, snapshot, span)? {
        VirSpecSnapshot::Parameter { function, slot } => VirSpecSnapshot::Parameter {
            function,
            slot: slot.checked_add(offset).ok_or_else(|| invalid_hir(span))?,
        },
        VirSpecSnapshot::Result { function, slot } => VirSpecSnapshot::Result {
            function,
            slot: slot.checked_add(offset).ok_or_else(|| invalid_hir(span))?,
        },
        VirSpecSnapshot::Value { .. }
        | VirSpecSnapshot::EntryParameter { .. }
        | VirSpecSnapshot::Opened { .. }
        | VirSpecSnapshot::Memory { .. } => {
            return Err(invalid_hir(span));
        }
    })
}

fn lower_snapshot(
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    snapshot: HirSpecSnapshot,
    span: ByteSpan,
) -> Result<VirSpecSnapshot, FrontendFailure> {
    Ok(match snapshot {
        HirSpecSnapshot::Opened {
            function,
            action,
            holder,
            binder,
        } => VirSpecSnapshot::Opened {
            function: VirFunctionId::new(function.get()),
            action,
            holder,
            binder,
        },
        HirSpecSnapshot::Length {
            function,
            parameter,
            entry,
        } => {
            let Some(parameter) = parameter else {
                return Ok(VirSpecSnapshot::Result {
                    function: VirFunctionId::new(function.get()),
                    slot: 1,
                });
            };
            let local = *hir
                .function_by_id(function)
                .and_then(|f| f.body())
                .and_then(|b| b.parameters.get(parameter as usize))
                .ok_or_else(|| invalid_hir(span))?;
            let slot = hir_parameter_abi_slot(hir, memory, function, local, span)?
                .checked_add(1)
                .ok_or_else(|| invalid_hir(span))?;
            let function = VirFunctionId::new(function.get());
            if entry {
                VirSpecSnapshot::EntryParameter { function, slot }
            } else {
                VirSpecSnapshot::Parameter { function, slot }
            }
        }
        HirSpecSnapshot::Memory {
            function,
            parameter,
            old,
            projection,
        } => VirSpecSnapshot::Memory {
            function: VirFunctionId::new(function.get()),
            parameter,
            old,
            projection: match projection {
                crate::SpecMemoryProjection::Cell => crate::SpecMemoryProjection::Cell,
                crate::SpecMemoryProjection::Field(field) => {
                    crate::SpecMemoryProjection::Field(memory.field(field, span)?)
                }
                crate::SpecMemoryProjection::Fields(path) => {
                    let fields = path
                        .fields()
                        .iter()
                        .map(|field| memory.field(*field, span))
                        .collect::<Result<Vec<_>, _>>()?;
                    crate::SpecMemoryProjection::Fields(
                        crate::SpecMemoryFieldPath::new(&fields)
                            .ok_or_else(|| invalid_hir(span))?,
                    )
                }
                crate::SpecMemoryProjection::Index(index) => {
                    crate::SpecMemoryProjection::Index(index)
                }
            },
        },
        HirSpecSnapshot::EntryParameter {
            function,
            parameter,
        } => {
            let local = *hir
                .function_by_id(function)
                .and_then(|f| f.body())
                .and_then(|body| body.parameters.get(parameter as usize))
                .ok_or_else(|| invalid_hir(span))?;
            VirSpecSnapshot::EntryParameter {
                function: VirFunctionId::new(function.get()),
                slot: hir_parameter_abi_slot(hir, memory, function, local, span)?,
            }
        }
        HirSpecSnapshot::Local { function, local } => VirSpecSnapshot::Parameter {
            function: VirFunctionId::new(function.get()),
            slot: hir_parameter_abi_slot(hir, memory, function, local, span)?,
        },
        HirSpecSnapshot::Result { function } => VirSpecSnapshot::Result {
            function: VirFunctionId::new(function.get()),
            slot: 0,
        },
        HirSpecSnapshot::LoopEntry { .. } => return Err(invalid_hir(span)),
    })
}

fn lower_spec_location(
    location: HirSpecLocation,
    local_specs: &[super::local_spec::LocalSpec],
    loop_specs: &[super::loop_spec::LoopSpec],
) -> Option<VirSpecLocation> {
    match location {
        HirSpecLocation::Statement { function, prove } => local_specs
            .iter()
            .find(|s| s.prove == Some(prove) && s.function.get() == function.get())
            .map(super::local_spec::LocalSpec::location),
        HirSpecLocation::FunctionEntry { function } => Some(VirSpecLocation::FunctionEntry {
            function: VirFunctionId::new(function.get()),
        }),
        HirSpecLocation::FunctionResult { function } => Some(VirSpecLocation::FunctionResult {
            function: VirFunctionId::new(function.get()),
        }),
        HirSpecLocation::LoopHead { function, loop_id } => loop_specs
            .iter()
            .find(|s| s.function.get() == function.get() && s.loop_id == loop_id)
            .map(|s| {
                VirSpecLocation::Runtime(VirLocation::BlockEntry {
                    function: s.function,
                    block: s.boundary.header,
                })
            }),
    }
}

fn lower_spec_term_kind(
    hir: &HirProgram,
    memory: &LoweredMemorySchema,
    kind: &HirSpecTermKind,
    source_span: ByteSpan,
) -> Result<VirSpecTermKind, FrontendFailure> {
    let term = |id: crate::frontend::hir::HirSpecTermId| VirSpecTermId::new(id.get());
    Ok(match kind {
        HirSpecTermKind::Bool(value) => VirSpecTermKind::Bool(*value),
        HirSpecTermKind::CheckedAdd { left, right } => VirSpecTermKind::CheckedAdd {
            left: term(*left),
            right: term(*right),
        },
        HirSpecTermKind::CheckedSub { left, right } => VirSpecTermKind::CheckedSub {
            left: term(*left),
            right: term(*right),
        },
        HirSpecTermKind::CheckedScale { operand, stride } => VirSpecTermKind::CheckedScale {
            operand: term(*operand),
            stride: *stride,
        },
        HirSpecTermKind::RangeContains {
            outer_start,
            outer_end,
            inner_start,
            inner_end,
        } => VirSpecTermKind::RangeContains {
            outer_start: term(*outer_start),
            outer_end: term(*outer_end),
            inner_start: term(*inner_start),
            inner_end: term(*inner_end),
        },
        HirSpecTermKind::RangeDisjoint {
            left_start,
            left_end,
            right_start,
            right_end,
        } => VirSpecTermKind::RangeDisjoint {
            left_start: term(*left_start),
            left_end: term(*left_end),
            right_start: term(*right_start),
            right_end: term(*right_end),
        },
        HirSpecTermKind::U64(value) => VirSpecTermKind::U64(*value),
        HirSpecTermKind::Binder(binder) => {
            VirSpecTermKind::Binder(VirSpecBinderId::new(binder.get()))
        }
        HirSpecTermKind::Snapshot(snapshot) => {
            VirSpecTermKind::Snapshot(lower_snapshot(hir, memory, *snapshot, source_span)?)
        }
        HirSpecTermKind::Equal { left, right } => VirSpecTermKind::Equal {
            left: term(*left),
            right: term(*right),
        },
        HirSpecTermKind::LessThan { left, right } => VirSpecTermKind::LessThan {
            left: term(*left),
            right: term(*right),
        },
        HirSpecTermKind::LessOrEqual { left, right } => VirSpecTermKind::LessOrEqual {
            left: term(*left),
            right: term(*right),
        },
        HirSpecTermKind::Not(operand) => VirSpecTermKind::Not(term(*operand)),
        HirSpecTermKind::And(operands) => {
            VirSpecTermKind::And(operands.iter().copied().map(term).collect())
        }
        HirSpecTermKind::Or(operands) => {
            VirSpecTermKind::Or(operands.iter().copied().map(term).collect())
        }
    })
}

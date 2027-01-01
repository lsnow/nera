//! Eliminate exactly one independent receipt into the chosen attached spine.
//! The former child of the removed owner is not a premise of the new edge.
use super::super::boundary::Call;
use super::*;

pub(in crate::verifier) fn insert(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    site: VirLocation,
    proof: &Insertion,
    budget: &mut LogicBudget,
) -> Result<Call, Error> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = site
    else {
        return Err(Error::Profile);
    };
    let runtime = unit.runtime();
    if unit.application_entry() != Some(function)
        || !input.loans.is_empty()
        || !input.predicates.finite.is_empty()
    {
        return Err(Error::Profile);
    }
    let instruction = runtime
        .functions
        .iter()
        .find(|g| g.id == function)
        .and_then(|f| f.blocks.iter().find(|b| b.id == block))
        .and_then(|b| b.instructions.get(ordinal as usize))
        .ok_or(Error::Profile)?;
    let I::Call {
        arguments,
        results,
        target,
    } = &instruction.instruction
    else {
        return Err(Error::Profile);
    };
    let ([a, p, x, q], [result, token]) = (arguments.as_slice(), results.as_slice()) else {
        return Err(Error::Profile);
    };
    let callee = runtime.call_target_id(target).ok_or(Error::Profile)?;
    let f = runtime
        .functions
        .iter()
        .find(|g| g.id == callee)
        .ok_or(Error::Profile)?;
    let Some(Obligation::Detached(receipt, generation)) = input.predicates.extraction else {
        return Err(Error::Profile);
    };
    let item = input
        .inductive_predicate_instance(receipt)
        .ok_or(Error::Profile)?;
    let moved = step_of(item)?;
    let incoming = PredicateBinding {
        pointer: *a,
        permission: *p,
    };
    let member = PredicateBinding {
        pointer: *x,
        permission: *q,
    };
    let mut roots = input.predicates.inductive.iter().filter(|(_, r)| {
        r.construction
            .step()
            .is_some_and(|h| h.binding == Some(incoming))
    });
    let (&holder, root) = roots.next().ok_or(Error::Profile)?;
    let head = step_of(root)?;
    let decl = unit
        .as_unit()
        .specs
        .predicates()
        .get(proof.predicate.get() as usize)
        .ok_or(Error::Profile)?;
    if roots.next().is_some()
        || holder == receipt
        || root.declaration() != proof.predicate
        || item.id != generation
        || item.definition != root.definition
        || item.memory != root.memory
        || root.memory != *runtime.memory
        || !matches!(&decl.representation,Some(crate::PredicateBody::Inductive(d)) if **d==root.definition.body)
        || unit
            .as_unit()
            .source_map
            .source_span_for_origin(decl.origin)
            .is_none_or(|s| s.source.get() != root.definition.module)
        || moved.binding != Some(member)
        || moved.residual.is_some()
        || moved.retired_predecessor.is_some()
        || !matches!(
            moved.allocation,
            AbstractAllocationId::SummaryInstance { resource: 1.., .. }
        )
        || moved.pointer.domain() != crate::VirPointerDomain::Allocation
        || moved.pointer.slice_footprint().is_some()
        || input
            .allocation(moved.allocation)
            .is_none_or(|a| a.region() != Some(crate::VirRegionId::new(0)))
    {
        return Err(Error::Instruction(site));
    }
    relink::check_detached_frame(input, receipt, budget).map_err(resource)?;
    let request = DecompositionRequest {
        holder,
        instance: root.id,
        cut: root.id,
        module: root.definition.module,
    };
    let path = audited_spine(input, request, Some(receipt), budget)?;
    // Retire the checked independent opening only in the private candidate.
    // Check all remaining roots (including prior non-contiguous edits) before
    // performing writes. A stale receipt cannot excuse a damaged frame.
    let mut out = input.transition_candidate();
    out.predicates
        .inductive
        .remove(&receipt)
        .ok_or(Error::Profile)?;
    out.predicates.extraction = None;
    factory::check_frame(&out).map_err(|e| resource(InductiveCheckError::Resource(e)))?;
    let mut before = input.clone();
    *before.value_mut(*p).ok_or(Error::Profile)? = AbstractValue::Permission(head.permission);
    proof.plan.bind(f, &proof.exits, &proof.effects, budget)?;
    if !proof.covers_suffix() {
        return Err(Error::Profile);
    }
    let (evidence, route, boundary) = proof.plan.insertion(path.len() > 1).ok_or(Error::Profile)?;
    let delivery = proof
        .plan
        .expand(evidence, path.len())
        .ok_or(Error::Profile)?;
    let bound = boundary
        .operands(path.iter().copied(), Some(item))
        .ok_or(Error::Profile)?;
    apply_stores(&mut out, runtime.memory, &bound, f, &route.stores)?;
    *out.value_mut(*q).ok_or(Error::Profile)? = AbstractValue::Permission(
        moved
            .permission
            .with_availability(PermissionAvailability::Consumed),
    );
    out.define_value(result.id, AbstractValue::Pointer(head.pointer))
        .map_err(|_| Error::Profile)?;
    out.define_value(
        token.id,
        AbstractValue::Permission(
            head.permission
                .with_availability(PermissionAvailability::Consumed),
        ),
    )
    .map_err(|_| Error::Profile)?;
    let binding = PredicateBinding {
        pointer: result.id,
        permission: token.id,
    };
    let originals = product::Product::bind(input, &path, Some(item))?;
    originals.withdraw(&mut out, holder)?;
    let instance = originals.install(&mut out, delivery, (holder, binding), None, budget)?;
    let current = audited_spine(
        &out,
        DecompositionRequest {
            instance,
            cut: instance,
            ..request
        },
        None,
        budget,
    )?;
    let joined = product::Product::bind(&out, &current, None)?;
    originals.verify(joined, delivery, budget)?;
    factory::check_frame(&out).map_err(|e| resource(InductiveCheckError::Resource(e)))?;
    if input.spends_receipt(incoming, member, &out, binding) != Some(delivery) {
        return Err(Error::Profile);
    }
    Ok(Call {
        state: out,
        before,
        evidence,
    })
}

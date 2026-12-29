//! Independent typed ABI checks, without resource assumptions or summaries.
use crate::predicate_logic::{LogicType, WitnessInput, inductive::InductiveDefinition};
use crate::{
    VirAbiSignature, VirAbiValue, VirIntegerType, VirInterfaceTransfer, VirMemoryAccess,
    VirMemorySchema, VirMemoryTypeKind, VirPointerKind, VirPredicateInterface,
};

/// Synthetic coordinate shared by source requests and the result boundary.
/// The slot must be vacant; its number is never a membership credential.
pub(crate) fn result_receipt_holder(root: u32) -> u32 {
    if root == u32::MAX {
        u32::MAX - 1
    } else {
        u32::MAX
    }
}

/// Empty constructors have a distinct physical interface. A raw pointer
/// with an unknown summary is never sufficient: discharge the actual Base
/// on the returned SSA, and reconstruct it at each call.
fn empty_factory(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
    access: VirMemoryAccess,
) -> Option<crate::VirPredicateId> {
    let [block] = f.blocks.as_slice() else {
        return None;
    };
    let [result] = unit.runtime.abis.function(f.id)?.signature.results() else {
        return None;
    };
    let [predicate] = unit.specs.predicates() else {
        return None;
    };
    let crate::PredicateBody::Inductive(body) = predicate.representation.as_ref()? else {
        return None;
    };
    let mut actions = unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == f.id)
        .peekable();
    actions.peek()?;
    let VirAbiValue::Scalar { access: ty, .. } = result.value() else {
        return None;
    };
    let VirMemoryTypeKind::Pointer {
        kind: VirPointerKind::Raw,
        pointee,
        ..
    } = unit.memory.kind(ty.ty)?
    else {
        return None;
    };
    let folded = actions.all(|a| {
        let crate::VirPredicateActionKind::Inductive(r) = &a.kind else {
            return false;
        };
        a.predicate == predicate.id
            && r.position_base()
            && matches!(r.kind, crate::InductivePredicateActionKind::Fold { .. })
    });
    (folded
        && body.step.children.len() > 1
        && f.signature.parameters.is_empty()
        && body
            .parameters
            .iter()
            .all(|p| p.ty == LogicType::Address(access))
        && result.interface().transfer == VirInterfaceTransfer::Copy
        && result.result_slots() == [0]
        && *pointee == access.ty
        && unit.specs.contract(f.contract)?.clauses.is_empty()
        && !unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        && matches!(
            block.terminator.terminator,
            crate::VirTerminator::Return { .. }
        )
        && block
            .instructions
            .iter()
            .all(|i| matches!(i.instruction, crate::VirInstruction::Constant { .. })))
    .then_some(predicate.id)
}

/// Two complete packages in the existing indirect aggregate ABI. The only
/// physical input is the uninitialized result buffer, never an input tree.
pub(crate) fn pair_factory(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType};
    let [VirType::Pointer { access }, VirType::Permission] = f.signature.parameters.as_slice()
    else {
        return None;
    };
    let abi = &unit.runtime.abis.function(f.id)?.signature;
    let [out] = abi.results() else { return None };
    let [block] = f.blocks.as_slice() else {
        return None;
    };
    let [decl] = unit.specs.predicates() else {
        return None;
    };
    let Some(crate::PredicateBody::Inductive(body)) = &decl.representation else {
        return None;
    };
    if !abi.parameters().is_empty()
        || f.signature.results != [VirType::Permission]
        || out.parameter_slots() != [0, 1]
        || out.result_slots() != [0]
        || out.interface().transfer != VirInterfaceTransfer::Move
        || out.value() != &(VirAbiValue::IndirectAggregate { access: *access })
        || body.step.children.len() < 2
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        || !unit.specs.contract(f.contract)?.clauses.iter().all(|id| {
            unit.specs.clause(*id).is_some_and(|c| {
                matches!(c.origin, crate::VirSpecClauseOrigin::InferredType { .. })
            })
        })
        || !matches!(
            block.terminator.terminator,
            crate::VirTerminator::Return { .. }
        )
    {
        return None;
    }
    let positions = body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(&unit.memory),
            &mut Default::default(),
            false,
        )
        .ok()?;
    let shape = unit.memory.object_shape(*access).ok()?;
    let [a, b] = shape.resource_leaves() else {
        return None;
    };
    if positions[0].root != 0
        || !shape.variants().is_empty()
        || a.access() != b.access()
        || !matches!(unit.memory.kind(a.access().ty), Some(VirMemoryTypeKind::Pointer{kind:VirPointerKind::Own,pointee,..}) if *pointee==positions[0].pointee.ty)
    {
        return None;
    }
    let mut actions = unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == f.id)
        .peekable();
    (actions.peek().is_some()
        && actions.all(|a| {
            a.predicate == decl.id
                && matches!(a.kind, crate::VirPredicateActionKind::Compose { .. })
        })
        && block.instructions.iter().all(|op| {
            matches!(
                op.instruction,
                I::LocalStorage { .. }
                    | I::ObjectTransfer {
                        source_mode: crate::VirObjectSourceMode::Move,
                        ..
                    }
                    | I::ResourceInitialize { .. }
                    | I::Allocate { .. }
                    | I::Constant { .. }
                    | I::RawAddress { .. }
                    | I::FieldAddress { .. }
                    | I::Initialize { .. }
                    | I::Write { .. }
                    | I::Store { .. }
                    | I::Load { .. }
                    | I::Check { .. }
                    | I::PointerCompare { .. }
                    | I::PermissionMove { .. }
                    | I::PermissionAttachAt { .. }
                    | I::PermissionDetachAt { .. }
            )
        }))
    .then_some(decl.id)
}

/// A closed construction returning one owner, a pair or a standalone Base. No pointer argument can
/// supply an external suffix. This selects a proof obligation, not a proof.
pub(crate) fn segment_factory(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType};
    if f.signature.results == [VirType::Permission] {
        return pair_factory(unit, f);
    }
    if let [VirType::Pointer { access }] = f.signature.results.as_slice() {
        return empty_factory(unit, f, *access);
    }
    let [VirType::Pointer { access }, VirType::Permission] = f.signature.results.as_slice() else {
        return None;
    };
    let [block] = f.blocks.as_slice() else {
        return None;
    };
    let [result] = unit.runtime.abis.function(f.id)?.signature.results() else {
        return None;
    };
    if !f.signature.parameters.is_empty()
        || result.interface().transfer != VirInterfaceTransfer::Move
        || !matches!(
            block.terminator.terminator,
            crate::VirTerminator::Return { .. }
        )
        || !unit.specs.contract(f.contract)?.clauses.iter().all(|id| {
            unit.specs.clause(*id).is_some_and(|c| {
                matches!(c.origin, crate::VirSpecClauseOrigin::InferredType { .. })
            })
        })
        || !matches!(result.value(), VirAbiValue::Pointer{pointee,access:ty} if pointee==access && matches!(unit.memory.kind(ty.ty),Some(VirMemoryTypeKind::Pointer{kind:VirPointerKind::Own,..})))
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        || !block.instructions.iter().all(|i| {
            matches!(
                i.instruction,
                I::Allocate { .. }
                    | I::Constant { .. }
                    | I::RawAddress { .. }
                    | I::FieldAddress { .. }
                    | I::Initialize { .. }
                    | I::Write { .. }
                    | I::Store { .. }
                    | I::PermissionMove { .. }
                    | I::PermissionAttach { .. }
                    | I::PermissionAttachAt { .. }
                    | I::DropOwn { .. }
                    | I::ObjectDrop { .. }
                    | I::Free { .. }
            )
        })
    {
        return None;
    }
    let mut actions = unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == f.id);
    let predicate = actions.next()?.predicate;
    if actions.any(|a| a.predicate != predicate) {
        return None;
    }
    let crate::PredicateBody::Inductive(body) = unit
        .specs
        .predicates()
        .get(predicate.get() as usize)?
        .representation
        .as_ref()?
    else {
        return None;
    };
    if body.step.children.len() > 1 {
        let shapes = body
            .validate_positions(
                &crate::vir::inductive_schema::Schema(&unit.memory),
                &mut Default::default(),
                false,
            )
            .ok()?;
        return (shapes[0].pointee == *access
            && shapes[0].root == 0
            && unit
                .specs
                .predicate_actions()
                .iter()
                .filter(|a| a.location.function() == f.id)
                .all(|a| {
                    matches!(
                        a.kind,
                        crate::VirPredicateActionKind::Compose { open: false, .. }
                    )
                }))
        .then_some(predicate);
    }
    let segment = crate::predicate_logic::auxiliary::induction::traversal_shape(body)?;
    (segment.ty == *access && segment.root == 0 && segment.end == 1 && segment.last.is_none())
        .then_some(predicate)
}

/// Runtime admission for a closed word computation with a candidate pool
/// cut. A cycle through the jump target is not a proof: the CFG must bind
/// the initial package, all incoming edges and every consuming call.
pub(crate) fn pool_header(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirBlockId> {
    use crate::{VirInstruction as I, VirType};
    if f.signature.parameters.iter().any(|t| *t != VirType::U64)
        || f.signature.results != [VirType::U64]
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|a| a.function == f.id)
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|a| a.function == f.id)
    {
        return None;
    }
    let entry = f.blocks.iter().find(|b| b.id == f.entry)?;
    let crate::VirTerminator::Jump { target } = &entry.terminator.terminator else {
        return None;
    };
    let header = target.block;
    let mut attach = false;
    let mut consume = false;
    let mut back = false;
    for block in &f.blocks {
        if block.id != f.entry
            && matches!(&block.terminator.terminator,crate::VirTerminator::Jump{target} if target.block==header)
        {
            back = true;
        }
        for op in &block.instructions {
            match &op.instruction {
                I::PermissionAttach { .. } => attach = true,
                I::Call { target, .. } => {
                    let g = unit
                        .runtime
                        .functions
                        .iter()
                        .find(|g| g.name == target.symbol)?;
                    if g.id == f.id
                        || target.contract != g.contract
                        || target.signature != g.signature
                        || !consumes_segment(unit, g.id)
                    {
                        return None;
                    }
                    consume = true;
                }
                _ => {}
            }
        }
    }
    (header != f.entry && attach && consume && back).then_some(header)
}

/// A word boundary around local segment construction and disposal. This is
/// only a call-graph/ABI check: the recursive proof, actual attachment chain,
/// mandatory unpack and discharge at *each* exit are separate obligations.
pub(crate) fn segment_computation(unit: &crate::VirUnit, f: &crate::VirFunction) -> bool {
    use crate::{VirInstruction as I, VirType};
    if f.signature.parameters != [VirType::U64]
        || f.signature.results != [VirType::U64]
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        || !unit.specs.predicate_actions().iter().any(|a| {
            a.location.function() == f.id
                && matches!(a.kind, crate::VirPredicateActionKind::Inductive(_))
        })
    {
        return false;
    }
    let mut drain = false;
    for i in f.blocks.iter().flat_map(|b| &b.instructions) {
        let I::Call { target, .. } = &i.instruction else {
            continue;
        };
        let Some(child) = unit
            .runtime
            .functions
            .iter()
            .find(|g| g.name == target.symbol)
        else {
            return false;
        };
        if f.id == child.id
            || child.signature != target.signature
            || child.contract != target.contract
        {
            return false;
        }
        if consumes_segment(unit, child.id) {
            drain = true;
        } else if !extraction_candidate(unit, child) {
            return false;
        }
    }
    drain
}

/// Runtime admission only. A self edge with this ABI does not establish a
/// segment premise, strict descent, result relation or callable summary.
pub(crate) fn extraction_candidate(unit: &crate::VirUnit, f: &crate::VirFunction) -> bool {
    use crate::{VirInstruction as I, VirType};
    let [
        ptr @ VirType::Pointer { access },
        VirType::Permission,
        target,
    ] = f.signature.parameters.as_slice()
    else {
        return false;
    };
    let matching_segment = |p: &crate::VirPredicate| {
        let Some(crate::PredicateBody::Inductive(d)) = &p.representation else {
            return false;
        };
        if *target == VirType::U64 {
            keyed_predicate(unit, f) == Some(p.id)
        } else {
            crate::predicate_logic::auxiliary::induction::segment_shape(d)
                .is_some_and(|s| s.ty == *access && s.predecessor.is_some())
        }
    };
    if (ptr != target && *target != VirType::U64)
        || f.signature.results != [*ptr, VirType::Permission]
        || f.id == unit.runtime.entry
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
        || !unit.specs.predicates().iter().any(matching_segment)
        || !direct_owners(unit, f, *access)
    {
        return false;
    }
    let mut cut = false;
    let mut attach = false;
    let mut detach = false;
    for op in f.blocks.iter().flat_map(|b| &b.instructions) {
        match &op.instruction {
            I::Call { target, .. }
                if !cut
                    && target.symbol == f.name
                    && target.signature == f.signature
                    && target.contract == f.contract =>
            {
                cut = true
            }
            I::Compare { .. } if *target == VirType::U64 => (),
            I::PermissionAttach { .. } => attach = true,
            I::PermissionDetach { .. } => detach = true,
            I::Constant { .. }
            | I::RawAddress { .. }
            | I::PointerCompare { .. }
            | I::FieldAddress { .. }
            | I::Load { .. }
            | I::Write { .. }
            | I::PermissionMove { .. } => (),
            _ => return false,
        }
    }
    cut && attach && detach
}

/// A scalar selector is not an address. This candidate must have an
/// unambiguous three-coordinate representation, constructor and drain.
/// The actual selector load, comparison and descent are proved separately.
pub(crate) fn keyed_predicate(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::VirType;
    let [
        ptr @ VirType::Pointer { access },
        VirType::Permission,
        VirType::U64,
    ] = f.signature.parameters.as_slice()
    else {
        return None;
    };
    if f.signature.results != [*ptr, VirType::Permission] {
        return None;
    }
    let [decl] = unit.specs.predicates() else {
        return None;
    };
    let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
        return None;
    };
    let shape = crate::predicate_logic::auxiliary::induction::traversal_shape(d)?;
    (shape.ty == *access
        && shape.root == 0
        && shape.end == 1
        && shape.before == Some(2)
        && shape.last.is_none()
        && unit
            .runtime
            .functions
            .iter()
            .any(|factory| segment_factory(unit, factory) == Some(decl.id))
        && unit
            .runtime
            .functions
            .iter()
            .any(|drain| consumes_segment(unit, drain.id)))
    .then_some(decl.id)
}

/// An insertion candidate consumes two equally typed owners, but the second
/// must be an independent, cleared receipt of the matching extraction. This
/// only admits the ABI. Neither the slot rewrite nor any call is proved here.
pub(crate) fn insertion_predicate(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType as V};
    let [p @ V::Pointer { access }, V::Permission, q, V::Permission] =
        f.signature.parameters.as_slice()
    else {
        return None;
    };
    if p != q
        || f.signature.results != [*p, V::Permission]
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|i| i.function == f.id)
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
        || !direct_owners(unit, f, *access)
    {
        return None;
    }
    let mut detach = false;
    for op in f.blocks.iter().flat_map(|b| &b.instructions) {
        match op.instruction {
            I::PermissionDetach { .. } => detach = true,
            I::PermissionAttach { .. }
            | I::Constant { .. }
            | I::RawAddress { .. }
            | I::PointerCompare { .. }
            | I::FieldAddress { .. }
            | I::Load { .. }
            | I::Write { .. }
            | I::PermissionMove { .. } => (),
            _ => return None,
        }
    }
    if !detach {
        return None;
    }
    unit.runtime.functions.iter().find_map(|g| {
        let predicate = keyed_predicate(unit, g)?;
        (g.signature.results == f.signature.results && extraction_candidate(unit, g))
            .then_some(predicate)
    })
}

/// An invariant elsewhere in the unit cannot justify a recursive step.
/// The only permitted companion is a separately checked, call-free leaf
/// returning the very same sealed predicate.
pub(crate) fn segment_reader(
    unit: &crate::VirUnit,
    id: crate::VirFunctionId,
    predicate: crate::VirPredicateId,
) -> bool {
    let mut interfaces = unit
        .specs
        .predicate_interfaces()
        .iter()
        .filter(|i| i.function == id);
    let (Some(a), Some(b), None) = (interfaces.next(), interfaces.next(), interfaces.next()) else {
        return false;
    };
    a.predicate == predicate
        && b.predicate == predicate
        && a.ensures != b.ensures
        && !a.in_place
        && !b.in_place
        && unit
            .runtime
            .functions
            .iter()
            .find(|f| f.id == id)
            .is_some_and(|f| {
                f.blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .all(|op| !matches!(op.instruction, crate::VirInstruction::Call { .. }))
            })
}

pub(crate) fn isolated_extraction(unit: &crate::VirUnit, f: &crate::VirFunction) -> bool {
    unit.specs.loop_invariants().is_empty()
        || keyed_predicate(unit, f).is_some_and(|predicate| {
            unit.specs
                .loop_invariants()
                .iter()
                .all(|i| i.function != f.id && segment_reader(unit, i.function, predicate))
        })
}

/// Two logical Move owners and an indirect product. Admission selects
/// the frame proof; neither the ABI nor a field name proves a transfer.
pub(crate) fn position_transfer(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType};
    let [decl] = unit.specs.predicates() else {
        return None;
    };
    let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
        return None;
    };
    let abi = &unit.runtime.abis.function(f.id)?.signature;
    let [left, right] = abi.parameters() else {
        return None;
    };
    let [out] = abi.results() else { return None };
    let VirAbiValue::IndirectAggregate { access } = out.value() else {
        return None;
    };
    let shape = unit.memory.object_shape(*access).ok()?;
    let [a, b] = shape.resource_leaves() else {
        return None;
    };
    let VirMemoryTypeKind::Struct { fields } = unit.memory.kind(access.ty)? else {
        return None;
    };
    let VirAbiValue::Pointer {
        access: ty,
        pointee,
    } = left.value()
    else {
        return None;
    };
    if body.step.children.len() < 2
        || fields.len() != 2
        || fields
            .iter()
            .any(|id| unit.memory.field(*id).is_none_or(|f| f.ty != ty.ty))
        || f.id == unit.runtime.entry
        || f.signature.results != [VirType::Permission]
        || left.parameter_slots() != [0, 1]
        || right.parameter_slots() != [2, 3]
        || out.parameter_slots() != [4, 5]
        || out.result_slots() != [0]
        || [left, right, out]
            .iter()
            .any(|v| v.interface().transfer != VirInterfaceTransfer::Move)
        || left.value() != right.value()
        || !shape.variants().is_empty()
        || a.access() != b.access()
        || *ty != a.access()
        || body.parameters.first()?.ty != LogicType::Address(*pointee)
        || !matches!(
            unit.memory.kind(ty.ty),
            Some(VirMemoryTypeKind::Pointer {
                kind: VirPointerKind::Own,
                ..
            })
        )
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|p| p.function == f.id)
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
        || !unit.specs.contract(f.contract)?.clauses.iter().all(|id| {
            unit.specs.clause(*id).is_some_and(|c| {
                matches!(c.origin, crate::VirSpecClauseOrigin::InferredType { .. })
            })
        })
    {
        return None;
    }
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .all(|op| {
            matches!(
                op.instruction,
                I::Constant { .. }
                    | I::FieldAddress { .. }
                    | I::Load { .. }
                    | I::PointerCompare { .. }
                    | I::RawAddress { .. }
                    | I::Write { .. }
                    | I::PermissionMove { .. }
                    | I::PermissionDetachAt { .. }
                    | I::PermissionAttachAt { .. }
                    | I::LocalStorage { .. }
                    | I::ResourceInitialize { .. }
                    | I::ObjectTransfer {
                        source_mode: crate::VirObjectSourceMode::Move,
                        ..
                    }
            )
        })
        .then_some(decl.id)
}

/// Private structural consumer. Admission selects a constructor proof;
/// it does not assert that any child has been consumed.
pub(crate) fn position_drain(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType};
    let [decl] = unit.specs.predicates() else {
        return None;
    };
    let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
        return None;
    };
    let [VirType::Pointer { access }, VirType::Permission] = f.signature.parameters.as_slice()
    else {
        return None;
    };
    if f.id == unit.runtime.entry
        || f.signature.results != [VirType::U64]
        || body.step.children.len() < 2
        || !direct_owners(unit, f, *access)
        || unit
            .specs
            .predicate_interfaces()
            .iter()
            .any(|p| p.function == f.id)
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
    {
        return None;
    }
    if body.parameters.first()?.ty != LogicType::Address(*access) {
        return None;
    }
    let positions = body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(&unit.memory),
            &mut Default::default(),
            false,
        )
        .ok()?;
    let mut calls = 0;
    for op in f.blocks.iter().flat_map(|b| &b.instructions) {
        match &op.instruction {
            I::Call { target, .. }
                if target.symbol == f.name
                    && target.contract == f.contract
                    && target.signature == f.signature =>
            {
                calls += 1
            }
            I::PermissionDetachAt { field, .. }
                if positions.iter().any(|p| p.child_field == *field) => {}
            I::Constant { .. }
            | I::PermissionMove { .. }
            | I::PointerCompare { .. }
            | I::FieldAddress { .. }
            | I::Load { .. }
            | I::Free { .. }
            | I::ObjectDrop { .. } => {}
            _ => return None,
        }
    }
    (calls > 0).then_some(decl.id)
}

// Only inferred whole-owner clauses, one per owner slot. They do not
// describe the attachment graph or the disposition of any input.
fn direct_owners(unit: &crate::VirUnit, f: &crate::VirFunction, node: VirMemoryAccess) -> bool {
    use crate::{
        VirContractPosition as Position, VirSpecClauseKind, VirSpecClauseOrigin, VirSpecClauseOwner,
    };
    let Some(contract) = unit.specs.contract(f.contract) else {
        return false;
    };
    let Some(layout) = unit.memory.layout(node.layout) else {
        return false;
    };
    let check = |id, position, pointer, permission| {
        let Some(c) = unit.specs.clause(id) else {
            return false;
        };
        let VirSpecClauseKind::Resource(r) = &c.kind else {
            return false;
        };
        matches!(c.origin, VirSpecClauseOrigin::InferredType { .. })
            && c.owner
                == (VirSpecClauseOwner::Contract {
                    contract: f.contract,
                    position,
                })
            && r.size_bytes == layout.size_bytes
            && r.alignment == layout.alignment
            && r.region == crate::VirRegionId::new(0)
            && r.liveness == crate::VirContractLiveness::Live
            && r.ownership == crate::VirContractOwnership::Owned
            && r.initialization == crate::VirContractInitialization::Initialized
            && matches!(r.pointers.as_slice(),[p] if p.binder.get()==pointer && p.offset_lower==0 && p.offset_upper==0 && p.alignment==layout.alignment)
            && matches!(r.permissions.as_slice(),[p] if p.binder.get()==permission && p.start_byte==0 && p.end_byte==layout.size_bytes && p.access==crate::VirContractAccess::Write && p.free==crate::VirContractFree::Yes)
    };
    let Some(entry) = unit.runtime.abis.function(f.id) else {
        return false;
    };
    let abi = &entry.signature;
    let Some(first) = abi.parameters().first() else {
        return false;
    };
    if abi.physical() != &f.signature
        || first.interface().transfer != VirInterfaceTransfer::Move
        || !matches!(first.value(),VirAbiValue::Pointer{access,pointee} if *pointee==node && matches!(unit.memory.kind(access.ty),Some(VirMemoryTypeKind::Pointer{kind:VirPointerKind::Own,..})))
    {
        return false;
    }
    // Contract binders number physical parameters followed by results. A
    // Copy occupies a slot but supplies no owner and consumes no clause.
    let mut clauses = contract.clauses.iter();
    let mut next = 0;
    for (bindings, position) in [
        (abi.parameters(), Position::Requires),
        (abi.results(), Position::Ensures),
    ] {
        let input = position == Position::Requires;
        let base = next;
        for binding in bindings {
            let slots = if input {
                binding.parameter_slots()
            } else {
                binding.result_slots()
            };
            if binding.interface().storage != crate::VirInterfaceStorage::Direct
                || (!input && !binding.parameter_slots().is_empty())
                || (input && !binding.result_slots().is_empty())
            {
                return false;
            }
            match (binding.interface().transfer, slots) {
                (VirInterfaceTransfer::Copy, [i])
                    if *i == next - base
                        && match binding.value() {
                            VirAbiValue::Scalar {
                                ty: crate::VirType::U64,
                                ..
                            } => true,
                            // A raw selector is a Copy scalar, not another
                            // ABI owner even when its pointee type matches.
                            VirAbiValue::Scalar {
                                access,
                                ty: crate::VirType::Pointer { access: target },
                            } => {
                                input
                                    && *target == node
                                    && matches!(
                                        unit.memory.kind(access.ty),
                                        Some(VirMemoryTypeKind::Pointer {
                                            kind: VirPointerKind::Raw,
                                            ..
                                        })
                                    )
                            }
                            _ => false,
                        } =>
                {
                    next += 1
                }
                (VirInterfaceTransfer::Move, [i, j])
                    if binding.value() == first.value()
                        && *i == next - base
                        && *j == next - base + 1
                        && clauses
                            .next()
                            .is_some_and(|id| check(*id, position, base + *i, base + *j)) =>
                {
                    next += 2
                }
                _ => return false,
            }
        }
        let physical = if input {
            &f.signature.parameters
        } else {
            &f.signature.results
        };
        if (next - base) as usize != physical.len() {
            return false;
        }
    }
    clauses.next().is_none()
}

/// A lone precondition is not a general disposal contract. A destructive
/// leaf either returns after one head or re-establishes the entire input
/// contract at an explicit tail jump. The two dispositions cannot mix.
pub(crate) fn consumes_head(unit: &crate::VirUnit, id: crate::VirFunctionId) -> bool {
    consuming_leaf(unit, id, false)
}

pub(crate) fn consumes_segment(unit: &crate::VirUnit, id: crate::VirFunctionId) -> bool {
    consuming_leaf(unit, id, true)
}

fn consuming_leaf(unit: &crate::VirUnit, id: crate::VirFunctionId, drain: bool) -> bool {
    use crate::{VirInstruction as I, VirType};
    let Some(f) = unit.runtime.functions.iter().find(|f| f.id == id) else {
        return false;
    };
    let mut interfaces = unit
        .specs
        .predicate_interfaces()
        .iter()
        .filter(|i| i.function == id);
    let (Some(pre), None) = (interfaces.next(), interfaces.next()) else {
        return false;
    };
    let Some(crate::PredicateBody::Inductive(body)) = unit
        .specs
        .predicates()
        .get(pre.predicate.get() as usize)
        .and_then(|p| p.representation.as_ref())
    else {
        return false;
    };
    let Some(abi) = unit.runtime.abis.function(id) else {
        return false;
    };
    let Some(segment) = crate::predicate_logic::auxiliary::induction::traversal_shape(body) else {
        return false;
    };
    if !drain && segment.before.is_some() && segment.last.is_none() {
        return false;
    }
    let result = match f.signature.results.as_slice() {
        [VirType::U64] => true,
        [VirType::Pointer { access }] if *access == segment.ty => {
            matches!(abi.signature.results(), [r] if r.result_slots() == [0]
                && matches!(r.value(), VirAbiValue::Scalar { access, .. }
                    if matches!(unit.memory.kind(access.ty), Some(VirMemoryTypeKind::Pointer { kind: VirPointerKind::Raw, .. }))))
        }
        _ => false,
    };
    if pre.ensures
        || pre.in_place
        || !result
        || f.signature
            .parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count()
            != 1
        || !valid_bindings(&unit.memory, &abi.signature, pre, body)
    {
        return false;
    }
    let (pointer, permission) = pre.bindings[0];
    if drain && !segment_cut(unit, f, pre, segment.ty) {
        return false;
    }
    let owned = abi.signature.parameters().iter().any(|b| {
        b.interface().transfer == VirInterfaceTransfer::Move
            && b.parameter_slots() == [pointer, permission]
    });
    let actions = unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == id);
    let mut opened = false;
    for a in actions {
        let crate::VirPredicateActionKind::Inductive(r) = &a.kind else {
            return false;
        };
        if a.predicate != pre.predicate
            || r.holder != pre.holder
            || !matches!(
                r.kind,
                crate::InductivePredicateActionKind::Unfold {
                    carrier: crate::InductivePredicateCarrier::Opaque { .. },
                    ..
                }
            )
        {
            return false;
        }
        opened = true;
    }
    owned
        && opened
        && f.blocks.iter().flat_map(|b| &b.instructions).all(|i| {
            (drain && matches!(i.instruction, I::PermissionDetach { .. }))
                || matches!(
                    i.instruction,
                    I::Constant { .. }
                        | I::RawAddress { .. }
                        | I::PointerCompare { .. }
                        | I::FieldAddress { .. }
                        | I::Load { .. }
                        | I::ObjectDrop { .. }
                        | I::Free { .. }
                )
        })
}

/// The entry is the induction hypothesis, not an arbitrary loop invariant.
/// No extra scalar parameters, aliasing of formal coordinates, refinements,
/// frame clauses or nested cuts may be hidden in it. Other cycles are still
/// rejected by the ordinary DAG check. A detach must feed the unique jump
/// in the same block: no symbolic owner can escape into ordinary CFG joins.
fn segment_cut(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
    pre: &VirPredicateInterface,
    ty: VirMemoryAccess,
) -> bool {
    use crate::{VirInstruction as I, VirTerminator as T, VirType};
    let (root, owner) = pre.bindings[0];
    let mut slots = std::collections::BTreeSet::from([owner]);
    if f.signature.results != [VirType::U64]
        || !pre
            .arguments
            .inputs
            .iter()
            .all(|(_, v)| matches!(v,WitnessInput::Scalar(s) if slots.insert(*s)))
        || slots.len() != f.signature.parameters.len()
        || unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
        || unit
            .specs
            .helper_applications
            .iter()
            .any(|a| a.function == f.id.get())
    {
        return false;
    }
    let Some(contract) = unit.specs.contract(f.contract) else {
        return false;
    };
    let [clause] = contract.clauses.as_slice() else {
        return false;
    };
    let Some(clause) = unit.specs.clause(*clause) else {
        return false;
    };
    let crate::VirSpecClauseKind::Resource(resource) = &clause.kind else {
        return false;
    };
    let Some(layout) = unit.memory.layout(ty.layout) else {
        return false;
    };
    if !matches!(
        clause.origin,
        crate::VirSpecClauseOrigin::InferredType { .. }
    ) || resource.size_bytes != layout.size_bytes
        || resource.alignment != layout.alignment
        || resource.liveness != crate::VirContractLiveness::Live
        || resource.ownership != crate::VirContractOwnership::Owned
        || resource.initialization != crate::VirContractInitialization::Unknown
        || !matches!(resource.pointers.as_slice(),[p] if p.binder.get()==root && p.offset_lower==0 && p.offset_upper==0 && p.alignment==layout.alignment)
        || !matches!(resource.permissions.as_slice(),[p] if p.binder.get()==owner && p.start_byte==0 && p.end_byte==layout.size_bytes && p.access==crate::VirContractAccess::Write && p.free==crate::VirContractFree::Yes)
    {
        return false;
    }
    let mut cuts = 0;
    for block in &f.blocks {
        let cut = matches!(&block.terminator.terminator,T::Jump{target} if target.block==f.entry);
        let count = block
            .instructions
            .iter()
            .filter(|op| matches!(op.instruction, I::PermissionDetach { .. }))
            .count();
        if count != usize::from(cut) {
            return false;
        }
        cuts += count;
    }
    cuts == 1
}

pub(crate) fn valid_bindings(
    memory: &VirMemorySchema,
    abi: &VirAbiSignature,
    interface: &VirPredicateInterface,
    definition: &InductiveDefinition<VirMemoryAccess>,
) -> bool {
    let Ok((root_index, root_access)) = definition.opaque_root(
        &crate::vir::inductive_schema::Schema(memory),
        &mut crate::predicate_logic::LogicBudget::default(),
    ) else {
        return false;
    };
    let [(pointer, permission)] = interface.bindings.as_slice() else {
        return false;
    };
    if (interface.in_place && !interface.ensures)
        || interface.fields != [Vec::<crate::VirFieldId>::new()]
        || !interface.arguments.values.is_empty()
        || !interface.arguments.arguments.is_empty()
        || interface.arguments.inputs.len() != definition.parameters.len()
    {
        return false;
    }
    interface
        .arguments
        .inputs
        .iter()
        .zip(&definition.parameters)
        .enumerate()
        .all(|(index, ((ty, input), parameter))| {
            let root = index == root_index as usize;
            let (slot, result) = match input {
                WitnessInput::Scalar(slot) if !(root && interface.ensures && !interface.in_place) => (*slot, false),
                WitnessInput::Result(slot) if root && interface.ensures && !interface.in_place => (*slot, true),
                _ => return false,
            };
            *ty == parameter.ty
                && (if result {
                    abi.results()
                } else {
                    abi.parameters()
                })
                .iter()
                .any(|binding| {
                    let slots = if result {
                        binding.result_slots()
                    } else {
                        binding.parameter_slots()
                    };
                    if root {
                        let borrowed = binding.interface().transfer == VirInterfaceTransfer::BorrowMutable
                            && matches!(binding.value(), VirAbiValue::Pointer { access, pointee }
                                if *pointee == root_access && matches!(memory.kind(access.ty),
                                    Some(VirMemoryTypeKind::Pointer {kind:VirPointerKind::Reference, mutability: crate::VirMutability::Mutable, ..})));
                        if interface.in_place {
                            return slot == *pointer && borrowed
                                && binding.parameter_slots().first() == Some(pointer)
                                && binding.result_slots() == [*permission];
                        }
                        return slot == *pointer && slots == [*pointer, *permission]
                            && ((!interface.ensures && borrowed)
                                || (binding.interface().transfer == VirInterfaceTransfer::Move
                                    && matches!(binding.value(), VirAbiValue::Pointer { access, pointee }
                                        if *pointee == root_access && matches!(memory.kind(access.ty),
                                            Some(VirMemoryTypeKind::Pointer {kind:VirPointerKind::Own,..})))));
                    }
                    if slots != [slot] {
                        return false;
                    }
                    match (ty, binding.value()) {
                        (
                            LogicType::Address(expected),
                            VirAbiValue::Scalar {
                                access,
                                ty: crate::VirType::Pointer { access: pointee },
                            },
                        ) => {
                            expected == pointee
                                && matches!(
                                    memory.kind(access.ty),
                                    Some(VirMemoryTypeKind::Pointer {
                                        kind: VirPointerKind::Raw,
                                        ..
                                    })
                                )
                        }
                        (_, VirAbiValue::Scalar { access, .. }) => matches!(
                            (ty, memory.kind(access.ty)),
                            (
                                LogicType::U64,
                                Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
                            ) | (
                                LogicType::Usize,
                                Some(VirMemoryTypeKind::Integer(VirIntegerType::Usize))
                            ) | (LogicType::Bool, Some(VirMemoryTypeKind::Bool))
                        ),
                        _ => false,
                    }
                })
        })
}

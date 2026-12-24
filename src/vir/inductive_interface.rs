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

/// A closed construction returning one owner. No pointer argument can
/// supply an external suffix. This selects a proof obligation, not a proof.
pub(crate) fn segment_factory(
    unit: &crate::VirUnit,
    f: &crate::VirFunction,
) -> Option<crate::VirPredicateId> {
    use crate::{VirInstruction as I, VirType};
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
    let segment = crate::predicate_logic::auxiliary::induction::traversal_shape(body)?;
    (segment.ty == *access && segment.root == 0 && segment.end == 1 && segment.last.is_none())
        .then_some(predicate)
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
        || !extraction_abi(unit, f, *access)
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
    use crate::{VirAbiValue, VirInstruction as I, VirInterfaceTransfer, VirType as V};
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
        || !extraction_abi(unit, f, *access)
    {
        return None;
    }
    let abi = &unit.runtime.abis.function(f.id)?.signature;
    let ([a, b], [out]) = (abi.parameters(), abi.results()) else {
        return None;
    };
    if a.value() != b.value()
        || a.value() != out.value()
        || a.parameter_slots() != [0, 1]
        || b.parameter_slots() != [2, 3]
        || out.result_slots() != [0, 1]
        || [
            a.interface().transfer,
            b.interface().transfer,
            out.interface().transfer,
        ] != [VirInterfaceTransfer::Move; 3]
        || !matches!(a.value(),VirAbiValue::Pointer{access:ty,pointee} if pointee==access && matches!(unit.memory.kind(ty.ty),Some(crate::VirMemoryTypeKind::Pointer{kind:crate::VirPointerKind::Own,..})))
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

// Only inferred whole-owner clauses, one per owner slot. They do not
// describe the attachment chain or the disposition of either input.
fn extraction_abi(unit: &crate::VirUnit, f: &crate::VirFunction, node: VirMemoryAccess) -> bool {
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
    match (f.signature.parameters.len(), contract.clauses.as_slice()) {
        (3, [input, output]) => {
            check(*input, Position::Requires, 0, 1) && check(*output, Position::Ensures, 3, 4)
        }
        (4, [root, member, output]) => {
            check(*root, Position::Requires, 0, 1)
                && check(*member, Position::Requires, 2, 3)
                && check(*output, Position::Ensures, 4, 5)
        }
        _ => false,
    }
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
    let Ok(shape) = definition.validate(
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
            let root = index == shape.root as usize;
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
                                if *pointee == shape.pointee && matches!(memory.kind(access.ty),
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
                                        if *pointee == shape.pointee && matches!(memory.kind(access.ty),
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

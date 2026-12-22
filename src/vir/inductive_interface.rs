//! Independent typed ABI checks, without resource assumptions or summaries.
use crate::predicate_logic::{LogicType, WitnessInput, inductive::InductiveDefinition};
use crate::{
    VirAbiSignature, VirAbiValue, VirIntegerType, VirInterfaceTransfer, VirMemoryAccess,
    VirMemorySchema, VirMemoryTypeKind, VirPointerKind, VirPredicateInterface,
};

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
    let Some(segment) = crate::predicate_logic::auxiliary::induction::segment_shape(body) else {
        return false;
    };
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

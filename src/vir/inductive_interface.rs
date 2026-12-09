//! Independent typed ABI checks, without resource assumptions or summaries.
use crate::predicate_logic::{LogicType, WitnessInput, inductive::InductiveDefinition};
use crate::{
    VirAbiSignature, VirAbiValue, VirIntegerType, VirInterfaceTransfer, VirMemoryAccess,
    VirMemorySchema, VirMemoryTypeKind, VirPointerKind, VirPredicateInterface,
};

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

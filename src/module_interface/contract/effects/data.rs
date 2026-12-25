//! A live receiver alone neither initializes an indirect result nor restores
//! readable contents of a transparent mutable input. Check every real exit.
use super::*;
use crate::verifier::summary::{
    FunctionSummary, ResourcePostState, ResourceStorage, ReturnWorld, SummaryAuthority,
    SummaryMovePath, SummaryValue, ValueCoordinate, ValueEpoch,
};
use crate::{
    AccessPermission, ByteRange, FreeCapability, InitializationClass, LivenessState,
    OwnershipState, PermissionAvailability, VirAbiSignature, VirInterfaceTransfer,
};

#[cfg(test)]
mod tests;

// An indirect result returns its backing permission, not permission to the
// receiver. Match both the input resource and its *own* post ABI coordinate.
fn restored(
    world: &ReturnWorld,
    input: usize,
    output: u32,
    authority: SummaryAuthority,
) -> Option<&ResourcePostState> {
    let name = ResourceName::Input {
        parameter: input,
        payload_offsets: vec![],
    };
    let mut entries = world.resources.iter().filter(|r| r.name == name);
    let r = entries.next()?;
    if entries.next().is_some()
        || r.storage != ResourceStorage::Input
        || r.liveness != LivenessState::Live
        || r.ownership != OwnershipState::Unowned
        || r.size == 0
    {
        return None;
    }
    let mut found = false;
    for value in &world.values {
        let at_output = value.coordinate.epoch == ValueEpoch::Post
            && value.coordinate.coordinate == ValueCoordinate::Result(output as usize);
        let SummaryValue::Permission(q) = &value.value else {
            if at_output {
                return None;
            }
            continue;
        };
        if !matches!(&q.resource, Knowledge::Known(id) if *id==name) {
            if at_output {
                return None;
            }
            continue;
        }
        if found
            || !at_output
            || q.authority != authority
            || q.range != SummaryRange::Exact(ByteRange::new(0, r.size).ok()?)
            || q.access != AccessPermission::Write
            || q.free != FreeCapability::No
            || q.availability != PermissionAvailability::Available
        {
            return None;
        }
        found = true;
    }
    found.then_some(r)
}

pub(super) fn disposition(
    module: &InterfaceModule,
    signature: &InterfaceFunction,
    abi: &VirAbiSignature,
    body: &FunctionSummary,
) -> Option<SealedExit> {
    let InterfaceType::Reference {
        pointee,
        mutability: crate::HirMutability::Mutable,
    } = signature.parameters.first()?
    else {
        return None;
    };
    let receiver = abi.parameters().first()?;
    let [loan] = receiver.result_slots() else {
        return None;
    };
    if receiver.parameter_slots() != [0, 1]
        || receiver.interface().transfer != VirInterfaceTransfer::BorrowMutable
    {
        return None;
    }
    let (key, buffer) = if let InterfaceType::Nominal(key) = &signature.result {
        let [result] = abi.results() else { return None };
        let [pointer, permission] = result.parameter_slots() else {
            return None;
        };
        let [output] = result.result_slots() else {
            return None;
        };
        if !result.value().is_indirect_aggregate()
            || result.interface().transfer != VirInterfaceTransfer::Copy
            || *pointer < 2
            || pointer.checked_add(1)? != *permission
            || loan == output
        {
            return None;
        }
        (key, Some((*pointer as usize, *output)))
    } else {
        let InterfaceType::Nominal(key) = &**pointee else {
            return None;
        };
        (key, None)
    };
    let record = module.types.iter().find(|t| &t.identity == key)?;
    if record.capabilities.value != crate::ValueCapability::Copy
        || record.capabilities.drop != crate::DropCapability::TrivialDrop
        || (buffer.is_none() && record.capabilities.contains_resource)
    {
        return None;
    }
    let range = ByteRange::new(0, record.layout.size_bytes).ok()?;
    let Knowledge::Known(alts) = &body.normal_returns else {
        return None;
    };
    if alts.is_empty() || alts.iter().any(|a| a.worlds.is_empty()) {
        return None;
    }
    for world in alts.iter().flat_map(|a| &a.worlds) {
        // Opaque storage can be partially initialized. Only the transparent
        // record, not the hidden receiver behind its predicate, is read back.
        let input = restored(world, 0, *loan, SummaryAuthority::InputLoan(1))?;
        let r = match buffer {
            Some((slot, output)) => restored(world, slot, output, SummaryAuthority::Owner)?,
            None => input,
        };
        if r.size != range.length()
            || r.alignment != record.layout.alignment
            || !r.object_precise
            || r.initialization.classify(range) != InitializationClass::Initialized
            || !r.validity.contains(range)
            || !r.variants.is_empty()
            || r.payloads.iter().any(|p| p.state != SummaryMovePath::Moved)
        {
            return None;
        }
    }
    Some(if buffer.is_some() {
        SealedExit::InitializedResult
    } else {
        SealedExit::InitializedInput
    })
}

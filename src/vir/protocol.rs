//! Specification-only resource roles. Resolve again from the canonical ABI;
//! neither raw positions nor a user-supplied pointer representation suffice.
use super::*;
use crate::predicate_logic::protocol::{Carrier, Protocol};
pub type Declaration = Protocol<VirMemoryAccess, VirFieldId, VirFunctionId, VirOriginId>;

fn valid(unit: &VirUnit, p: &Declaration) -> Option<()> {
    let rt = &unit.runtime;
    let field = unit.memory.field(p.field)?;
    let source = unit.source_map.source_span_for_origin(p.origin)?.source;
    let provider = p.operations.iter().any(|o| o.function == rt.entry);
    let public = p.has_factory();
    if public && !p.complete()
        || provider && !public
        || public
            && !provider
            && unit
                .source_map
                .source_span(VirLocation::FunctionEntry { function: rt.entry })?
                .source
                == source
        || unit.source_map.sources().len() != 1 + usize::from(public && !provider)
    {
        return None;
    }
    let span = |id| match unit.source_map.origin(id)?.kind {
        VirOriginKind::User { source: s, span } if s == source && span.start() < span.end() => {
            Some(span)
        }
        _ => None,
    };
    let range = span(p.origin)?;
    if !p.well_formed()
        || p.operations.len() + usize::from(!provider) != rt.functions.len()
        || field.owner != p.owner.ty
        || unit.memory.access(field.owner) != Some(p.owner)
        || !matches!(
            unit.memory.kind(field.owner)?,
            VirMemoryTypeKind::Struct { .. }
        )
        || !matches!(
            unit.memory.kind(field.ty)?,
            VirMemoryTypeKind::Integer(VirIntegerType::U64)
        )
    {
        return None;
    }
    let carrier = |a: &VirAbiBinding| match (a.value(), a.interface().transfer) {
        (VirAbiValue::Pointer { pointee, .. }, VirInterfaceTransfer::Move)
            if *pointee == p.owner =>
        {
            Some(Carrier::Owner)
        }
        (VirAbiValue::Pointer { pointee, .. }, VirInterfaceTransfer::BorrowMutable)
            if *pointee == p.owner =>
        {
            Some(Carrier::Loan)
        }
        (
            VirAbiValue::Scalar {
                access,
                ty: VirType::U64,
            },
            VirInterfaceTransfer::Copy,
        ) if matches!(
            unit.memory.kind(access.ty),
            Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
        ) =>
        {
            Some(Carrier::Word)
        }
        (
            VirAbiValue::Scalar {
                ty: VirType::Bool, ..
            },
            VirInterfaceTransfer::Copy,
        ) => Some(Carrier::Bool),
        _ => None,
    };
    let mut previous = range.start();
    for op in &p.operations {
        let s = span(op.origin)?;
        if unit
            .source_map
            .source_span(VirLocation::FunctionEntry {
                function: op.function,
            })?
            .source
            != source
        {
            return None;
        }
        if s.start() <= previous || s.end() >= range.end() {
            return None;
        }
        previous = s.end();
        let abi = &rt.abis.function(op.function)?.signature;
        let [result] = abi.results() else { return None };
        let params = abi
            .parameters()
            .iter()
            .map(carrier)
            .collect::<Option<Vec<_>>>()?;
        if !op.typed(&params, carrier(result)?) {
            return None;
        }
    }
    Some(())
}
pub(super) fn validate(unit: &VirUnit) -> bool {
    unit.specs
        .protocol
        .as_ref()
        .is_none_or(|p| valid(unit, p).is_some())
}

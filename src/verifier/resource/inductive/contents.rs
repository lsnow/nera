//! Complete, bounded field snapshots for restoration. These observations name
//! existing initialized values; they do not assume predicate pure constraints.
use super::*;

/// The first writable profile covers flat scalar/raw records. Other supported
/// node layouts retain the existing read-only opening. Never grant writes after
/// a partial snapshot, a capacity loss or an exhausted verification budget.
pub(super) fn capture(
    allocation: &mut AbstractAllocation,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    id: AbstractAllocationId,
    epoch: u64,
    budget: &mut LogicBudget,
) -> Result<bool, InductiveCheckError> {
    use crate::{VirIntegerType as I, VirMemoryTypeKind as K, VirPointerKind};
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidDefinition);
    let Some(K::Struct { fields }) = memory.kind(access.ty) else {
        return Ok(false);
    };
    // Both content domains already have a 64-entry bound. Preflight all leaves
    // before changing anything so larger/nested read-only nodes do not regress.
    if fields.len() > 64 {
        return Ok(false);
    }
    let layout = memory.layout(access.layout).ok_or_else(invalid)?;
    let mut cells = Vec::new();
    for field_id in fields {
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        let field = memory.field(*field_id).ok_or_else(invalid)?;
        let ty = memory.ty(field.ty).ok_or_else(invalid)?;
        let unknown = match ty.kind {
            K::Bool => Some(AbstractValue::Bool(AbstractBool::Unknown)),
            K::Integer(I::U64 | I::Usize) => Some(AbstractValue::U64(U64Interval::unknown())),
            K::Pointer {
                kind: VirPointerKind::Raw,
                ..
            } => None,
            _ => return Ok(false),
        };
        let offset = layout
            .fields
            .iter()
            .find(|l| l.field == *field_id)
            .ok_or_else(invalid)?
            .offset_bytes;
        let size = memory.layout(ty.layout).ok_or_else(invalid)?.size_bytes;
        let bytes = ByteRange::from_start_and_length(offset, size).map_err(|_| invalid())?;
        cells.push((bytes, VirMemoryAccess::new(ty.id, ty.layout), unknown));
    }
    let mut captured = allocation.clone();
    for (bytes, access, unknown) in cells {
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        let captured_identity = if let Some(unknown) = unknown {
            if captured.scalar_content(bytes, access).is_none() {
                captured.record_scalar_content(bytes, access, unknown);
            }
            captured.seed_cell_snapshot(ScalarCellSnapshot {
                epoch,
                allocation: id,
                bytes,
                access,
            })
        } else {
            captured.seed_address_snapshot(epoch, id, bytes, access)
        };
        if !captured_identity {
            return Err(InductiveCheckError::Resource(PredicateError::Budget));
        }
    }
    *allocation = captured;
    Ok(true)
}

/// Only a complete field snapshot permits normalization of the write revision.
/// Every value identity, initialization/validity bit and resource fact must
/// still match. Counter overflow is a loss of evidence, never restoration.
pub(super) fn restored(
    actual: &AbstractAllocation,
    snapshot: &AbstractAllocation,
    writable: bool,
) -> bool {
    if !writable {
        return actual == snapshot;
    }
    if !matches!((actual.initialization_revision,snapshot.initialization_revision),
        (Some(now),Some(before)) if now >= before)
    {
        return false;
    }
    let mut normalized = actual.clone();
    normalized.initialization_revision = snapshot.initialization_revision;
    normalized == *snapshot
}

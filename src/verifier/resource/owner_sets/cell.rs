//! A nominal, direct raw link back to the same element type. Neither an
//! offset alone nor a same-sized field of another type identifies a link.
use super::*;
use crate::VirFieldId;

impl ResourceState {
    /// Resolve an observed raw cell against its nominal layout. Offset or
    /// size alone cannot identify the field, or establish an owner.
    pub(in crate::verifier::resource) fn link_cell(
        &self,
        memory: &VirMemorySchema,
        id: Id,
        element: VirMemoryAccess,
        access: VirMemoryAccess,
        range: ByteRange,
    ) -> Option<(VirFieldId, Address)> {
        let field = memory
            .layout(element.layout)?
            .fields
            .iter()
            .find(|f| f.offset_bytes == range.start())?
            .field;
        let cell = Cell::resolve(memory, element, field)?;
        if cell.access != access || cell.range != range {
            return None;
        }
        Some((field, cell.contents(self, id)?))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Cell {
    pub field: VirFieldId,
    pub access: VirMemoryAccess,
    pub range: ByteRange,
}
impl Cell {
    /// Account for every potential link. No opaque aggregates, unexamined
    /// pointer kinds, or fields of an unrelated nominal type.
    pub fn all(
        memory: &VirMemorySchema,
        element: VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Result<BTreeMap<u64, Self>, E> {
        let Some(VirMemoryTypeKind::Struct { fields }) = memory.kind(element.ty) else {
            return Err(E::Unsupported);
        };
        charge(budget, fields.len())?;
        let mut cells = BTreeMap::new();
        for &field in fields {
            let ty = memory.field(field).ok_or(E::Unsupported)?.ty;
            if matches!(
                memory.kind(ty),
                Some(VirMemoryTypeKind::Integer(_) | VirMemoryTypeKind::Bool)
            ) {
                continue;
            }
            let cell = Self::resolve(memory, element, field).ok_or(E::Unsupported)?;
            if cells.insert(cell.range.start(), cell).is_some() {
                return Err(E::Unsupported);
            }
        }
        let mut end = 0;
        for cell in cells.values() {
            if cell.range.start() < end {
                return Err(E::Unsupported);
            }
            end = cell.range.end();
        }
        if cells.is_empty() {
            return Err(E::Unsupported);
        }
        Ok(cells)
    }
    pub fn resolve(
        memory: &VirMemorySchema,
        element: VirMemoryAccess,
        field: VirFieldId,
    ) -> Option<Self> {
        let decl = memory.field(field)?;
        let access = memory.access(decl.ty)?;
        let offset = memory
            .layout(element.layout)?
            .fields
            .iter()
            .find(|f| f.field == field)?
            .offset_bytes;
        let range = ByteRange::from_start_and_length(
            offset,
            memory.object_shape(access).ok()?.size_bytes(),
        )
        .ok()?;
        let VirMemoryTypeKind::Pointer {
            kind: VirPointerKind::Raw,
            pointee,
            ..
        } = memory.kind(decl.ty)?
        else {
            return None;
        };
        (decl.owner == element.ty && *pointee == element.ty).then_some(Self {
            field,
            access,
            range,
        })
    }
    pub fn contents(self, state: &ResourceState, id: Id) -> Option<Address> {
        address(
            state
                .allocation(id)?
                .address_content(self.range, self.access)?,
        )
    }
}

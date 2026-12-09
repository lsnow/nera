//! Canonical VIR schema queries shared by declaration and resource adapters.
use crate::predicate_logic::{LogicType, inductive::*};
use crate::{
    VirIntegerType, VirMemoryAccess, VirMemorySchema, VirMemoryTypeKind as K, VirPointerKind,
};

pub(crate) struct Schema<'a>(pub(crate) &'a VirMemorySchema);
impl Schema<'_> {
    fn access(&self, ty: crate::VirTypeId) -> Option<VirMemoryAccess> {
        let t = self.0.types.get(ty.index())?;
        (t.id == ty).then_some(VirMemoryAccess::new(ty, t.layout))
    }
}
impl InductiveSchema<VirMemoryAccess> for Schema<'_> {
    fn address_type_valid(&self, access: VirMemoryAccess) -> bool {
        self.access(access.ty) == Some(access) && self.0.layout(access.layout).is_some()
    }
    fn node_supported(&self, root: VirMemoryAccess) -> bool {
        if !self.address_type_valid(root)
            || self
                .0
                .layout(root.layout)
                .is_none_or(|l| l.size_bytes == 0 || l.size_bytes > 4096)
        {
            return false;
        }
        let mut pending = vec![(root.ty, 0)];
        let mut steps = 0;
        while let Some((ty, depth)) = pending.pop() {
            steps += 1;
            if steps > 4096 || depth > 16 {
                return false;
            }
            match self.0.kind(ty) {
                Some(
                    K::Unit
                    | K::Bool
                    | K::Integer(_)
                    | K::Pointer {
                        kind: VirPointerKind::Raw,
                        ..
                    },
                ) => {}
                Some(K::Struct { fields }) => {
                    for id in fields {
                        let Some(field) = self.0.field(*id) else {
                            return false;
                        };
                        pending.push((field.ty, depth + 1));
                    }
                }
                Some(K::Tuple(elements)) => {
                    pending.extend(elements.iter().map(|ty| (*ty, depth + 1)))
                }
                Some(K::Array { element, .. }) => pending.push((*element, depth + 1)),
                _ => return false,
            }
        }
        true
    }
    fn raw_field(&self, root: VirMemoryAccess, index: u32) -> Option<VirMemoryAccess> {
        if !self.address_type_valid(root) {
            return None;
        }
        let K::Struct { fields } = self.0.kind(root.ty)? else {
            return None;
        };
        let field = self.0.field(*fields.get(index as usize)?)?;
        let K::Pointer {
            pointee,
            kind: VirPointerKind::Raw,
            ..
        } = self.0.kind(field.ty)?
        else {
            return None;
        };
        self.access(*pointee)
    }
    fn scalar_field(
        &self,
        root: VirMemoryAccess,
        offset: u64,
        access: VirMemoryAccess,
    ) -> Option<LogicType<VirMemoryAccess>> {
        if !self.address_type_valid(root) || !self.address_type_valid(access) {
            return None;
        }
        let K::Struct { fields } = self.0.kind(root.ty)? else {
            return None;
        };
        let layout = self.0.layout(root.layout)?;
        fields.iter().filter_map(|id| self.0.field(*id)).find(|f| {
            f.ty == access.ty
                && layout
                    .fields
                    .iter()
                    .any(|l| l.field == f.id && l.offset_bytes == offset)
        })?;
        match self.0.kind(access.ty)? {
            K::Bool => Some(LogicType::Bool),
            K::Integer(VirIntegerType::U64) => Some(LogicType::U64),
            K::Integer(VirIntegerType::Usize) => Some(LogicType::Usize),
            _ => None,
        }
    }
}

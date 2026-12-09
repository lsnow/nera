//! Independent read-only HIR table adapter. Source elaboration success is not
//! evidence: definitions supplied through from_tables are checked here again.
use super::*;
use crate::predicate_logic::{LogicBudget, LogicType, inductive::*};

pub(super) fn validate(
    program: &HirProgram,
    module: HirModuleId,
    body: &InductiveDefinition<HirTypeId>,
) -> bool {
    body.validate(&Schema { program, module }, &mut LogicBudget::default())
        .is_ok()
}
struct Schema<'a> {
    program: &'a HirProgram,
    module: HirModuleId,
}
impl InductiveSchema<HirTypeId> for Schema<'_> {
    fn address_type_valid(&self, ty: HirTypeId) -> bool {
        self.program
            .type_definition(ty)
            .is_some_and(|t| t.generic_parameters.is_empty())
            && self.program.layout_of(ty).is_some()
    }
    fn node_supported(&self, root: HirTypeId) -> bool {
        let p = self.program;
        if p.layout_of(root)
            .is_none_or(|l| l.size_bytes == 0 || l.size_bytes > 4096)
        {
            return false;
        }
        let mut pending = vec![(root, 0)];
        let mut steps = 0;
        while let Some((ty, depth)) = pending.pop() {
            steps += 1;
            if steps > 4096 || depth > 16 {
                return false;
            }
            let Some(t) = p.type_definition(ty) else {
                return false;
            };
            if t.opaque.is_some_and(|m| m != self.module) {
                return false;
            }
            match &t.kind {
                HirTypeKind::Unit
                | HirTypeKind::Bool
                | HirTypeKind::Integer(_)
                | HirTypeKind::RawPointer { .. } => {}
                HirTypeKind::Struct { fields } => {
                    for id in fields {
                        let Some(field) = p.field(*id) else {
                            return false;
                        };
                        pending.push((field.ty, depth + 1));
                    }
                }
                HirTypeKind::Tuple(elements) => {
                    pending.extend(elements.iter().map(|ty| (*ty, depth + 1)))
                }
                HirTypeKind::Array { element, .. } => pending.push((*element, depth + 1)),
                _ => return false,
            }
        }
        true
    }
    fn raw_field(&self, ty: HirTypeId, index: u32) -> Option<HirTypeId> {
        let p = self.program;
        let HirTypeKind::Struct { fields } = p.type_kind(ty)? else {
            return None;
        };
        let field = p.field(*fields.get(index as usize)?)?;
        let HirTypeKind::RawPointer { pointee, .. } = p.type_kind(field.ty)? else {
            return None;
        };
        Some(*pointee)
    }
    fn scalar_field(
        &self,
        ty: HirTypeId,
        offset: u64,
        access: HirTypeId,
    ) -> Option<LogicType<HirTypeId>> {
        let p = self.program;
        let HirTypeKind::Struct { fields } = p.type_kind(ty)? else {
            return None;
        };
        let layout = p.layout_of(ty)?;
        fields.iter().filter_map(|id| p.field(*id)).find(|field| {
            field.ty == access
                && layout
                    .fields
                    .iter()
                    .any(|f| f.field == field.id && f.offset_bytes == offset)
        })?;
        match p.type_kind(access)? {
            HirTypeKind::Bool => Some(LogicType::Bool),
            HirTypeKind::Integer(HirIntegerType::U64) => Some(LogicType::U64),
            HirTypeKind::Integer(HirIntegerType::Usize) => Some(LogicType::Usize),
            _ => None,
        }
    }
}

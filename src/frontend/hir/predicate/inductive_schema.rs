//! Independent read-only HIR table adapter. Source elaboration success is not
//! evidence: definitions supplied through from_tables are checked here again.
use super::*;
use crate::predicate_logic::{LogicBudget, LogicType, inductive::*};

pub(super) fn validate(
    program: &HirProgram,
    module: HirModuleId,
    body: &InductiveDefinition<HirTypeId>,
) -> bool {
    let schema = Schema { program, module };
    if body.step.children.len() <= 1 {
        return body.validate(&schema, &mut LogicBudget::default()).is_ok();
    }
    program.predicates().len() == 1
        && program.functions().iter().all(|f| {
            let entry = f.id == program.entry_function_id();
            if f.module != module {
                return entry
                    && f.signature.parameters.is_empty()
                    && matches!(
                        program.type_kind(f.signature.return_type),
                        Some(HirTypeKind::Integer(HirIntegerType::U64))
                    )
                    && program.contract(f.contract).is_some_and(|c| c.is_implicit)
                    && !program
                        .specs()
                        .predicate_actions
                        .iter()
                        .any(|a| a.function == f.id);
            }
            if !f.signature.parameters.is_empty() {
                let interfaces = program
                    .specs()
                    .predicate_interfaces
                    .iter()
                    .filter(|i| i.function == f.id)
                    .collect::<Vec<_>>();
                f.id != program.entry_function_id()
                    && match program.type_kind(f.signature.return_type) {
                        Some(HirTypeKind::Own { .. }) => {
                            interfaces.len() == 2
                                && interfaces.iter().all(|i| !i.in_place)
                                && interfaces[0].ensures != interfaces[1].ensures
                        }
                        Some(HirTypeKind::Struct { fields }) => {
                            let [a, b] = f.signature.parameters.as_slice() else {
                                return false;
                            };
                            a == b
                                && matches!(program.type_kind(*a), Some(HirTypeKind::Own { .. }))
                                && interfaces.is_empty()
                                && f.visibility == crate::HirVisibility::Public
                                && fields.len() == 2
                                && fields.iter().all(|id| {
                                    program.field(*id).is_some_and(|field| field.ty == *a)
                                })
                                && program.contract(f.contract).is_some_and(|c| c.is_implicit)
                        }
                        Some(HirTypeKind::Integer(HirIntegerType::U64)) => {
                            let [id] = f.signature.parameters.as_slice() else {
                                return false;
                            };
                            interfaces.is_empty()
                                && matches!(program.type_kind(*id), Some(HirTypeKind::Own { .. }))
                                && program.contract(f.contract).is_some_and(|c| c.is_implicit)
                        }
                        _ => false,
                    }
                    && !program
                        .specs()
                        .predicate_actions
                        .iter()
                        .any(|a| a.function == f.id)
            } else if let Some(HirTypeKind::Struct { fields }) =
                program.type_kind(f.signature.return_type)
            {
                let [left, right] = fields.as_slice() else {
                    return false;
                };
                let (Some(a), Some(b)) = (program.field(*left), program.field(*right)) else {
                    return false;
                };
                f.visibility == crate::HirVisibility::Public
                    && a.ty == b.ty
                    && matches!(program.type_kind(a.ty), Some(HirTypeKind::Own { .. }))
                    && program.contract(f.contract).is_some_and(|c| c.is_implicit)
            } else if entry
                && !matches!(
                    program.type_kind(f.signature.return_type),
                    Some(HirTypeKind::Own { .. })
                )
            {
                matches!(
                    program.type_kind(f.signature.return_type),
                    Some(HirTypeKind::Integer(HirIntegerType::U64))
                )
            } else {
                matches!(
                    program.type_kind(f.signature.return_type),
                    Some(HirTypeKind::Own { .. } | HirTypeKind::RawPointer { .. })
                )
            }
        })
        && program.specs().predicate_interfaces.iter().all(|i| {
            program
                .function_by_id(i.function)
                .is_some_and(|f| !f.signature.parameters.is_empty())
        })
        && program.specs().helpers.is_empty()
        && !program.specs().predicate_actions.is_empty()
        && body
            .parameters
            .iter()
            .all(|p| matches!(p.ty, LogicType::Address(_)))
        && body
            .validate_positions(&schema, &mut LogicBudget::default(), false)
            .is_ok()
}
pub(super) struct Schema<'a> {
    pub(super) program: &'a HirProgram,
    pub(super) module: HirModuleId,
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

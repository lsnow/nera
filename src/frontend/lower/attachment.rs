//! Whole-owner transport. A concrete local detach binds the original slot
//! token to a fresh local. Opaque inputs still require a consuming tail jump.
use super::*;

pub(super) fn private_transport(hir: &HirProgram) -> bool {
    hir.predicates().is_empty()
        && hir.contracts().iter().all(|c| c.is_implicit)
        && hir
            .functions()
            .iter()
            .all(|f| f.visibility == crate::HirVisibility::Private)
}

impl Lowerer<'_> {
    pub(super) fn lower_local_detach(
        &mut self,
        parent: HirLocalId,
        pointer: HirLocalId,
        local: HirLocalId,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        let head = self.lookup_local(parent, span)?;
        let raw = self.lookup_local(pointer, span)?;
        if raw.ty != head.ty
            || raw.permission.is_some()
            || raw.loan.is_some()
            || raw.metadata.is_some()
            || self.storage_locals.contains(&local)
        {
            return Err(FrontendFailure::unsupported(
                span,
                "local detach requires a direct whole owner and an address-only coordinate",
            ));
        }
        let result = self.fresh_value(VirType::Permission, span)?;
        self.emit(
            VirInstruction::PermissionDetach {
                parent: head.permission.ok_or_else(|| invalid_hir(span))?,
                pointer: raw.value,
                result,
            },
            span,
        )?;
        let drop_flag = self.lower_generated_drop_flag(true, span)?;
        self.assign_local(
            local,
            LoweredValue {
                permission: Some(result.id),
                drop_flag: Some(drop_flag),
                ..raw
            },
            span,
        )
    }

    pub(super) fn lower_owner_tail(
        &mut self,
        suffix: &[HirStatement],
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        let unsupported = || {
            FrontendFailure::unsupported(
                suffix[0].span,
                "detach_owner must be followed by free(parent) and a direct tail call on the recovered owner",
            )
        };
        let [take, release, ret] = suffix else {
            return Err(unsupported());
        };
        let HirStatementKind::DetachOwner {
            parent,
            pointer,
            local,
        } = take.kind
        else {
            return Err(unsupported());
        };
        let HirStatementKind::Return {
            value:
                Some(HirExpression {
                    kind: HirExpressionKind::Call(call),
                    ..
                }),
        } = &ret.kind
        else {
            return Err(unsupported());
        };
        if call.callee != self.function.id
            || !matches!(release.kind,HirStatementKind::Free{pointer} if pointer==parent)
            || !self.abi_parameter_restores.is_empty()
            || call.arguments.len() != self.abi.parameters().len()
        {
            return Err(unsupported());
        }
        let raw = self.lookup_local(pointer, take.span)?;
        let head = self.lookup_local(parent, take.span)?;
        if raw.permission.is_some() || raw.loan.is_some() || raw.ty != head.ty {
            return Err(unsupported());
        }
        let result = self.fresh_value(VirType::Permission, take.span)?;
        self.emit(
            VirInstruction::PermissionDetach {
                parent: head.permission.ok_or_else(unsupported)?,
                pointer: raw.value,
                result,
            },
            take.span,
        )?;
        self.lower_statement(release, span, &[])?;
        // Only direct local reads are allowed. No reordered subexpressions,
        // hidden cleanup, result continuation or additional authority.
        let mut slots = vec![None; self.abi.physical().parameters.len()];
        let mut moved = false;
        for (arg, binding) in call.arguments.iter().zip(self.abi.parameters()) {
            let HirExpressionKind::Read { place, .. } = &arg.kind else {
                return Err(unsupported());
            };
            let HirPlaceBase::Local(id) = place.base;
            if !place.projections.is_empty() {
                return Err(unsupported());
            }
            if id == local
                && !moved
                && binding.interface().transfer == crate::VirInterfaceTransfer::Move
            {
                abi::assign_abi_slots(
                    &mut slots,
                    binding.parameter_slots(),
                    &[raw.value, result.id],
                    arg.span,
                )?;
                moved = true;
            } else {
                if !matches!(
                    self.hir.type_kind(arg.ty),
                    Some(HirTypeKind::RawPointer { .. })
                ) {
                    return Err(unsupported());
                }
                let value = self.lookup_local(id, arg.span)?;
                abi::assign_abi_slots(
                    &mut slots,
                    binding.parameter_slots(),
                    &[value.value],
                    arg.span,
                )?;
            }
        }
        if !moved {
            return Err(unsupported());
        }
        let target = crate::VirBlockTarget {
            block: self.cfg.entry(),
            arguments: slots
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(unsupported)?,
        };
        self.terminate_scope_exit(None, VirTerminator::Jump { target }, ret.span, false)
    }
}

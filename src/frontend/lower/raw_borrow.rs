//! Select a real carrier for a raw-address borrow request. This is deliberately
//! not an authority lookup: the ordinary LoanBegin consumer must prove matching
//! allocation, range, live initialized storage, availability and loan conflicts.
//! No predicate table, raw bits or pointee type can manufacture a permission.
use super::*;

impl Lowerer<'_> {
    pub(super) fn raw_borrow_candidate(
        &self,
        place: &ResolvedHirPlace<'_>,
        span: ByteSpan,
    ) -> Result<LoweredAddress, FrontendFailure> {
        if !matches!(place.projections.as_slice(), [projection]
            if matches!(projection.kind, ResolvedHirProjectionKind::Dereference { .. }))
        {
            return Err(FrontendFailure::unsupported(
                span,
                "checked raw borrowing currently requires a whole named-pointer dereference",
            ));
        }
        let HirPlaceBase::Local(raw) = place.base;
        let pointer = self.lookup_local(raw, span)?;
        if let Some(root) = self.descent_roots.get(&raw) {
            return Ok(LoweredAddress {
                pointer: pointer.value,
                permission: self
                    .lookup_local(*root, span)?
                    .permission
                    .ok_or_else(|| invalid_hir(span))?,
                metadata: None,
                ty: place.ty,
            });
        }
        let body = self.function.body().ok_or_else(|| invalid_hir(span))?;
        let mut candidates = body.locals.iter().filter_map(|local| {
            if !self.active_scopes.contains(&local.scope) {
                return None;
            }
            let Some(HirTypeKind::Own { pointee }) = self.hir.type_kind(local.ty) else {
                return None;
            };
            if *pointee != place.ty {
                return None;
            }
            self.environment.optional(local.id)?.permission
        });
        // Do not guess between distinct carriers. The bounded profile has one
        // matching owner in scope; general selection is a separate interface.
        let permission = candidates.next().filter(|_| candidates.next().is_none())
            .ok_or_else(|| FrontendFailure::unsupported(span,
                "checked raw borrowing requires one unambiguous existing Own carrier of the pointee type"))?;
        Ok(LoweredAddress {
            pointer: pointer.value,
            permission,
            metadata: None,
            ty: place.ty,
        })
    }
}

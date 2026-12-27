//! Whole-group protocols. Only the public field names and nominal component
//! types of a returned product are projected, never their offsets or arity of
//! the underlying owner groups. All source paths are rechecked privately.
use super::*;
use crate::{HirFieldId, HirPredicateId};

type Groups = BTreeMap<HirTypeId, HirPredicateId>;
// Logical binder, then exact owner path from that binder, in predicate order.
type Paths = BTreeMap<(bool, u32, Vec<Vec<HirFieldId>>), HirTypeId>;

impl Projector<'_> {
    pub(in crate::module_interface) fn package_fields(
        &self,
        root: &HirModule,
        ty: HirTypeId,
    ) -> Option<&[HirFieldId]> {
        let definition = self.hir.type_definition(ty)?;
        let HirTypeKind::Struct { fields } = &definition.kind else {
            return None;
        };
        (definition.opaque == Some(root.id)
            && !fields.is_empty()
            && fields.iter().all(|id| {
                self.hir.field(*id).is_some_and(|f| {
                    matches!(self.hir.type_kind(f.ty), Some(HirTypeKind::Own { .. }))
                })
            }))
        .then_some(fields)
    }

    pub(in crate::module_interface) fn product_fields(
        &self,
        root: &HirModule,
        ty: HirTypeId,
    ) -> Option<[HirFieldId; 2]> {
        let d = self.hir.type_definition(ty)?;
        let HirTypeKind::Struct { fields } = &d.kind else {
            return None;
        };
        let pair: [HirFieldId; 2] = fields.as_slice().try_into().ok()?;
        (self.version == InterfaceArtifactVersion::PUBLIC_SUMMARY
            && d.opaque.is_none()
            && self.type_owners.get(&ty) == Some(&root.id)
            && (pair.iter().all(|id| {
                self.hir
                    .field(*id)
                    .and_then(|f| self.package_fields(root, f.ty))
                    .is_some()
            }) || self.tree_components(root, pair).is_some()))
        .then_some(pair)
    }

    pub(super) fn tree_components(
        &self,
        root: &HirModule,
        fields: [HirFieldId; 2],
    ) -> Option<(Key, [(String, Key); 2])> {
        let a = self.hir.field(fields[0])?;
        let b = self.hir.field(fields[1])?;
        let HirTypeKind::Own { pointee } = self.hir.type_kind(a.ty)? else {
            return None;
        };
        let node = self.hir.type_definition(*pointee)?;
        if a.ty != b.ty || node.opaque != Some(root.id) || a.name == b.name {
            return None;
        }
        let key = self.declaration_identity(root, node.name.as_deref()?);
        Some((
            key.clone(),
            [(a.name.clone(), key.clone()), (b.name.clone(), key)],
        ))
    }

    pub(super) fn package_contract(
        &self,
        root: &HirModule,
        f: &HirFunction,
        signature: &InterfaceFunction,
        groups: &mut Groups,
        contracts: &mut ModuleContracts,
    ) -> Result<BTreeSet<Key>> {
        let mut paths = Paths::new();
        let mut keys = BTreeSet::new();
        let params = &f.signature.parameters;
        let output = f.signature.return_type;
        let mut add = |ty, post, index, outer: Option<HirFieldId>| -> Result<Key> {
            let fields = self
                .package_fields(root, ty)
                .ok_or(invalid("expected a whole package"))?;
            let name = self
                .hir
                .type_definition(ty)
                .and_then(|d| d.name.as_deref())
                .ok_or(invalid("unnamed package"))?;
            let key = self.declaration_identity(root, name);
            keys.insert(key.clone());
            let projections = fields
                .iter()
                .map(|id| outer.into_iter().chain([*id]).collect())
                .collect();
            paths.insert((post, index, projections), ty);
            Ok(key)
        };
        let mut count = 0;
        for (i, &ty) in params.iter().enumerate() {
            if self.package_fields(root, ty).is_some() {
                let key = add(ty, false, i as u32, None)?;
                if signature.parameters[i] != InterfaceType::Nominal(key) {
                    return Err(invalid("wrong input package identity"));
                }
                count += 1;
            }
        }
        let returns = if let Some(fields) = self.product_fields(root, output) {
            let definition = self
                .hir
                .type_definition(output)
                .ok_or(invalid("missing product"))?;
            if !self.is_public_type(root, definition)? {
                return Err(invalid("private package product"));
            }
            let InterfaceType::Nominal(key) = &signature.result else {
                return Err(invalid("missing product identity"));
            };
            let mut part = |id| {
                let field = self
                    .hir
                    .field(id)
                    .ok_or(invalid("missing package component"))?;
                Ok((field.name.clone(), add(field.ty, true, 0, Some(id))?))
            };
            let pair = [part(fields[0])?, part(fields[1])?];
            if contracts
                .products
                .insert(key.clone(), pair.clone())
                .is_some_and(|old| old != pair)
            {
                return Err(invalid("inconsistent package product"));
            }
            2
        } else if self.package_fields(root, output).is_some() {
            if signature.result != InterfaceType::Nominal(add(output, true, 0, None)?) {
                return Err(invalid("wrong result package identity"));
            }
            1
        } else {
            0
        };
        if keys.is_empty() {
            return Ok(keys);
        }
        if params.len() != count
            || !matches!((count, returns), (0, 1) | (1, 0..=2) | (2, 1))
            || (returns == 0
                && !matches!(
                    signature.result,
                    InterfaceType::Integer(HirIntegerType::U64)
                ))
            || signature.calling_convention != HirCallingConvention::Nera
            || signature.borrow_result.is_some()
            || !signature.borrow_result_alternatives.is_empty()
        {
            return Err(invalid("unsupported by-value package signature"));
        }
        for usage in self
            .hir
            .specs()
            .predicate_interfaces
            .iter()
            .filter(|p| p.function == f.id)
        {
            let index = *usage.parameters.first().ok_or(invalid("empty package"))?;
            let ty = paths
                .remove(&(usage.ensures, index, usage.fields.clone()))
                .ok_or(invalid("inconsistent or partial package invariant"))?;
            let p = self
                .hir
                .predicate(usage.predicate)
                .ok_or(invalid("missing package invariant"))?;
            let Some(crate::PredicateBody::Finite(body)) = &p.representation else {
                return Err(invalid("package requires a finite invariant"));
            };
            if usage.in_place
                || usage.arguments != Default::default()
                || p.module != root.id
                || self.is_public_name(root, predicate_name(p))?
                || !body.logic.parameters.is_empty()
                || usage.parameters.iter().any(|&i| i != index)
                || groups.insert(ty, p.id).is_some_and(|prior| prior != p.id)
            {
                return Err(invalid("inconsistent or partial package invariant"));
            }
        }
        if !paths.is_empty() {
            return Err(invalid("missing whole-package invariant"));
        }
        Ok(keys)
    }
}

//! An owning segment crosses the ABI in one carrier. End and optional
//! incoming predecessor are typed null coordinates, not additional powers.
use super::*;
use crate::predicate_logic::WitnessInput;
use crate::vir::inductive_interface::{consumes_segment, segment_factory};

#[derive(Default)]
pub(super) struct Segments {
    declarations: BTreeMap<Key, crate::VirPredicateId>,
    created: BTreeSet<Key>,
    consumed: BTreeSet<Key>,
}
impl Segments {
    pub(super) fn finish(self, count: usize) -> Result<BTreeSet<Key>> {
        if self.created != self.consumed
            || self.created.len() != self.declarations.len()
            || (!self.created.is_empty() && count != 0)
        {
            return Err(invalid("incomplete segment protocol"));
        }
        Ok(self.created)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Create,
    Extract,
    Insert,
    Return,
    Consume,
}

impl Projector<'_> {
    pub(in crate::module_interface) fn segment_endpoint(
        &self,
        f: &HirFunction,
    ) -> Option<HirTypeId> {
        self.segment_input(f).map(|(_, end, _)| end)
    }

    fn segment_input(&self, f: &HirFunction) -> Option<(crate::VirPredicateId, HirTypeId, Role)> {
        if self.version != InterfaceArtifactVersion::V2 {
            return None;
        }
        let unit = self.analysis.frontend().vir()?.as_unit();
        let id = crate::VirFunctionId::new(f.id.get());
        let [owner, end, rest @ ..] = f.signature.parameters.as_slice() else {
            return None;
        };
        let HirTypeKind::Own { pointee } = self.hir.type_kind(*owner)? else {
            return None;
        };
        let HirTypeKind::RawPointer {
            pointee: target, ..
        } = self.hir.type_kind(*end)?
        else {
            return None;
        };
        if pointee != target || self.hir.type_definition(*target)?.opaque != Some(f.module) {
            return None;
        }
        let mut interfaces = unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == id);
        let pre = interfaces.clone().find(|i| !i.ensures)?;
        if pre.in_place || pre.bindings != [(0, 1)] {
            return None;
        }
        let role = if consumes_segment(unit, id) {
            Role::Consume
        } else {
            // A returning operation must keep the original owner, including
            // all frozen coordinates. The second check is on actual worlds.
            let post = interfaces.find(|i| i.ensures)?;
            if post.in_place
                || pre.predicate != post.predicate
                || post.bindings != [(0, 1)]
                || f.signature.return_type != *owner
                || !matches!(
                    post.arguments.inputs.as_slice(),
                    [
                        (_, WitnessInput::Result(0)),
                        (_, WitnessInput::Scalar(2)),
                        (_, WitnessInput::Scalar(3))
                    ]
                )
            {
                return None;
            }
            Role::Return
        };
        match (role, rest, pre.arguments.inputs.as_slice()) {
            (Role::Consume, [], [(_, WitnessInput::Scalar(0)), (_, WitnessInput::Scalar(2))]) => {}
            (
                Role::Consume,
                [prior],
                [
                    (_, WitnessInput::Scalar(0)),
                    (_, WitnessInput::Scalar(2)),
                    (_, WitnessInput::Scalar(3)),
                ],
            ) if prior == end => {}
            (
                Role::Return,
                [prior, limit],
                [
                    (_, WitnessInput::Scalar(0)),
                    (_, WitnessInput::Scalar(2)),
                    (_, WitnessInput::Scalar(3)),
                ],
            ) if prior == end
                && matches!(
                    self.hir.type_kind(*limit),
                    Some(HirTypeKind::Integer(crate::HirIntegerType::U64))
                ) => {}
            _ => return None,
        }
        Some((pre.predicate, *end, role))
    }

    pub(super) fn segment_contract(
        &self,
        root: &HirModule,
        f: &HirFunction,
        signature: &InterfaceFunction,
        roles: &mut Segments,
    ) -> Result<bool> {
        let Some(vir) = self.analysis.frontend().vir() else {
            return Ok(false);
        };
        let unit = vir.as_unit();
        let id = crate::VirFunctionId::new(f.id.get());
        let Some(body) = unit.runtime.functions.iter().find(|g| g.id == id) else {
            return Ok(false);
        };
        let (predicate, ty, role) = if let Some(p) = segment_factory(unit, body) {
            (p, &signature.result, Role::Create)
        } else if let Some(predicate) = crate::vir::inductive_interface::keyed_predicate(unit, body)
        {
            let [owner, InterfaceType::Integer(crate::HirIntegerType::U64)] =
                signature.parameters.as_slice()
            else {
                return Err(invalid("invalid extraction parameters"));
            };
            if owner != &signature.result
                || !crate::vir::inductive_interface::extraction_candidate(unit, body)
            {
                return Err(invalid("invalid conditional segment interface"));
            }
            (predicate, owner, Role::Extract)
        } else if let Some(predicate) =
            crate::vir::inductive_interface::insertion_predicate(unit, body)
        {
            let [root, item] = signature.parameters.as_slice() else {
                return Err(invalid("invalid insertion parameters"));
            };
            if root != item || root != &signature.result {
                return Err(invalid("invalid insertion result"));
            }
            (predicate, root, Role::Insert)
        } else if let Some((predicate, _, role)) = self.segment_input(f) {
            (predicate, &signature.parameters[0], role)
        } else {
            return Ok(false);
        };
        let InterfaceType::Own(t) = ty else {
            return Err(invalid("missing segment owner"));
        };
        let InterfaceType::Nominal(key) = t.as_ref() else {
            return Err(invalid("missing segment identity"));
        };
        let declaration = self
            .hir
            .predicate(crate::HirPredicateId::new(predicate.get()))
            .ok_or(invalid("missing segment predicate"))?;
        if !self.opaque.contains(key)
            || declaration.module != root.id
            || self.is_public_name(root, predicate_name(declaration))?
            || roles
                .declarations
                .insert(key.clone(), predicate)
                .is_some_and(|old| old != predicate)
        {
            return Err(invalid("inconsistent segment predicate"));
        }
        match role {
            Role::Create => {
                roles.created.insert(key.clone());
            }
            Role::Consume => {
                roles.consumed.insert(key.clone());
            }
            Role::Return | Role::Extract | Role::Insert => {}
        }
        Ok(true)
    }
}

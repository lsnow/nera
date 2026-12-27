//! An owning segment or branching package crosses the ABI in one carrier.
//! Both use typed null boundaries. Keep the nominal protocols disjoint:
//! only a segment has a tail, and only a tree drains all direct positions.
use super::*;
use crate::predicate_logic::WitnessInput;
use crate::vir::inductive_interface::{consumes_segment, segment_factory};

#[derive(Default)]
pub(super) struct Segments {
    declarations: BTreeMap<Key, crate::VirPredicateId>,
    created: BTreeSet<Key>,
    consumed: BTreeSet<Key>,
    trees: BTreeSet<Key>,
}
impl Segments {
    pub(super) fn finish(self, count: usize) -> Result<(BTreeSet<Key>, BTreeSet<Key>)> {
        if self.created != self.consumed
            || self.created.len() != self.declarations.len()
            || (!self.created.is_empty() && count != 0)
        {
            return Err(invalid("incomplete segment protocol"));
        }
        if !self.trees.is_empty() && self.trees != self.created {
            return Err(invalid("mixed recursive protocols"));
        }
        Ok((
            self.created.difference(&self.trees).cloned().collect(),
            self.trees,
        ))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Transfer,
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
        if self.version != InterfaceArtifactVersion::PUBLIC_SUMMARY {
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
        let declaration = unit
            .specs
            .predicates()
            .iter()
            .find(|d| d.id == pre.predicate)?;
        let Some(crate::PredicateBody::Inductive(definition)) = &declaration.representation else {
            return None;
        };
        let word_count = if definition.step.children.len() > 1 {
            2
        } else {
            1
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
                [prior, words @ ..],
                [
                    (_, WitnessInput::Scalar(0)),
                    (_, WitnessInput::Scalar(2)),
                    (_, WitnessInput::Scalar(3)),
                ],
            ) if prior == end
                && words.len() == word_count
                && words.iter().all(|word| {
                    matches!(
                        self.hir.type_kind(*word),
                        Some(HirTypeKind::Integer(crate::HirIntegerType::U64))
                    )
                }) => {}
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
        contracts: &mut ModuleContracts,
    ) -> Result<bool> {
        let Some(vir) = self.analysis.frontend().vir() else {
            return Ok(false);
        };
        let unit = vir.as_unit();
        let id = crate::VirFunctionId::new(f.id.get());
        let Some(body) = unit.runtime.functions.iter().find(|g| g.id == id) else {
            return Ok(false);
        };
        let paired;
        let transfer = crate::vir::inductive_interface::position_transfer(unit, body);
        let (predicate, ty, role) = if let Some(p) =
            crate::vir::inductive_interface::pair_factory(unit, body).or(transfer)
        {
            let output = f.signature.return_type;
            let fields = self
                .product_fields(root, output)
                .ok_or(invalid("invalid tree product"))?;
            let (node, parts) = self
                .tree_components(root, fields)
                .ok_or(invalid("invalid tree components"))?;
            let InterfaceType::Nominal(product) = &signature.result else {
                return Err(invalid("missing tree product identity"));
            };
            let definition = self
                .hir
                .type_definition(output)
                .ok_or(invalid("missing tree product"))?;
            paired = InterfaceType::Own(Box::new(InterfaceType::Nominal(node)));
            let inputs = if transfer.is_some() {
                vec![paired.clone(), paired.clone()]
            } else {
                vec![]
            };
            if signature.parameters != inputs
                || !self.is_public_type(root, definition)?
                || contracts
                    .products
                    .insert(product.clone(), parts.clone())
                    .is_some_and(|previous| previous != parts)
            {
                return Err(invalid("inconsistent tree product"));
            }
            (
                p,
                &paired,
                if transfer.is_some() {
                    Role::Transfer
                } else {
                    Role::Create
                },
            )
        } else if let Some(p) = segment_factory(unit, body) {
            (p, &signature.result, Role::Create)
        } else if let Some(p) = crate::vir::inductive_interface::position_drain(unit, body) {
            let [owner] = signature.parameters.as_slice() else {
                return Err(invalid("invalid branching consumer"));
            };
            (p, owner, Role::Consume)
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
        if matches!(&declaration.representation,Some(crate::PredicateBody::Inductive(b)) if b.step.children.len()>1)
        {
            roles.trees.insert(key.clone());
        }
        match role {
            Role::Create => {
                roles.created.insert(key.clone());
            }
            Role::Consume => {
                roles.consumed.insert(key.clone());
            }
            Role::Return | Role::Extract | Role::Insert | Role::Transfer => {}
        }
        Ok(true)
    }
}

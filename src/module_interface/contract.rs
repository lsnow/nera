//! Descriptive V2 contracts. No public object contains a predicate body,
//! permission, private field coordinate, or a proof of its own claims.
use super::*;
use crate::{
    BorrowAccess, BorrowProjection, HirPredicate, HirSpecContractPosition as Side,
    HirTrustPolicyKind,
};
mod clause;
mod effects;
mod package;
mod segment;
#[cfg(test)]
mod tests;
pub use clause::*;
pub use effects::{EffectTarget, ObservedEffects, SealedExit};
pub(crate) use effects::{module_effects, project as project_direct_effects};

type Key = InterfaceDeclarationIdentity;
type Result<T> = std::result::Result<T, InterfaceArtifactError>;
use InterfaceArtifactError::Inconsistent as invalid;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleContracts {
    /// Opaque by-value types with a single, private whole-group invariant.
    /// No field, representation predicate or number of allocations escapes.
    pub packages: BTreeSet<Key>,
    /// A moved owner includes every attached descendant. Its endpoint
    /// and optional incoming predecessor are typed nulls, not permissions.
    pub segments: BTreeSet<Key>,
    /// A nonempty branching package; no private position or height is public.
    pub trees: BTreeSet<Key>,
    /// Public component names and nominal obligations, without private ABI layout.
    pub products: BTreeMap<Key, [(String, Key); 2]>,
    /// Resource pointees in declaration order. Includes referenced external
    /// predicates, qualified by their defining module, not by an import alias.
    pub predicates: BTreeMap<Key, Vec<InterfaceType>>,
    pub functions: BTreeMap<Key, FunctionContract>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PredicateUse {
    pub predicate: Key,
    pub side: Side,
    pub resources: Vec<InterfaceBinder>,
}

/// A checked implementation must still bind the concrete view and its loan.
/// While the result is live the source cannot be reused incompatibly. At
/// loan end restore the original source, not a new owner or raw permission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSlice {
    pub restore_parameter: u32,
    pub access: BorrowAccess,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionContract {
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub predicates: Vec<PredicateUse>,
    /// None is unspecified. An explicit empty range is a real declaration.
    pub reads: Option<Vec<Clause>>,
    pub writes: Option<Vec<Clause>>,
    /// Replaces the private array projection, never a Whole relation.
    pub sealed_slice: Option<SealedSlice>,
    pub entry_trust: Vec<(HirTrustPolicyKind, Clause)>,
}

/// Structured imports expose no additional predicates, assumptions,
/// explicit frames or borrowed result. An empty explicit frame still counts.
pub(crate) fn plain_signature(f: &InterfaceFunction, c: &FunctionContract) -> bool {
    c.predicates.is_empty()
        && c.requires.is_empty()
        && c.ensures.is_empty()
        && c.reads.is_none()
        && c.writes.is_none()
        && c.entry_trust.is_empty()
        && c.sealed_slice.is_none()
        && f.calling_convention == crate::HirCallingConvention::Nera
        && f.borrow_result.is_none()
        && f.borrow_result_alternatives.is_empty()
}

impl Projector<'_> {
    pub(super) fn contracts(
        &mut self,
        root: &HirModule,
        module: &mut InterfaceModule,
    ) -> Result<ModuleContracts> {
        let mut result = ModuleContracts::default();
        for p in self.hir.predicates().iter().filter(|p| p.module == root.id) {
            if self.is_public_name(root, predicate_name(p))? {
                self.predicate_signature(p, &mut result)?;
            }
        }
        let mut exports = BTreeMap::new();
        for f in self.hir.functions().iter().filter(|f| f.module == root.id) {
            if self.is_public_function(root, f)? {
                exports.insert(self.declaration_identity(root, &f.name), f);
            } else if self
                .hir
                .specs()
                .trust_entries
                .iter()
                .any(|e| e.scope.function() == f.id)
            {
                return Err(invalid("private trust cannot be exported"));
            }
        }
        // Assign abstract observations in semantic function order, not HIR order.
        let mut observations = Observations::default();
        let mut private_groups = BTreeMap::new();
        let mut segments = segment::Segments::default();
        let mut other = 0;
        for signature in &mut module.functions {
            let f = exports[&signature.identity];
            let mut contract = FunctionContract {
                requires: vec![],
                ensures: vec![],
                predicates: vec![],
                reads: None,
                writes: None,
                sealed_slice: self.seal_borrow(f, signature)?,
                entry_trust: vec![],
            };
            let specs = self.hir.specs();
            for &id in &self.hir.contract(f.contract).unwrap().clauses {
                let c = &specs.clauses[id.index()];
                let crate::HirSpecClauseOwner::Contract { position, .. } = c.owner else {
                    return Err(invalid("non-contract clause"));
                };
                let clause = self.clause(f, c, &mut observations)?;
                match clause.footprint() {
                    Some(true) => contract.writes.get_or_insert_default().push(clause),
                    Some(false) => contract.reads.get_or_insert_default().push(clause),
                    None if position == Side::Requires => contract.requires.push(clause),
                    None => contract.ensures.push(clause),
                }
            }
            for entry in specs
                .trust_entries
                .iter()
                .filter(|e| e.scope.function() == f.id)
            {
                if !matches!(entry.scope, crate::HirTrustScope::FunctionEntry { .. })
                    || entry.policy != HirTrustPolicyKind::EntryPointAssumption
                {
                    return Err(invalid("unsupported trust scope"));
                }
                contract.entry_trust.push((
                    entry.policy,
                    self.clause(f, &specs.clauses[entry.clause.index()], &mut observations)?,
                ));
            }
            let segment = self.segment_contract(root, f, signature, &mut segments, &mut result)?;
            other += usize::from(!segment);
            let packages =
                if segment && self.product_fields(root, f.signature.return_type).is_some() {
                    BTreeSet::new()
                } else {
                    self.package_contract(root, f, signature, &mut private_groups, &mut result)?
                };
            if segment || !packages.is_empty() {
                if !packages.is_subset(&self.opaque)
                    || !contract.requires.is_empty()
                    || !contract.ensures.is_empty()
                    || contract.reads.is_some()
                    || contract.writes.is_some()
                    || !contract.entry_trust.is_empty()
                    || contract.sealed_slice.is_some()
                {
                    return Err(invalid("unsupported package contract"));
                }
                result.packages.extend(packages);
                result
                    .functions
                    .insert(signature.identity.clone(), contract);
                continue;
            }
            for usage in specs
                .predicate_interfaces
                .iter()
                .filter(|p| p.function == f.id)
            {
                if usage.fields.iter().any(|p| !p.is_empty())
                    || usage.arguments != Default::default()
                {
                    return Err(invalid("unsupported predicate resource or witness binding"));
                }
                let p = self.hir.predicate(usage.predicate).unwrap();
                let predicate = self.predicate_signature(p, &mut result)?;
                let resources = usage
                    .parameters
                    .iter()
                    .map(|&i| {
                        if usage.ensures && !usage.in_place {
                            InterfaceBinder::Result
                        } else {
                            InterfaceBinder::Parameter(i)
                        }
                    })
                    .collect();
                contract.predicates.push(PredicateUse {
                    predicate,
                    side: if usage.ensures {
                        Side::Ensures
                    } else {
                        Side::Requires
                    },
                    resources,
                });
            }
            result
                .functions
                .insert(signature.identity.clone(), contract);
        }
        (result.segments, result.trees) = segments.finish(other)?;
        Ok(result)
    }

    fn predicate_signature(
        &mut self,
        p: &HirPredicate,
        result: &mut ModuleContracts,
    ) -> Result<Key> {
        let owner = self.hir.module(p.module).unwrap();
        let name = predicate_name(p);
        if !self.is_public_name(owner, name)? {
            return Err(invalid("private predicate in public contract"));
        }
        let key = self.declaration_identity(owner, name);
        if !result.predicates.contains_key(&key) {
            let Some(crate::PredicateBody::Finite(body)) = &p.representation else {
                return Err(invalid("only finite resource predicates can be sealed"));
            };
            if !body.logic.parameters.is_empty() || body.resources.is_empty() {
                return Err(invalid("unsupported predicate logical signature"));
            }
            let types = body
                .resources
                .iter()
                .map(|r| self.referent(r.pointee))
                .collect::<Result<_>>()?;
            result.predicates.insert(key.clone(), types);
        }
        Ok(key)
    }

    fn seal_borrow(
        &self,
        f: &HirFunction,
        signature: &mut InterfaceFunction,
    ) -> Result<Option<SealedSlice>> {
        let opaque = |r: BorrowResultRelation| {
            let ty = f.signature.parameters[r.parameter as usize];
            matches!(self.hir.type_kind(ty),Some(HirTypeKind::Reference { pointee, .. }) if self.hir.type_definition(*pointee).unwrap().opaque.is_some())
        };
        if signature
            .borrow_result_alternatives
            .iter()
            .any(|a| opaque(a.relation))
        {
            return Err(invalid("guarded opaque borrow is unsupported"));
        }
        let Some(r) = signature.borrow_result.filter(|r| opaque(*r)) else {
            return Ok(None);
        };
        match r.projection {
            BorrowProjection::Whole => Ok(None),
            BorrowProjection::ArraySlice { .. }
                if r.parameter_field.is_none()
                    && r.result == 0
                    && matches!(&signature.result, InterfaceType::Reference { pointee, .. } if matches!(**pointee, InterfaceType::Slice { .. })) =>
            {
                signature.borrow_result = None;
                Ok(Some(SealedSlice {
                    restore_parameter: r.parameter,
                    access: r.access,
                }))
            }
            _ => Err(invalid("unsupported opaque borrow projection")),
        }
    }
}

fn predicate_name(p: &HirPredicate) -> &str {
    p.name.rsplit("::").next().unwrap()
}

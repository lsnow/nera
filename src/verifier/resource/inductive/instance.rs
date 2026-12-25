//! Shared identity and frozen arguments for constructors and opaque responsibilities.
use super::*;
use crate::predicate_logic::address::AddressValue;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InductiveInstanceId(pub(super) u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveResourceDefinition {
    pub declaration: crate::VirPredicateId,
    pub module: u32,
    pub body: InductiveDefinition<VirMemoryAccess>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Argument {
    Address(VirMemoryAccess, AddressValue<AbstractAllocationId>),
    SymbolicAddress(VirMemoryAccess, AddressOrigin),
    Word(LogicType<VirMemoryAccess>, u64),
    Bool(bool),
    Symbolic(TypedLogicValue<VirMemoryAccess, BranchAtom, ()>),
}

/// A closed boundary assumption has no chosen constructor or exposed witness.
/// In particular it must never fall through to the empty-constructor consumer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Construction {
    Base,
    Step(super::step::HeadTail),
    Opaque(super::step::HeadCarrier),
    OpaqueOpen(Box<super::opaque::Opening>),
    /// Independent responsibility extracted from an open opaque package. Its
    /// actual carrier remains pinned by that parent; no raw-to-owner recovery.
    AnchoredTail {
        parent: InductiveInstanceId,
        opening: InductiveOpeningId,
    },
    BorrowedTail(Box<super::checked_borrow::BorrowedTail>),
}

impl Construction {
    pub(super) fn step(&self) -> Option<&super::step::HeadTail> {
        match self {
            Self::Step(step) => Some(step),
            _ => None,
        }
    }
    pub(super) fn step_mut(&mut self) -> Option<&mut super::step::HeadTail> {
        match self {
            Self::Step(step) => Some(step),
            _ => None,
        }
    }
    pub(super) fn carrier(&self) -> Option<&super::step::HeadCarrier> {
        match self {
            Self::Base | Self::AnchoredTail { .. } | Self::BorrowedTail(_) => None,
            Self::Step(step) => Some(&step.carrier),
            Self::Opaque(carrier) => Some(carrier),
            Self::OpaqueOpen(opening) => Some(&opening.carrier),
        }
    }
    pub(super) fn carrier_mut(&mut self) -> Option<&mut super::step::HeadCarrier> {
        match self {
            Self::Base | Self::AnchoredTail { .. } | Self::BorrowedTail(_) => None,
            Self::Step(step) => Some(&mut step.carrier),
            Self::Opaque(carrier) => Some(carrier),
            Self::OpaqueOpen(opening) => Some(&mut opening.carrier),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveInstance {
    pub(super) id: InductiveInstanceId,
    /// Linear origin of an opaque entry assumption. Unlike the current record
    /// ID this survives checked relocation of an unchanged opaque suffix. It is
    /// never attached to a newly constructed prefix, base or borrowed child.
    pub(super) opaque_origin: Option<InductiveInstanceId>,
    pub(super) definition: InductiveResourceDefinition,
    pub(super) memory: VirMemorySchema,
    pub(super) arguments: Vec<Argument>,
    pub(super) witnesses: Vec<Argument>,
    pub(super) opening: Option<super::cleanup::Opening>,
    pub(super) folded: bool,
    pub(super) stale: bool,
    pub(super) construction: Construction,
}
impl InductiveInstance {
    pub(super) fn valid_opaque_origin(&self, next: u64) -> bool {
        match self.construction {
            Construction::Opaque(_) | Construction::OpaqueOpen(_) => self
                .opaque_origin
                .is_some_and(|origin| origin <= self.id && self.id.0 < next),
            _ => self.opaque_origin.is_none(),
        }
    }
    pub fn branch(&self) -> Option<BranchId> {
        match self.construction {
            Construction::Base => Some(BranchId::Base),
            Construction::Step(_) => Some(BranchId::Step),
            Construction::Opaque(_)
            | Construction::OpaqueOpen(_)
            | Construction::AnchoredTail { .. }
            | Construction::BorrowedTail(_) => None,
        }
    }
    pub fn id(&self) -> InductiveInstanceId {
        self.id
    }
    pub fn is_folded(&self) -> bool {
        self.folded
    }
    pub fn declaration(&self) -> crate::VirPredicateId {
        self.definition.declaration
    }
    pub(super) fn forget_allocation(&mut self, id: AbstractAllocationId) {
        if self.arguments.iter().chain(&self.witnesses).any(|a| matches!(a, Argument::Address(_, AddressValue::Location { allocation, .. }) if *allocation == id)) {
            // Keep the linear obligation, but never bind an old address snapshot
            // to a new allocation that happens to reuse this abstract slot.
            self.stale = true;
        }
    }
}

impl ResourceState {
    /// Reserve only on an unpublished transition candidate.
    pub(super) fn fresh_inductive_id(
        &mut self,
    ) -> Result<InductiveInstanceId, InductiveCheckError> {
        let id = InductiveInstanceId(self.next_predicate_scope);
        if self.predicates.compositions.values().any(|n| n.id == id)
            || self.predicates.sealed_inductive.contains_key(&id)
            || self.predicates.inductive.values().any(|i| i.id == id)
        {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        self.next_predicate_scope = self
            .next_predicate_scope
            .checked_add(1)
            .ok_or(InductiveCheckError::Resource(PredicateError::Budget))?;
        Ok(id)
    }

    pub fn inductive_predicate_instance(
        &self,
        holder: PredicateHolder,
    ) -> Option<&InductiveInstance> {
        self.predicates.inductive.get(&holder)
    }
    /// Recursive entries have no finite resource-list view.
    pub fn empty_predicate_instance(&self, holder: PredicateHolder) -> Option<&InductiveInstance> {
        self.inductive_predicate_instance(holder)
            .filter(|i| matches!(i.construction, Construction::Base))
    }
    pub(in crate::verifier::resource) fn inductive_references_allocation(
        &self,
        id: AbstractAllocationId,
    ) -> bool {
        self.predicates
            .compositions
            .values()
            .any(|n| n.allocation == id)
            || self
                .predicates
                .inductive
                .values()
                .chain(self.predicates.sealed_inductive.values())
                .any(|i| {
                    i.construction.carrier().is_some_and(|s| {
                        s.allocation == id || s.storage.is_some_and(|(storage, _)| storage == id)
                    })
                })
    }
    pub fn predicate_instance_count(&self) -> usize {
        self.predicates.len()
    }
    pub(in crate::verifier) fn inductive_predicate_holders(
        &self,
    ) -> impl Iterator<Item = PredicateHolder> + '_ {
        self.predicates
            .inductive
            .keys()
            .chain(self.predicates.compositions.keys())
            .copied()
    }
    pub(in crate::verifier::resource) fn forget_inductive_predicate_addresses(
        &mut self,
        id: AbstractAllocationId,
    ) {
        for instance in self
            .predicates
            .inductive
            .values_mut()
            .chain(self.predicates.sealed_inductive.values_mut())
        {
            instance.forget_allocation(id);
        }
        // Propagate invalidation through explicit identity edges, without host
        // recursion or treating raw-link reachability as package membership.
        let entries = || {
            self.predicates
                .inductive
                .values()
                .chain(self.predicates.sealed_inductive.values())
        };
        let mut parents: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for instance in entries() {
            if let Some(step) = instance.construction.step() {
                parents.entry(step.tail).or_default().push(instance.id);
            }
        }
        let mut stale: BTreeSet<_> = entries().filter(|i| i.stale).map(|i| i.id).collect();
        let mut pending: Vec<_> = stale.iter().copied().collect();
        while let Some(child) = pending.pop() {
            for parent in parents.get(&child).into_iter().flatten() {
                if stale.insert(*parent) {
                    pending.push(*parent);
                }
            }
        }

        for instance in self
            .predicates
            .inductive
            .values_mut()
            .chain(self.predicates.sealed_inductive.values_mut())
        {
            instance.stale |= stale.contains(&instance.id);
        }
    }
}

pub(super) fn snapshot(
    state: &ResourceState,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    budget: &mut LogicBudget,
) -> Result<Vec<Argument>, InductiveCheckError> {
    parameters
        .iter()
        .zip(&definition.body.parameters)
        .map(|(v, p)| {
            budget
                .charge(1)
                .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
            snapshot_value(actual(state, *v, p.ty)?, budget)
        })
        .collect()
}

pub(super) fn snapshot_value(
    value: ActualBranchValue,
    budget: &mut LogicBudget,
) -> Result<Argument, InductiveCheckError> {
    match value {
        BranchValue::Address { pointee, value } if value.is_exact_null() => {
            Ok(Argument::Address(pointee, AddressValue::Null))
        }
        BranchValue::Address { pointee, value } => {
            let AbstractProvenance::Known(allocation) = value.provenance() else {
                return value
                    .address_origin
                    .filter(|_| value.provenance() == AbstractProvenance::Unknown)
                    .map(|origin| Argument::SymbolicAddress(pointee, origin))
                    .ok_or(InductiveCheckError::Arguments);
            };
            let offset = value
                .offset_bytes()
                .exact_value()
                .ok_or(InductiveCheckError::Arguments)?;
            Ok(Argument::Address(
                pointee,
                AddressValue::Location { allocation, offset },
            ))
        }
        BranchValue::Scalar(value) => scalar::freeze(value, budget),
    }
}

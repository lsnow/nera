//! One holder namespace and one instance budget. Payload tables are partitioned
//! by representation so finite consumers cannot interpret a recursive package
//! as a flat resource list. Neither partition has its own capacity or allocator.
use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::verifier::resource) struct PredicateLedger {
    pub compositions: BTreeMap<PredicateHolder, super::super::inductive::composition::Node>,
    pub extraction: Option<super::super::inductive::extraction::Obligation>,
    pub finite: BTreeMap<PredicateHolder, PredicateInstance>,
    pub inductive: BTreeMap<PredicateHolder, super::super::inductive::InductiveInstance>,
    // Consumed child identities, accessible only through a closed parent.
    // These concrete construction records have no independent holder or
    // authority. Each is backed by a distinct enclosing node allocation;
    // keeping them flat avoids recursive clone/equality/drop on the host stack.
    pub sealed_inductive: BTreeMap<
        super::super::inductive::InductiveInstanceId,
        super::super::inductive::InductiveInstance,
    >,
}
impl PredicateLedger {
    pub const fn new() -> Self {
        Self {
            compositions: BTreeMap::new(),
            extraction: None,
            finite: BTreeMap::new(),
            inductive: BTreeMap::new(),
            sealed_inductive: BTreeMap::new(),
        }
    }
    /// Explicit holders, including opened parents and their exposed children.
    pub fn len(&self) -> usize {
        self.finite.len() + self.inductive.len() + self.compositions.len()
    }
    pub fn contains(&self, holder: &PredicateHolder) -> bool {
        self.finite.contains_key(holder)
            || self.inductive.contains_key(holder)
            || self.compositions.contains_key(holder)
    }
    pub fn insert_finite(
        &mut self,
        holder: PredicateHolder,
        instance: PredicateInstance,
    ) -> Result<(), PredicateError> {
        if self.inductive.contains_key(&holder) || self.compositions.contains_key(&holder) {
            return Err(PredicateError::HolderOccupied);
        }
        if !self.finite.contains_key(&holder) && self.len() >= MAX_PREDICATE_INSTANCES {
            return Err(PredicateError::Budget);
        }
        self.finite.insert(holder, instance);
        Ok(())
    }
}

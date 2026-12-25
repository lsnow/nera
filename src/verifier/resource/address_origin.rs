//! Historical identities of pointer inputs and authorized field observations.
//! These name address values, never allocation identities or resource authority.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum AddressOrigin {
    Parameter {
        function: crate::VirFunctionId,
        parameter: VirValueId,
    },
    // A bound address coordinate within one induction step. Depth counts
    // actual recursive links from this cut, never a caller-supplied index.
    // No coordinate confers authority; reservations are checked separately.
    SegmentCut {
        header: crate::VirBlockId,
        instance: u64,
        loan: crate::VirLoanId,
        depth: u32,
    },
    // A direct, named descent from a shared cut of a branching package.
    // Siblings must never compare equal merely because depth is the same.
    PositionChild {
        header: crate::VirBlockId,
        instance: u64,
        loan: crate::VirLoanId,
        field: u32,
    },
    // The frozen predecessor of a segment cut. It need not be live and
    // must never select a cursor view, even if it compares equal to a node.
    SegmentPrior {
        header: crate::VirBlockId,
        instance: u64,
        loan: crate::VirLoanId,
    },
    // A comparison-only observation of an old predecessor. Never return
    // Known provenance from a load of this retired address.
    RetiredLink {
        head: AbstractAllocationId,
        predecessor: AbstractAllocationId,
        instance: u64,
        opening: u64,
    },
    Snapshot {
        epoch: u64,
        allocation: AbstractAllocationId,
        bytes: ByteRange,
        access: VirMemoryAccess,
    },
}

impl AbstractPointer {
    pub(in crate::verifier) fn has_address_identity(self) -> bool {
        self.provenance() == AbstractProvenance::Unknown && self.address_origin.is_some()
    }
}
impl ResourceState {
    /// Called once while constructing function entry, never after an overwrite
    /// or at a loop header. Different inputs remain unrelated, even if both
    /// have identical Unknown pointer abstractions. Boundary transport must
    /// rename or forget these frame-local identities before reusing them.
    pub(crate) fn seed_address_origins(
        &mut self,
        function: crate::VirFunctionId,
        parameters: &[VirValueId],
    ) {
        for &parameter in parameters {
            if let Some(AbstractValue::Pointer(pointer)) = self.values.get_mut(&parameter) {
                pointer.address_origin = (pointer.provenance() == AbstractProvenance::Unknown)
                    .then_some(AddressOrigin::Parameter {
                        function,
                        parameter,
                    });
            }
        }
    }
}

impl AbstractAllocation {
    /// Name an existing valid raw cell without assuming any pointee lifetime,
    /// provenance or authority. Normal stores/copies use the same address map.
    pub(in crate::verifier) fn seed_address_snapshot(
        &mut self,
        epoch: u64,
        allocation: AbstractAllocationId,
        bytes: ByteRange,
        access: VirMemoryAccess,
    ) -> bool {
        if self.address_content(bytes, access).is_some() {
            return true;
        }
        let origin = AddressOrigin::Snapshot {
            epoch,
            allocation,
            bytes,
            access,
        };
        let pointer = super::address_contents::StoredAddress::Symbolic(origin).pointer();
        self.record_address_content(bytes, access, pointer);
        self.address_content(bytes, access)
            .is_some_and(|p| p.address_origin == Some(origin))
    }
}

impl ResourceState {
    /// A comparison may use a temporary raw view which is dead on the edge,
    /// while its exact owner address is still an edge argument. Preserve only
    /// its path fact through that established address alias. These renames must
    /// never be used to transport permissions or package carriers.
    pub(super) fn address_path_renames(
        &self,
        renames: &[(VirValueId, VirValueId)],
    ) -> Vec<(VirValueId, VirValueId)> {
        let mut result = renames.to_vec();
        if let Some(facts) = self.path_condition().facts() {
            for fact in facts {
                let PathFact::Comparison { left, right, .. } = *fact else {
                    continue;
                };
                for id in [left, right] {
                    if result.iter().any(|(source, _)| *source == id) {
                        continue;
                    }
                    let Some(AbstractValue::Pointer(pointer)) = self.value(id) else {
                        continue;
                    };
                    if let Some((_, target)) = renames.iter().find(|(source, _)| {
                        matches!(self.value(*source), Some(AbstractValue::Pointer(other))
                            if self.direct_address_equality(*pointer, *other) == Some(true))
                    }) {
                        result.push((id, *target));
                    }
                }
            }
        }
        result
    }

    /// Same historical address is a pure equality fact. Different identities
    /// prove neither equality nor inequality; Unknown is never an identity.
    pub(in crate::verifier) fn observed_address_equality(
        &self,
        a: AbstractPointer,
        b: AbstractPointer,
    ) -> Option<bool> {
        self.direct_address_equality(a, b).or_else(|| {
            // CFG facts name current SSA values and are projected or forgotten
            // with those values. Match only established address identities;
            // identical Unknown abstractions are never aliases.
            self.path_condition().facts()?.iter().find_map(|fact| {
                if let PathFact::NullAddress { value, expected } = *fact {
                    let Some(AbstractValue::Pointer(pointer)) = self.value(value) else {
                        return None;
                    };
                    let same = |x| self.direct_address_equality(*pointer, x) == Some(true);
                    return ((a.is_exact_null() && same(b)) || (b.is_exact_null() && same(a)))
                        .then_some(expected);
                }
                let PathFact::Comparison {
                    predicate,
                    left,
                    right,
                } = *fact
                else {
                    return None;
                };
                let equal = match predicate {
                    VirIntegerPredicate::Equal => true,
                    VirIntegerPredicate::NotEqual => false,
                    _ => return None,
                };
                let (Some(AbstractValue::Pointer(left)), Some(AbstractValue::Pointer(right))) =
                    (self.value(left), self.value(right))
                else {
                    return None;
                };
                let same = |x, y| self.direct_address_equality(x, y) == Some(true);
                ((same(a, *left) && same(b, *right)) || (same(a, *right) && same(b, *left)))
                    .then_some(equal)
            })
        })
    }

    pub(super) fn null_comparison_fact(&self, fact: PathFact) -> Option<PathFact> {
        let PathFact::Comparison {
            predicate,
            left,
            right,
        } = fact
        else {
            return None;
        };
        let expected = match predicate {
            VirIntegerPredicate::Equal => true,
            VirIntegerPredicate::NotEqual => false,
            _ => return None,
        };
        let pointer = |id| match self.value(id) {
            Some(AbstractValue::Pointer(p)) => Some(*p),
            _ => None,
        };
        let (a, b) = (pointer(left)?, pointer(right)?);
        let value = if a.is_exact_null() {
            right
        } else if b.is_exact_null() {
            left
        } else {
            return None;
        };
        Some(PathFact::NullAddress { value, expected })
    }

    fn direct_address_equality(&self, a: AbstractPointer, b: AbstractPointer) -> Option<bool> {
        self.null_address_equality(a, b).or_else(|| {
            (a.provenance() == AbstractProvenance::Unknown
                && b.provenance() == AbstractProvenance::Unknown
                && a.address_origin.is_some()
                && a.address_origin == b.address_origin)
                .then_some(true)
        })
    }
}
#[cfg(test)]
mod tests;

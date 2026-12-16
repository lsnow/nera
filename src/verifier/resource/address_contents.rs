//! Current raw-address observations. These carry neither permissions nor SSA
//! expressions, and are deliberately absent from scalar summary transport.
use super::*;
use crate::predicate_logic::address::AddressValue;

const MAX_ADDRESS_CONTENTS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum StoredAddress {
    Exact(AddressValue<AbstractAllocationId>),
    Symbolic(AddressOrigin),
}

impl StoredAddress {
    pub(super) fn capture(pointer: AbstractPointer) -> Option<Self> {
        if pointer.is_exact_null() {
            return Some(Self::Exact(AddressValue::Null));
        }
        let AbstractProvenance::Known(allocation) = pointer.provenance() else {
            return pointer
                .address_origin
                .filter(|_| pointer.provenance() == AbstractProvenance::Unknown)
                .map(Self::Symbolic);
        };
        Some(Self::Exact(AddressValue::Location {
            allocation,
            offset: pointer.offset_bytes().exact_value()?,
        }))
    }

    pub(super) fn pointer(self) -> AbstractPointer {
        match self {
            Self::Exact(AddressValue::Null) => AbstractPointer::null(),
            Self::Exact(AddressValue::Location { allocation, offset }) => AbstractPointer::new(
                AbstractProvenance::Known(allocation),
                U64Interval::exact(offset),
                GuaranteedAlignment::new(1).expect("unit alignment"),
            )
            .with_domain(crate::VirPointerDomain::Unknown),
            Self::Exact(AddressValue::Unknown) => unreachable!("unknown has no identity"),
            Self::Symbolic(origin) => {
                let mut pointer = AbstractPointer::new(
                    AbstractProvenance::Unknown,
                    U64Interval::unknown(),
                    GuaranteedAlignment::one(),
                )
                .with_domain(crate::VirPointerDomain::Unknown);
                pointer.address_origin = Some(origin);
                pointer
            }
        }
    }
}

impl ResourceState {
    /// Read-only adaptation for null guards. No package, loan or permission is
    /// created. Interior addresses require a current live nonempty allocation;
    /// one-past, dead, unknown, and malformed null offsets stay unknown.
    pub(in crate::verifier) fn null_address_equality(
        &self,
        a: AbstractPointer,
        b: AbstractPointer,
    ) -> Option<bool> {
        let address = |p| match StoredAddress::capture(p) {
            Some(StoredAddress::Exact(value)) => value,
            _ => AddressValue::Unknown,
        };
        if let Some(equal) = address(a).equality(address(b)) {
            return Some(equal);
        }
        let other = if a.is_exact_null() {
            b
        } else if b.is_exact_null() {
            a
        } else {
            return None;
        };
        let AbstractProvenance::Known(id) = other.provenance() else {
            return None;
        };
        let allocation = self.allocation(id)?;
        (allocation.liveness() == LivenessState::Live
            && other.offset_bytes().upper() < allocation.size_bytes())
        .then_some(false)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct AddressContents(BTreeMap<(ByteRange, VirMemoryAccess), AbstractPointer>);

impl AddressContents {
    pub(super) fn forget(&mut self, range: ByteRange) {
        self.0.retain(|(cell, _), _| !cell.overlaps(range));
    }

    pub(super) fn clear(&mut self) {
        self.0.clear();
    }

    pub(super) fn forget_instance(&mut self, id: AbstractAllocationId) {
        self.0
            .retain(|_, pointer| pointer.provenance() != AbstractProvenance::Known(id));
    }

    pub(super) fn record(
        &mut self,
        range: ByteRange,
        access: VirMemoryAccess,
        pointer: AbstractPointer,
    ) {
        self.forget(range);
        if self.0.len() < MAX_ADDRESS_CONTENTS
            && let Some(address) = StoredAddress::capture(pointer)
        {
            // Preserve established layout facts, not authority. A subsequent
            // borrow still needs a live matching owner and all ordinary loan
            // checks. Never retain SSA expressions in heap observations, nor
            // widen a lost/restricted arithmetic domain to the allocation.
            let stored = if matches!(address, StoredAddress::Exact(AddressValue::Location { .. })) {
                let domain = match pointer.domain() {
                    crate::VirPointerDomain::Restricted(AbstractByteRange::Symbolic { .. }) => {
                        crate::VirPointerDomain::Unknown
                    }
                    domain => domain,
                };
                pointer
                    .with_offset_expression(None)
                    .with_slice_footprint(None)
                    .with_domain(domain)
            } else {
                address.pointer()
            };
            self.0.insert((range, access), stored);
        }
    }

    pub(super) fn get(&self, range: ByteRange, access: VirMemoryAccess) -> Option<AbstractPointer> {
        self.0.get(&(range, access)).copied()
    }

    pub(super) fn join(&self, other: &Self) -> Self {
        Self(
            self.0
                .iter()
                .filter(|(key, value)| other.0.get(key) == Some(value))
                .map(|(key, value)| (*key, *value))
                .collect(),
        )
    }
}

impl AbstractAllocation {
    /// Call adapters need an explicit allocation mapping before transporting
    /// addresses. The finite scalar ABI has no such mapping.
    pub(super) fn clear_address_contents(&mut self) {
        self.scalar_contents.4.clear();
    }

    /// Only current, valid typed cells. The caller must still translate both
    /// allocation identities; no pointer capabilities leave the CFG here.
    pub(in crate::verifier) fn raw_observations<'a>(
        &'a self,
        memory: &'a crate::VirMemorySchema,
    ) -> impl Iterator<Item = (ByteRange, VirMemoryAccess, AbstractPointer)> + 'a {
        let AddressContents(cells) = &self.scalar_contents.4;
        cells.keys().filter_map(|&(range, access)| {
            let pointer = self.address_content(range, access)?;
            self.accepts_empty_raw_slot(memory, access, range)
                .then_some((range, access, pointer))
        })
    }

    /// Locations only: raw addresses and their origins stay local to the CFG.
    pub(in crate::verifier) fn observed_empty_raw_slots<'a>(
        &'a self,
        memory: &'a crate::VirMemorySchema,
    ) -> impl Iterator<Item = ResourcePayloadKey> + 'a {
        self.raw_observations(memory)
            .filter_map(|(range, access, _)| {
                let key = ResourcePayloadKey::new(range.start(), access);
                (!self.object_state().resource_payloads().contains_key(&key)).then_some(key)
            })
    }

    pub(in crate::verifier) fn address_content(
        &self,
        range: ByteRange,
        access: VirMemoryAccess,
    ) -> Option<AbstractPointer> {
        if self.liveness != LivenessState::Live
            || self.initialization.classify(range) != InitializationClass::Initialized
            || !self.valid_value_bytes.contains(range)
        {
            return None;
        }
        self.scalar_contents.4.get(range, access)
    }

    pub(in crate::verifier) fn record_address_content(
        &mut self,
        range: ByteRange,
        access: VirMemoryAccess,
        pointer: AbstractPointer,
    ) {
        if self.liveness == LivenessState::Live
            && range.end() <= self.size_bytes
            && self.initialization.classify(range) == InitializationClass::Initialized
            && self.valid_value_bytes.contains(range)
        {
            self.scalar_contents.forget(range);
            self.scalar_contents.4.record(range, access, pointer);
        }
    }

    pub(super) fn copy_address_contents(
        &mut self,
        source: &Self,
        selected: ByteRange,
        destination: u64,
    ) {
        for ((range, access), address) in &source.scalar_contents.4.0 {
            if !selected.contains(*range) || source.address_content(*range, *access).is_none() {
                continue;
            }
            if let Some(start) = destination.checked_add(range.start() - selected.start())
                && let Ok(target) =
                    ByteRange::from_start_and_length(start, range.end() - range.start())
            {
                self.record_address_content(target, *access, *address);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn access() -> VirMemoryAccess {
        VirMemoryAccess::new(crate::VirTypeId::new(10), crate::VirLayoutId::new(10))
    }
    fn cell(index: u64) -> ByteRange {
        ByteRange::new(index * 8, index * 8 + 8).unwrap()
    }
    fn pointer(id: u32) -> AbstractPointer {
        AbstractPointer::new(
            AbstractProvenance::Known(AbstractAllocationId::new(id)),
            U64Interval::exact(0),
            GuaranteedAlignment::new(8).unwrap(),
        )
    }
    fn storage() -> AbstractAllocation {
        let mut a = AbstractAllocation::new_local(520, 8).unwrap();
        a.mark_initialized(ByteRange::new(0, 520).unwrap()).unwrap();
        a.mark_valid(ByteRange::new(0, 520).unwrap()).unwrap();
        a.record_address_content(cell(0), access(), pointer(1));
        a.record_address_content(cell(1), access(), pointer(2));
        a
    }

    #[test]
    fn observations_preserve_layout_but_erase_ssa_and_do_not_enter_scalar_summaries() {
        let mut a = storage();
        a.record_address_content(
            cell(0),
            access(),
            pointer(1)
                .with_offset_expression(Some(AffineExpression::identity(VirValueId::new(7))))
                .with_memory_access(Some(VirMemoryAccess::core_u64())),
        );
        let observed = a.address_content(cell(0), access()).unwrap();
        assert_eq!(observed.provenance(), pointer(1).provenance());
        assert_eq!(observed.offset_expression(), None);
        assert_eq!(observed.memory_access(), Some(VirMemoryAccess::core_u64()));
        assert_eq!(observed.domain(), crate::VirPointerDomain::Allocation);
        assert_eq!(
            observed.paths(),
            crate::VirPointerPaths::root(VirMemoryAccess::core_u64())
        );
        assert_eq!(observed.alignment(), GuaranteedAlignment::new(8).unwrap());
        assert!(a.scalar_contents().is_empty());
        assert_eq!(
            a.address_content(cell(0), VirMemoryAccess::core_u64()),
            None
        );
        assert_eq!(
            a.address_content(ByteRange::new(1, 8).unwrap(), access()),
            None
        );
    }

    #[test]
    fn stored_domains_never_expand_or_keep_ssa_bounds() {
        use crate::VirPointerDomain as D;
        let mut a = storage();
        for (domain, expected) in [
            (
                D::Restricted(AbstractByteRange::Exact(cell(0))),
                D::Restricted(AbstractByteRange::Exact(cell(0))),
            ),
            (D::Unknown, D::Unknown),
            (
                D::Restricted(AbstractByteRange::from_bounds(
                    SymbolicRangeBound::constant(0),
                    SymbolicRangeBound::new(
                        AffineExpression::identity(VirValueId::new(7)),
                        U64Interval::unknown(),
                    ),
                )),
                D::Unknown,
            ),
        ] {
            a.record_address_content(cell(0), access(), pointer(1).with_domain(domain));
            assert_eq!(
                a.address_content(cell(0), access()).unwrap().domain(),
                expected
            );
            let mut copied = storage();
            copied.copy_address_contents(&a, cell(0), 8);
            assert_eq!(
                copied.address_content(cell(1), access()).unwrap().domain(),
                expected
            );
        }
    }

    #[test]
    fn mutation_invalidation_covers_overlapping_bytes_but_preserves_the_frame() {
        for mutation in 0..7 {
            let mut a = storage();
            let overlap = ByteRange::new(7, 8).unwrap();
            match mutation {
                0 => a.mark_initialized(overlap).unwrap(),
                1 => a.mark_uninitialized(overlap).unwrap(),
                2 => a.forget_initialization(overlap).unwrap(),
                3 => a.forget_validity(overlap).unwrap(),
                4 => a.forget_object_state(overlap).unwrap(),
                5 => a.forget_uninitialized(overlap).unwrap(),
                _ => a.forget_preserved_slice_contents(overlap).unwrap(),
            }
            assert_eq!(
                a.address_content(cell(0), access()),
                None,
                "mutation {mutation}"
            );
            assert!(a.address_content(cell(1), access()).is_some());
        }
        for liveness in [LivenessState::Dead, LivenessState::MaybeLive] {
            let mut a = storage();
            a.set_liveness(liveness);
            a.set_liveness(LivenessState::Live);
            assert_eq!(a.address_content(cell(0), access()), None);
        }
    }

    #[test]
    fn uninitialized_or_invalid_storage_cannot_create_an_observation() {
        let mut a = AbstractAllocation::new_local(8, 8).unwrap();
        a.record_address_content(cell(0), access(), pointer(1));
        assert_eq!(a.address_content(cell(0), access()), None);
        a.mark_initialized(cell(0)).unwrap();
        a.record_address_content(cell(0), access(), pointer(1));
        assert_eq!(a.address_content(cell(0), access()), None);
        a.mark_valid(cell(0)).unwrap();
        assert_eq!(a.address_content(cell(0), access()), None);
    }

    #[test]
    fn join_and_widen_keep_only_identical_address_observations() {
        let a = storage();
        let mut b = a.clone();
        b.record_address_content(cell(0), access(), pointer(3));
        let id = AbstractAllocationId::new(10);
        let mut joined = a.join(id, &b).unwrap();
        assert_eq!(joined.address_content(cell(0), access()), None);
        assert_eq!(
            joined.address_content(cell(1), access()),
            a.address_content(cell(1), access())
        );
        joined.widen_scalar_contents(&a, &b);
        assert_eq!(joined.address_content(cell(0), access()), None);
        assert_eq!(joined, b.join(id, &a).unwrap());
    }

    #[test]
    fn a_recycled_referent_cannot_be_recovered_from_a_surviving_field() {
        let mut state = ResourceState::new();
        let holder = AbstractAllocationId::new(10);
        state.define_allocation(holder, storage()).unwrap();
        // The target tombstone may already have disappeared at a CFG join.
        state
            .introduce_allocation_instance(
                AbstractAllocationId::new(1),
                AbstractAllocation::new_local(8, 8).unwrap(),
            )
            .unwrap();
        let a = state.allocation(holder).unwrap();
        assert_eq!(a.address_content(cell(0), access()), None);
        assert!(a.address_content(cell(1), access()).is_some());
    }

    #[test]
    fn call_projection_drops_unmapped_addresses_but_cfg_projection_keeps_them() {
        let state = ResourceState::new();
        let remapper = ExpressionRemapper::new(&state, &[]);
        let a = storage();
        let projected = a.project_cfg_edge(&remapper, state.values());
        assert_eq!(
            a.address_content(cell(0), access()),
            projected.address_content(cell(0), access())
        );
        let mut called = a.clone();
        called.clear_address_contents();
        assert_eq!(called.address_content(cell(0), access()), None);
    }

    #[test]
    fn budget_and_unknown_writes_lose_precision_instead_of_retaining_old_values() {
        let mut a = storage();
        for index in 0..65 {
            a.record_address_content(cell(index), access(), pointer(1));
        }
        assert!(a.address_content(cell(63), access()).is_some());
        assert_eq!(a.address_content(cell(64), access()), None);
        a.record_address_content(cell(0), access(), pointer(2));
        assert_eq!(
            a.address_content(cell(0), access()).unwrap().provenance(),
            pointer(2).provenance()
        );
        let unknown = AbstractPointer::new(
            AbstractProvenance::Unknown,
            U64Interval::exact(0),
            GuaranteedAlignment::new(1).unwrap(),
        );
        a.record_address_content(cell(0), access(), unknown);
        assert_eq!(a.address_content(cell(0), access()), None);
        let interval = AbstractPointer::new(
            pointer(1).provenance(),
            U64Interval::new(0, 8).unwrap(),
            GuaranteedAlignment::new(1).unwrap(),
        );
        a.record_address_content(cell(1), access(), interval);
        assert_eq!(a.address_content(cell(1), access()), None);
    }
}

#[cfg(test)]
mod null_tests {
    use super::*;
    fn access() -> VirMemoryAccess {
        VirMemoryAccess::core_u64()
    }
    fn cell() -> ByteRange {
        ByteRange::new(0, 8).unwrap()
    }
    fn stored_null() -> AbstractAllocation {
        let mut a = AbstractAllocation::new_local(8, 8).unwrap();
        a.mark_initialized(cell()).unwrap();
        a.mark_valid(cell()).unwrap();
        a.record_address_content(cell(), access(), AbstractPointer::null());
        a
    }
    #[test]
    fn null_is_exact_but_never_an_allocation_or_resource_domain() {
        let null = AbstractPointer::null();
        assert!(null.is_exact_null());
        assert_eq!(null.domain(), crate::VirPointerDomain::Unknown);
        assert_eq!(null.paths(), crate::VirPointerPaths::default());
        assert_eq!(null.memory_access(), None);
        assert_eq!(null.join(null), null);
        assert_eq!(null.widen(null), null);
        let mut other = null;
        other.provenance = AbstractProvenance::Unknown;
        assert_eq!(null.join(other).provenance(), AbstractProvenance::Unknown);
        other.provenance = AbstractProvenance::Known(AbstractAllocationId::new(0));
        assert_eq!(null.join(other).provenance(), AbstractProvenance::Unknown);
        let mut shifted = null;
        shifted.offset_bytes = U64Interval::exact(1);
        assert!(!shifted.is_exact_null());
        assert!(StoredAddress::capture(shifted).is_none());
        assert!(StoredAddress::capture(null.join(shifted)).is_none());
    }
    #[test]
    fn null_cells_obey_validity_copy_join_and_invalidation() {
        let null = AbstractPointer::null();
        let mut a = stored_null();
        assert_eq!(a.address_content(cell(), access()), Some(null));
        assert!(a.scalar_contents().is_empty());
        let mut copy = stored_null();
        copy.clear_address_contents();
        copy.copy_address_contents(&a, cell(), 0);
        assert_eq!(copy.address_content(cell(), access()), Some(null));
        let id = AbstractAllocationId::new(0);
        assert_eq!(
            a.join(id, &copy).unwrap().address_content(cell(), access()),
            Some(null)
        );
        copy.clear_address_contents();
        assert_eq!(
            a.join(id, &copy).unwrap().address_content(cell(), access()),
            None
        );
        a.scalar_contents.4.forget_instance(id);
        assert_eq!(a.address_content(cell(), access()), Some(null));
        for mutation in 0..5 {
            let mut a = stored_null();
            match mutation {
                0 => a.forget_validity(cell()).unwrap(),
                1 => a.forget_initialization(cell()).unwrap(),
                2 => a.set_liveness(LivenessState::Dead),
                3 => a.clear_address_contents(),
                _ => a.record_address_content(
                    cell(),
                    access(),
                    AbstractPointer::new(
                        AbstractProvenance::Unknown,
                        U64Interval::unknown(),
                        GuaranteedAlignment::new(1).unwrap(),
                    ),
                ),
            }
            assert_eq!(a.address_content(cell(), access()), None);
        }
        let mut uninitialized = AbstractAllocation::new_local(8, 8).unwrap();
        uninitialized.record_address_content(cell(), access(), null);
        assert_eq!(uninitialized.address_content(cell(), access()), None);
    }
    #[test]
    fn null_guard_requires_live_interior_addresses_and_leaves_state_unchanged() {
        let id = AbstractAllocationId::new(0);
        let mut state = ResourceState::new();
        state
            .define_allocation(id, AbstractAllocation::new_local(8, 8).unwrap())
            .unwrap();
        let null = AbstractPointer::null();
        let known = |offset| {
            AbstractPointer::new(
                AbstractProvenance::Known(id),
                U64Interval::exact(offset),
                GuaranteedAlignment::new(1).unwrap(),
            )
        };
        let before = state.clone();
        assert_eq!(state.null_address_equality(null, null), Some(true));
        for offset in [0, 7] {
            assert_eq!(
                state.null_address_equality(null, known(offset)),
                Some(false)
            );
            assert_eq!(
                state.null_address_equality(known(offset), null),
                Some(false)
            );
        }
        assert_eq!(state.null_address_equality(null, known(8)), None);
        assert_eq!(state.null_address_equality(null, known(u64::MAX)), None);
        assert_eq!(state, before);
        state
            .allocation_mut(id)
            .unwrap()
            .set_liveness(LivenessState::Dead);
        assert_eq!(state.null_address_equality(null, known(0)), None);
        state
            .allocation_mut(id)
            .unwrap()
            .set_liveness(LivenessState::MaybeLive);
        assert_eq!(state.null_address_equality(null, known(0)), None);
    }
}

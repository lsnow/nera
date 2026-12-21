//! Exact opaque or singleton responsibilities in loop induction frames. No
//! constructor abstraction, traversal or resource creation happens here.
use super::*;

impl ResourceState {
    pub(in crate::verifier) fn stable_inductive_loop_frame(&self) -> bool {
        // Do not transport symbolic witnesses tied to a changing scalar or
        // an external address snapshot as part of a concrete loop premise.
        let addresses = |p: &InductiveInstance| {
            p.arguments
                .iter()
                .chain(&p.witnesses)
                .all(|a| matches!(a, instance::Argument::Address(..)))
        };
        self.predicates.inductive.values().all(|p| {
            let head =
                match &p.construction {
                    instance::Construction::Opaque(h) => h,
                    instance::Construction::Step(h)
                        if p.opaque_origin.is_none()
                            && addresses(p)
                            && self.predicates.sealed_inductive.get(&h.tail).is_some_and(
                                |base| base.branch() == Some(BranchId::Base) && addresses(base),
                            ) =>
                    {
                        &h.carrier
                    }
                    _ => return false,
                };
            head.binding.is_some() && head.storage.is_none() && head.borrowing.is_none()
        }) && self.check_joined_inductive().is_ok()
    }

    pub(in crate::verifier::resource) fn inductive_loop_resources_match(
        &self,
        expected: &Self,
    ) -> bool {
        self.check_inductive_join(expected, false).is_ok()
            && self.stable_inductive_loop_frame()
            && expected.stable_inductive_loop_frame()
            && expected.predicates.inductive.values().all(|p| {
                let head = p.construction.carrier().expect("closed inductive frame");
                self.allocation(head.allocation) == expected.allocation(head.allocation)
            })
    }

    pub(in crate::verifier::resource) fn inherit_inductive_loop_frame(
        &mut self,
        entry: &Self,
    ) -> bool {
        if !self.predicates.inductive.is_empty()
            || !self.predicates.sealed_inductive.is_empty()
            || !entry.stable_inductive_loop_frame()
        {
            return false;
        }
        self.predicates.inductive = entry.predicates.inductive.clone();
        self.predicates.sealed_inductive = entry.predicates.sealed_inductive.clone();
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inductive_loop_frame_rechecks_identity_heap_and_authority_atomically() {
        let source = include_str!("../../../../spec/cases/verify/inductive-loop.nera");
        let output = crate::analyze(&crate::SourceFile::from_text("loop-frame", source));
        let unit = output.vir().unwrap().resolve().unwrap();
        let report = crate::verify_program(&unit, Default::default()).unwrap();
        assert!(report.is_memory_checked_core0());
        let cfg = report.functions()[&crate::VirFunctionId::new(1)].cfg();
        let boundary = unit.as_unit().specs.loop_invariants()[0]
            .boundary
            .as_ref()
            .unwrap();
        assert!(!boundary.back_edges.is_empty());
        let state = cfg.blocks()[&boundary.header].entry_state().unwrap();
        assert!(state.stable_inductive_loop_frame());
        assert!(state.inductive_loop_resources_match(state));
        let (&holder, instance) = state.predicates.inductive.first_key_value().unwrap();
        let head = instance.construction.carrier().unwrap();
        for fault in 0..7 {
            let mut bad = state.clone();
            match fault {
                0 => {
                    bad.predicates.inductive.get_mut(&holder).unwrap().id = InductiveInstanceId(999)
                }
                1 => bad.predicates.inductive.get_mut(&holder).unwrap().folded = false,
                2 => bad.predicates.inductive.get_mut(&holder).unwrap().stale = true,
                3 => {
                    bad.values.remove(&head.binding.unwrap().permission);
                }
                4 => bad
                    .allocations
                    .get_mut(&head.allocation)
                    .unwrap()
                    .mark_dead(),
                5 => {
                    bad.allocations
                        .get_mut(&head.allocation)
                        .unwrap()
                        .initialization_revision = Some(999)
                }
                _ => bad
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .arguments
                    .push(instance::Argument::Bool(true)),
            }
            let snapshot = bad.clone();
            assert!(!bad.inductive_loop_resources_match(state), "fault {fault}");
            assert!(
                !state.inductive_loop_resources_match(&bad),
                "reverse fault {fault}"
            );
            assert_eq!(bad, snapshot);
            if [1, 2, 3, 4].contains(&fault) {
                let mut destination = ResourceState::new();
                let original = destination.clone();
                assert!(!destination.inherit_loop_resources_with_predicates(
                    &bad,
                    &BTreeSet::new(),
                    &BTreeSet::new()
                ));
                assert_eq!(destination, original);
            }
        }
        // A historical raw endpoint may have unknown provenance and offset.
        // Loop preservation still compares its identity, not just Unknown.
        let (&raw, _) = state
            .values()
            .iter()
            .find(
                |(_, value)| matches!(value, AbstractValue::Pointer(p) if p.has_address_identity()),
            )
            .unwrap();
        for origin in [
            None,
            Some(AddressOrigin::Parameter {
                function: crate::VirFunctionId::new(99),
                parameter: raw,
            }),
        ] {
            let mut changed = state.clone();
            let AbstractValue::Pointer(pointer) = changed.values.get_mut(&raw).unwrap() else {
                unreachable!()
            };
            pointer.address_origin = origin;
            assert!(!changed.loop_resources_match(state, &[raw]));
        }
        assert!(
            state.widen(state).is_err(),
            "ordinary widening remains gated"
        );
    }
}

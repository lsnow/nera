//! A transfer conserves both physical input roots in every world. The
//! indirect result permission is a third, non-freeable storage capability.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Shape {
    pub proof: GraftSummary,
    pub inputs: Vec<ValueMapping>,
    pub resources: Vec<ResourcePostState>,
}

impl FunctionSummary {
    pub(super) fn graft_worlds(&self) -> bool {
        let (Some(proof), Some(shape)) = (&self.graft, &self.graft_shape) else {
            return false;
        };
        let Knowledge::Known(alts) = &self.normal_returns else {
            return false;
        };
        let [alt] = alts.as_slice() else { return false };
        let input = |parameter| ResourceName::Input {
            parameter,
            payload_offsets: vec![],
        };
        if proof != &shape.proof
            || self.inputs != shape.inputs
            || self.input_resources != shape.resources
            || proof.exits.len() != 4
            || self.return_count != 4
            || !alt.guard.is_empty()
            || alt.worlds.len() != 4
            || self.world_shapes != alt.worlds
            || self.factory.is_some()
            || self.inductive.is_some()
            || self.drain.is_some()
            || self.insertion.is_some()
            || self.extraction.is_some()
            || self.recursion.is_some()
            || !self.link_requirements.is_empty()
            || !self.call_uses.is_empty()
            || !self.dependencies.is_empty()
            || self.effects != self.effects_shape
            || self.effects.may_free != Knowledge::Known(vec![])
            || !matches!(
                self.parameters.as_slice(),
                [
                    VirType::Pointer { .. },
                    VirType::Permission,
                    VirType::Pointer { .. },
                    VirType::Permission,
                    VirType::Pointer { .. },
                    VirType::Permission
                ]
            )
            || self.results != [VirType::Permission]
            || self.input_resources.iter().map(|r| r.name.clone()).ne([
                input(0),
                input(2),
                input(4),
            ])
        {
            return false;
        }
        let (Knowledge::Known(reads), Knowledge::Known(writes)) =
            (&self.effects.may_read, &self.effects.may_write)
        else {
            return false;
        };
        let covers = |events: &[SummaryFootprint], resource: ResourceName, size| {
            events.iter().any(|r| {
                r.resource == resource && matches!(r.range, SummaryRange::Exact(bytes) if bytes.start() == 0 && bytes.end() == size)
            })
        };
        let size = self.input_resources[0].size;
        if ![
            input(0),
            input(2),
            ResourceName::InductiveChild { parameter: 0 },
        ]
        .into_iter()
        .all(|r| covers(reads, r.clone(), size) && covers(writes, r, size))
            || !covers(writes, input(4), self.input_resources[2].size)
        {
            return false;
        }
        let whole = |p: &SummaryPermission, index, size, free| {
            p.resource == Knowledge::Known(input(index))
                && p.authority == SummaryAuthority::Owner
                && p.access == AccessPermission::Write
                && p.free == free
                && p.availability == PermissionAvailability::Available
                && matches!(p.range,SummaryRange::Exact(r) if r.start()==0 && r.end()==size)
        };
        for (index, w) in alt.worlds.iter().enumerate() {
            let [a, b, out] = w.resources.as_slice() else {
                return false;
            };
            let [value] = w.values.as_slice() else {
                return false;
            };
            let SummaryValue::Permission(buffer) = &value.value else {
                return false;
            };
            if w.return_evidence != index
                || w.effects != self.effects
                || !w.links.is_empty()
                || !w
                    .resources
                    .iter()
                    .zip(&self.input_resources)
                    .all(|(r, old)| {
                        r.name == old.name
                            && r.size == old.size
                            && r.alignment == old.alignment
                            && r.storage == ResourceStorage::Input
                            && r.liveness == LivenessState::Live
                            && r.object_precise
                    })
                || a.size != b.size
                || ![a, b].iter().all(|r| {
                    r.ownership == OwnershipState::Owned
                        && r.payloads
                            .iter()
                            .all(|p| matches!(p.state, SummaryMovePath::Moved))
                })
                || out.ownership != OwnershipState::Unowned
                || out.payloads.len() != 2
                || !whole(buffer, 4, out.size, FreeCapability::No)
            {
                return false;
            }
            for (i, (p, key)) in out.payloads.iter().zip(proof.keys).enumerate() {
                let SummaryMovePath::Available {
                    pointer,
                    permission,
                } = &p.state
                else {
                    return false;
                };
                if p.offset != key.offset_bytes()
                    || p.access != key.access()
                    || pointer.resource != Knowledge::Known(input(2 * i))
                    || pointer.domain != SummaryDomain::Allocation
                    || pointer.offset.exact_value() != Some(0)
                    || pointer.slice_range.is_some()
                    || !whole(permission, 2 * i, a.size, FreeCapability::Yes)
                {
                    return false;
                }
            }
        }
        true
    }
}

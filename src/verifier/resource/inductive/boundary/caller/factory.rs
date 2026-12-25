//! The sole return of a straight-line constructor. The ABI transports a
//! single head owner; its occupied slots are *not* ordinary ABI payloads.
//! Freeze only records reached by the checked attachment chain, in the same
//! order as the private Fresh binders. No carrier is inferred from a link.
use super::*;
use crate::predicate_logic::address::AddressValue;
#[cfg(test)]
mod tests;

type Id = AbstractAllocationId;
type Result<T> = std::result::Result<T, PredicateError>;
const BAD: PredicateError = PredicateError::InvalidBinding;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) enum Factory {
    Chain(Spine),
    Empty(Box<crate::verifier::inductive::composition::factory::Base>),
    Positions(crate::verifier::inductive::composition::factory::Group),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Spine {
    records: Vec<InductiveInstance>,
    link: (ByteRange, VirMemoryAccess),
    back: Option<(ByteRange, VirMemoryAccess)>,
}

fn checked(
    state: &ResourceState,
    holder: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<PreparedCall> {
    let root = state.inductive_predicate_instance(holder).ok_or(BAD)?;
    let head = root.construction.step().ok_or(BAD)?.carrier.clone();
    let mut current = root;
    let mut hidden = vec![];
    while let Some(step) = current.construction.step() {
        budget.charge(1).map_err(|_| PredicateError::Budget)?;
        if step.retired_predecessor.is_some() || step.returned_root.is_some() {
            return Err(BAD);
        }
        hidden.push(step.tail);
        current = state
            .predicates
            .sealed_inductive
            .get(&step.tail)
            .ok_or(BAD)?;
    }
    let call = PreparedCall {
        positions: None,
        caller: state.clone(),
        resume: None,
        holder,
        head,
        hidden,
        borrowed: None,
        detached: None,
    };
    call.check_attached_segment(budget)
        .map_err(PredicateError::from)?;
    Ok(call)
}

impl Factory {
    pub(in crate::verifier) fn export(
        state: &ResourceState,
        predicate: crate::VirPredicateId,
        values: &[VirValueId],
    ) -> Result<(Self, ResourceState)> {
        if let &[value] = values
            && state.predicates.compositions.is_empty()
        {
            return crate::verifier::inductive::composition::factory::Base::export(
                state, predicate, value,
            )
            .map(|(base, view)| (Self::Empty(Box::new(base)), view));
        }
        if !state.predicates.compositions.is_empty() {
            return crate::verifier::inductive::composition::factory::Group::export(
                state, predicate, values,
            )
            .map(|(g, v)| (Self::Positions(g), v));
        }
        Spine::export(state, predicate, values).map(|(s, v)| (Self::Chain(s), v))
    }
    pub(in crate::verifier) fn predicate(&self) -> crate::VirPredicateId {
        match self {
            Self::Empty(b) => b.predicate(),
            Self::Chain(s) => s.predicate(),
            Self::Positions(g) => g.predicate(),
        }
    }
    pub(in crate::verifier) fn attached(&self) -> impl Iterator<Item = Id> + '_ {
        let second = match self {
            Self::Positions(g) => g.pair.map(|p| p[1].0),
            _ => None,
        };
        self.allocations()
            .enumerate()
            .filter_map(move |(i, id)| (i != 0 && Some(i) != second).then_some(id))
    }
    pub(in crate::verifier) fn allocations(&self) -> Box<dyn Iterator<Item = Id> + '_> {
        match self {
            Self::Empty(_) => Box::new(std::iter::empty()),
            Self::Chain(s) => Box::new(s.allocations()),
            Self::Positions(g) => Box::new(g.allocations()),
        }
    }
    pub(in crate::verifier) fn import(
        &self,
        state: &ResourceState,
        resources: &[(Id, u64)],
        results: &[VirValue],
        site: u64,
    ) -> Result<ResourceState> {
        match self {
            Self::Empty(b) => b.import(state, resources, results),
            Self::Chain(s) => s.import(state, resources, results, site),
            Self::Positions(g) => g.import(state, resources, results, site),
        }
    }
}
impl Spine {
    fn export(
        state: &ResourceState,
        predicate: crate::VirPredicateId,
        values: &[VirValueId],
    ) -> Result<(Self, ResourceState)> {
        let [pointer, permission] = values else {
            return Err(BAD);
        };
        let mut roots = state.predicates.inductive.iter();
        let (&holder, root) = roots.next().ok_or(BAD)?;
        if roots.next().is_some()
            || root.declaration() != predicate
            || !state.loans().is_empty()
            || !matches!(
                root.arguments.as_slice(),
                [_, Argument::Address(_, AddressValue::Null)]
                    | [
                        _,
                        Argument::Address(_, AddressValue::Null),
                        Argument::Address(_, AddressValue::Null)
                    ]
            )
        {
            return Err(BAD);
        }
        let mut budget = LogicBudget::default();
        let call = checked(state, holder, &mut budget)?;
        if call.head.binding
            != Some(PredicateBinding {
                pointer: *pointer,
                permission: *permission,
            })
            || call.hidden.len() != state.predicates.sealed_inductive.len()
            || call.hidden.len() != state.allocations().len()
        {
            return Err(BAD);
        }
        let records = std::iter::once(root)
            .chain(
                call.hidden
                    .iter()
                    .map(|id| &state.predicates.sealed_inductive[id]),
            )
            .cloned()
            .collect();
        let body = &root.definition.body;
        let segment =
            crate::predicate_logic::auxiliary::induction::traversal_shape(body).ok_or(BAD)?;
        if segment.root != 0 || segment.end != 1 || segment.last.is_some() {
            return Err(BAD);
        }
        let shape = body
            .validate(
                &crate::vir::inductive_schema::Schema(&root.memory),
                &mut budget,
            )
            .map_err(|_| BAD)?;
        let obs = Observations {
            retired_back_link: None,
            state,
            memory: &root.memory,
            shape: &shape,
            head: Some(call.head.allocation),
        };
        let (_, range, access) = obs.address_cell(segment.field).map_err(|_| BAD)?;
        let result = Self {
            records,
            link: (range, access),
            back: segment
                .back_field
                .map(|field| {
                    obs.address_cell(field)
                        .map(|(_, range, access)| (range, access))
                        .map_err(|_| BAD)
                })
                .transpose()?,
        };
        // A RawLink proves address equality only. A recursive operation that
        // detaches by following next also needs the *actual stored* pointer,
        // including its allocation domain, type, path and alignment. Seal
        // that stronger fact only from the real heap at constructor exit.
        if result.back.is_some() {
            for edge in result.records.windows(2) {
                let source = edge[0].construction.step().ok_or(BAD)?;
                let expected = edge[1]
                    .construction
                    .step()
                    .map_or_else(AbstractPointer::null, |s| s.pointer);
                if state
                    .allocation(source.allocation)
                    .ok_or(BAD)?
                    .address_content(range, access)
                    != Some(expected)
                {
                    return Err(BAD);
                }
            }
        }
        let view = call.abi_view();
        if !view.local_responsibilities_empty()
            || !result
                .allocations()
                .all(|id| matches!(id, Id::VirAllocationSite(_)))
        {
            return Err(BAD);
        }
        Ok((result, view))
    }

    pub(in crate::verifier) fn predicate(&self) -> crate::VirPredicateId {
        self.records[0].declaration()
    }
    pub(in crate::verifier) fn link(&self) -> (ByteRange, VirMemoryAccess) {
        self.link
    }
    pub(in crate::verifier) fn back_link(&self) -> Option<(ByteRange, VirMemoryAccess)> {
        self.back
    }
    pub(in crate::verifier) fn allocations(&self) -> impl Iterator<Item = Id> + '_ {
        self.records
            .iter()
            .filter_map(|r| r.construction.step().map(|s| s.allocation))
    }

    /// Rename the original exact owner facts and both ends of every edge,
    /// including the Base, then re-evaluate against the installed world. The
    /// caller publishes this candidate only after all frame checks succeed.
    pub(in crate::verifier) fn import(
        &self,
        state: &ResourceState,
        resources: &[(Id, u64)],
        results: &[VirValue],
        site: u64,
    ) -> Result<ResourceState> {
        let [pointer, permission] = results else {
            return Err(BAD);
        };
        let holder = PredicateHolder(permission.id.get());
        if state.predicates.contains(&holder) || resources.len() + 1 != self.records.len() {
            return Err(BAD);
        }
        let mut next = state.clone();
        let mut allocations = BTreeMap::new();
        let mut instances = BTreeMap::new();
        for (index, old) in self.allocations().enumerate() {
            let &(allocation, size) = resources.get(index).ok_or(BAD)?;
            let id = Id::SummaryInstance {
                call_site: site,
                resource: u32::try_from(index).map_err(|_| BAD)?,
            };
            if allocation != id
                || size != state.allocation(id).ok_or(BAD)?.size_bytes()
                || allocations.insert(old, id).is_some()
            {
                return Err(BAD);
            }
        }
        for record in &self.records {
            let id = next.fresh_inductive_id().map_err(PredicateError::from)?;
            if instances.insert(record.id, id).is_some() {
                return Err(BAD);
            }
        }
        for (index, mut record) in self.records.iter().cloned().enumerate() {
            record.id = instances[&record.id];
            for value in record.arguments.iter_mut().chain(&mut record.witnesses) {
                match value {
                    Argument::Address(
                        _,
                        AddressValue::Location {
                            allocation,
                            offset: 0,
                        },
                    ) => *allocation = *allocations.get(allocation).ok_or(BAD)?,
                    Argument::Address(_, AddressValue::Null) => {}
                    _ => return Err(BAD),
                }
            }
            if let Some(step) = record.construction.step_mut() {
                let origin = AbstractProvenance::Known(step.allocation);
                if step.pointer.provenance() != origin
                    || step.permission.provenance() != origin
                    || step.residual.is_some()
                    || step.binding.is_some() != (index == 0)
                {
                    return Err(BAD);
                }
                let allocation = *allocations.get(&step.allocation).ok_or(BAD)?;
                step.allocation = allocation;
                step.pointer.provenance = AbstractProvenance::Known(allocation);
                step.permission.provenance = AbstractProvenance::Known(allocation);
                step.tail = *instances.get(&step.tail).ok_or(BAD)?;
                if let Some(parent) = step.attached_to.as_mut() {
                    *parent = *instances.get(parent).ok_or(BAD)?;
                }
                if index == 0 {
                    if state.value(pointer.id) != Some(&AbstractValue::Pointer(step.pointer))
                        || state.value(permission.id)
                            != Some(&AbstractValue::Permission(step.permission))
                    {
                        return Err(BAD);
                    }
                    step.binding = Some(PredicateBinding {
                        pointer: pointer.id,
                        permission: permission.id,
                    });
                    *next.value_mut(permission.id).ok_or(BAD)? = AbstractValue::Permission(
                        step.permission
                            .with_availability(PermissionAvailability::Consumed),
                    );
                }
            }
            if index == 0 {
                next.predicates.inductive.insert(holder, record);
            } else if next
                .predicates
                .sealed_inductive
                .insert(record.id, record)
                .is_some()
            {
                return Err(BAD);
            }
        }
        if self.back.is_some() {
            let (range, access) = self.link;
            for edge in self.records.windows(2) {
                let Some(target) = edge[1].construction.step() else {
                    continue;
                };
                let source = edge[0].construction.step().ok_or(BAD)?;
                let mut pointer = target.pointer;
                pointer.provenance =
                    AbstractProvenance::Known(*allocations.get(&target.allocation).ok_or(BAD)?);
                let a = next
                    .allocation_mut(*allocations.get(&source.allocation).ok_or(BAD)?)
                    .ok_or(BAD)?;
                // Do not overwrite a conflicting or restricted mapping. Only
                // the canonical address-only projection may be refined by the
                // private, independently checked constructor evidence.
                let raw = AbstractPointer::new(
                    pointer.provenance(),
                    U64Interval::exact(0),
                    GuaranteedAlignment::one(),
                )
                .with_domain(crate::VirPointerDomain::Unknown);
                let actual = a.address_content(range, access).ok_or(BAD)?;
                if actual != raw && actual != pointer {
                    return Err(BAD);
                }
                a.record_address_content(range, access, pointer);
                if a.address_content(range, access) != Some(pointer) {
                    return Err(BAD);
                }
            }
        }
        check_frame(&next)?;
        Ok(next)
    }
}

pub(in crate::verifier) fn check_frame(state: &ResourceState) -> Result<()> {
    if !state.predicates.compositions.is_empty()
        || state
            .predicates
            .inductive
            .values()
            .any(|i| i.definition.body.step.children.len() > 1)
    {
        return crate::verifier::inductive::composition::factory::check_frame(state);
    }
    audit_frame(state, None)
}

/// Reconstruct the selection from the actual visible carrier, and check it
/// against the projection used for ABI checks and call observations. Neither
/// the caller's other roots nor an omitted Base may silently join the input.
pub(super) fn check_selection(call: &PreparedCall) -> Result<()> {
    if call.resume.is_some() || call.detached.is_some() || call.borrowed.is_some() {
        return Err(BAD);
    }
    audit_frame(&call.caller, Some(call))
}

fn audit_frame(state: &ResourceState, mut selected: Option<&PreparedCall>) -> Result<()> {
    let mut budget = LogicBudget::default();
    let mut hidden = BTreeSet::new();
    if !state.predicates.finite.is_empty()
        || state.predicates.extraction.is_some()
        || !state.loans().is_empty()
    {
        return Err(BAD);
    }
    for holder in state.inductive_predicate_holders() {
        let package = checked(state, holder, &mut budget)?;
        if let Some(call) = selected
            && call.holder == holder
        {
            if call.head != package.head || call.hidden != package.hidden {
                return Err(BAD);
            }
            selected = None;
        }
        if !matches!(
            package.head.allocation,
            Id::SummaryInstance { resource: 0, .. }
        ) {
            return Err(BAD);
        }
        for id in package.hidden {
            if !hidden.insert(id) {
                return Err(BAD);
            }
        }
    }
    if selected.is_some() || hidden.len() != state.predicates.sealed_inductive.len() {
        return Err(BAD);
    }
    Ok(())
}

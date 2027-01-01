//! Bind the first physical use of a returned envelope to the exact SSA
//! operation found on the checked arm. This record contains no permissions.
use super::super::super::step::HeadCarrier;
use super::*;

// A jump through an empty block is a real linear step. Use one cursor so
// that neither an instruction nor an edge can skip the other.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Action {
    Instruction(Box<(VirLocation, I)>),
    Edge(unpack::Forward),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) struct Elimination {
    sites: OutputSites,
    prefix: Vec<Action>,
    op: Box<crate::SpannedVirInstruction>,
}

impl Elimination {
    pub(super) fn bind(sites: &OutputSites, op: &crate::SpannedVirInstruction) -> Self {
        Self {
            sites: sites.clone(),
            prefix: Vec::new(),
            op: Box::new(op.clone()),
        }
    }

    pub(super) fn replay_prefix(
        &mut self,
        input: &ResourceState,
        memory: &VirMemorySchema,
        block: &VirBasicBlock,
        range: std::ops::Range<usize>,
        mut binding: PredicateBinding,
    ) -> Result<(ResourceState, PredicateBinding), Error> {
        let code = block
            .instructions
            .get(range.clone())
            .ok_or(Error::Profile)?;
        let state = unpack::execute(input, memory, code)?;
        for (i, op) in range.zip(code) {
            let site = VirLocation::Instruction {
                function: self.sites.location.function(),
                block: block.id,
                ordinal: i as u64,
            };
            if let I::PermissionMove { source, result } = op.instruction {
                binding = binding
                    .moved(source, result)
                    .ok_or(Error::Instruction(site))?;
            }
            self.prefix.push(Action::Instruction(Box::new((
                site,
                op.instruction.clone(),
            ))));
        }
        Ok((state, binding))
    }

    pub(super) fn edges(&self) -> impl Iterator<Item = &unpack::Forward> {
        self.prefix.iter().filter_map(|action| match action {
            Action::Edge(edge) => Some(edge),
            Action::Instruction(_) => None,
        })
    }

    pub(super) fn forward(&mut self, edge: unpack::Forward) {
        self.prefix.push(Action::Edge(edge));
    }

    pub(in crate::verifier::resource::inductive::extraction) fn complete(
        &self,
        next: usize,
    ) -> bool {
        next == self.prefix.len()
    }

    pub(in crate::verifier::resource::inductive::extraction) fn edge(
        &self,
        next: usize,
    ) -> Option<&unpack::Forward> {
        match self.prefix.get(next)? {
            Action::Edge(edge) => Some(edge),
            Action::Instruction(_) => None,
        }
    }

    fn instruction(&self, next: usize) -> Option<&(VirLocation, I)> {
        match self.prefix.get(next)? {
            Action::Instruction(op) => Some(op),
            Action::Edge(_) => None,
        }
    }

    #[cfg(test)]
    pub(in crate::verifier::resource::inductive::extraction) fn prefix(
        &self,
    ) -> Vec<(VirLocation, I)> {
        (0..self.prefix.len())
            .filter_map(|i| self.instruction(i).cloned())
            .collect()
    }

    pub(super) fn input(&self) -> Option<PredicateBinding> {
        match (self.sites.removed, &self.op.instruction) {
            (Some(member), I::PermissionDetach { parent, .. }) if *parent == member.permission => {
                Some(member)
            }
            (None, I::PermissionMove { source, .. }) => Some(PredicateBinding {
                pointer: self.sites.root.pointer,
                permission: *source,
            }),
            _ => None,
        }
    }

    // The constructor proof supplies the two original carriers. On a miss
    // they are the very same owner. A comparison never supplies a token.
    pub(super) fn apply(
        &self,
        mut state: ResourceState,
        memory: &VirMemorySchema,
        head: &HeadCarrier,
        returned: &HeadCarrier,
    ) -> Option<ResourceState> {
        let root = self.sites.root;
        if state.value(root.pointer) != Some(&AbstractValue::Pointer(head.pointer))
            || state.value(root.permission).is_some()
            || [head, returned].iter().any(|h| {
                h.permission.availability() != PermissionAvailability::Available
                    || h.permission.provenance() != AbstractProvenance::Known(h.allocation)
                    || h.pointer.provenance() != h.permission.provenance()
            })
        {
            return None;
        }
        let reserved = AbstractValue::Permission(
            head.permission
                .with_availability(PermissionAvailability::Consumed),
        );
        match (&self.op.instruction, self.sites.removed) {
            (
                I::PermissionDetach {
                    parent,
                    pointer,
                    result,
                },
                Some(member),
            ) if *parent == member.permission
                && *pointer == root.pointer
                && result.id == root.permission
                && head.allocation != returned.allocation =>
            {
                if state.value(member.pointer) != Some(&AbstractValue::Pointer(returned.pointer))
                    || state.value(member.permission)
                        != Some(&AbstractValue::Permission(returned.permission))
                {
                    return None;
                }
                state.define_value(root.permission, reserved).ok()?;
            }
            (I::PermissionMove { source, result }, None)
                if result.id == root.permission
                    && returned.allocation == head.allocation
                    && returned.permission == head.permission
                    && returned.pointer == head.pointer =>
            {
                if state.value(*source) != Some(&AbstractValue::Permission(head.permission)) {
                    return None;
                }
                state =
                    unpack::execute(&state, memory, std::slice::from_ref(self.op.as_ref())).ok()?;
                let actual = state.value_mut(root.permission)?;
                if *actual != AbstractValue::Permission(head.permission) {
                    return None;
                }
                *actual = reserved;
            }
            _ => return None,
        }
        Some(state)
    }

    pub(in crate::verifier::resource::inductive::extraction) fn permits(
        &self,
        state: &ResourceState,
        reservation: &Reservation,
        comparison: (VirLocation, bool),
        next: usize,
        site: VirLocation,
        op: &I,
    ) -> Option<()> {
        let (at, expected) = self.instruction(next)?;
        if *at != site || expected != op {
            return None;
        }
        let live = reservation.live(state)?;
        let (head, returned) = reservation.carriers()?;
        let address = |id| match state.value(id)? {
            AbstractValue::Pointer(p) => Some(*p),
            _ => None,
        };
        match *op {
            I::PermissionMove { source, result } => {
                (source == live && state.value(result.id).is_none()).then_some(())
            }
            I::RawAddress {
                base,
                source_permission,
                ..
            } => (source_permission == live && address(base)? == returned.pointer).then_some(()),
            I::PointerCompare {
                left,
                right,
                predicate,
                ..
            } => {
                // Equal addresses do not identify the SSA definition. Trace
                // the actual raw operand back to the still-live carrier.
                let (raw, base, source) = (0..next)
                    .rev()
                    .map_while(|i| self.instruction(i))
                    .find_map(|(_, i)| match i {
                        I::RawAddress {
                            result,
                            base,
                            source_permission,
                            ..
                        } if result.id == left || result.id == right => {
                            Some((result.id, *base, *source_permission))
                        }
                        _ => None,
                    })?;
                let old = if left == raw { right } else { left };
                if source != live
                    || address(base)? != returned.pointer
                    || address(raw)? != returned.pointer
                    || address(old)? != head.pointer
                {
                    return None;
                }
                let equal = current_address_equality(state, address(raw)?, address(old)?)?;
                let truth = match predicate {
                    VirIntegerPredicate::Equal => equal,
                    VirIntegerPredicate::NotEqual => !equal,
                    _ => return None,
                };
                (comparison == (site, truth) && equal == self.sites.removed.is_none()).then_some(())
            }
            I::Constant {
                value: VirConstant::Bool(_),
                ..
            } => Some(()),
            _ => None,
        }
    }

    pub(in crate::verifier::resource::inductive::extraction) fn consume(
        &self,
        state: ResourceState,
        site: VirLocation,
        op: &I,
        reservation: &Reservation,
        holder: PredicateHolder,
        budget: &mut LogicBudget,
    ) -> Option<ResourceState> {
        if site != self.sites.location || op != &self.op.instruction {
            return None;
        }
        if reservation.live(&state)? != self.input()?.permission {
            return None;
        }
        let (head, returned) = reservation.carriers()?;
        let mut out = self.apply(state, reservation.memory()?, head, returned)?;
        reservation.install(&mut out, holder, &self.sites, budget)?;
        Some(out)
    }
}

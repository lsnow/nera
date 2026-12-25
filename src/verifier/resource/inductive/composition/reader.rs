//! Selection of a packed, imported or rebuilt root for a call. On a read only the
//! root changes ABI coordinates; a child is never materialized by this step.
use super::*;
use step::HeadCarrier;
#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive) struct Selection {
    pub members: Vec<(PredicateHolder, InductiveInstanceId, AbstractAllocationId)>,
    pub head: HeadCarrier,
}

impl Selection {
    pub(in crate::verifier::resource::inductive) fn prepare(
        caller: &ResourceState,
        memory: &VirMemorySchema,
        definition: &InductiveResourceDefinition,
        parameters: &[VirValue],
        binding: PredicateBinding,
        budget: &mut LogicBudget,
    ) -> Result<Self, E> {
        let holder = PredicateHolder(binding.pointer.get());
        let root = caller.predicates.compositions.get(&holder).ok_or(BAD)?;
        if root.memory.as_ref() != memory
            || root.declaration.as_ref() != definition
            || definition.body.step.children.len() < 2
            || root.binding != Some(binding)
            || parameters.len() != definition.body.parameters.len()
            || parameters.first().is_none_or(|v| v.id != binding.pointer)
        {
            return Err(BAD);
        }
        let args = parameters
            .iter()
            .zip(&definition.body.parameters)
            .map(|(v, p)| actual(caller, *v, p.ty).map_err(E::from))
            .collect::<Result<Vec<_>, _>>()?;
        if !root.matches_actuals(caller, &args)? {
            return Err(BAD);
        }
        Self::select(caller, holder, budget)
    }
    pub(super) fn select(
        state: &ResourceState,
        holder: PredicateHolder,
        budget: &mut LogicBudget,
    ) -> Result<Self, E> {
        factory::check_packed(state, budget)?;
        let nodes = &state.predicates.compositions;
        let root = nodes.get(&holder).ok_or(BAD)?;
        if !root.whole_root() {
            return Err(E::OpenBoundary);
        }
        let mut todo = vec![holder];
        let mut members = Vec::new();
        while let Some(h) = todo.pop() {
            budget.charge(1).map_err(|_| E::Budget)?;
            let node = nodes.get(&h).ok_or(BAD)?;
            // Imported descendants may lack a local binding. Reassembled
            // ones keep their consumed SSA; audit has checked both forms.
            if h == holder && node.binding.is_none() {
                return Err(BAD);
            }
            members.push((h, node.id, node.allocation));
            todo.extend(
                node.children
                    .iter()
                    .rev()
                    .filter_map(|edge| edge.target.map(|t| t.0)),
            );
        }
        Ok(Self {
            members,
            head: HeadCarrier {
                allocation: root.allocation,
                binding: root.binding,
                storage: None,
                borrowing: None,
                pointer: root.pointer,
                permission: root.permission,
            },
        })
    }
    pub(in crate::verifier::resource::inductive) fn resume(
        self,
        state: &ResourceState,
        holder: PredicateHolder,
        result: PredicateBinding,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, E> {
        let dest = PredicateHolder(result.pointer.get());
        if state.predicates.contains(&dest) || self != Self::select(state, holder, budget)? {
            return Err(BAD);
        }
        let mut next = state.transition_candidate();
        let mut root = next.predicates.compositions.remove(&holder).ok_or(BAD)?;
        next.define_value(result.pointer, AbstractValue::Pointer(root.pointer))
            .map_err(|_| BAD)?;
        next.define_value(
            result.permission,
            AbstractValue::Permission(
                root.permission
                    .with_availability(PermissionAvailability::Consumed),
            ),
        )
        .map_err(|_| BAD)?;
        root.descent = Default::default();
        if root.frozen.is_none() {
            let first = root.arguments.first_mut().ok_or(BAD)?;
            if *first != self.head.binding.ok_or(BAD)?.pointer {
                return Err(BAD);
            }
            *first = result.pointer;
        }
        root.binding = Some(result);
        next.predicates.compositions.insert(dest, root);
        factory::check_packed(&next, budget)?;
        Ok(next)
    }
}

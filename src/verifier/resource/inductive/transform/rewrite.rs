//! Staging for identity-replacing rewrites. Only this module sees the mutable
//! candidate. The outer rule can rebuild a checked path, not mutate the heap.
use super::*;

pub(super) struct PackageRewrite<'a, const N: usize> {
    path: &'a CheckedDecomposition<'a>,
    candidate: ResourceState,
    destinations: [PredicateHolder; N],
    first_fresh: u64,
}

impl<'a, const N: usize> PackageRewrite<'a, N> {
    pub(super) fn prepare<const I: usize>(
        sources: [PackageSelection; I],
        destinations: [PredicateHolder; N],
        path: &'a CheckedDecomposition<'a>,
        budget: &mut LogicBudget,
    ) -> Result<Self, InductiveCheckError> {
        let input = path.input();
        for (i, source) in sources.iter().enumerate() {
            if input
                .inductive_predicate_instance(source.holder)
                .map(InductiveInstance::id)
                != Some(source.instance)
                || sources[..i].iter().any(|s| s.instance == source.instance)
            {
                return Err(invalid());
            }
        }
        if sources.first().map(|s| s.instance) != Some(path.whole()) {
            return Err(invalid());
        }
        crate::verifier::resource::transition::check_holder_frame(
            &input.predicates,
            &sources.map(|s| s.holder),
            &destinations,
        )
        .map_err(InductiveCheckError::Resource)?;
        // A visible tail may still be reserved by an open parent. Replacing its
        // identity would invalidate refold/cleanup, so it is not a free input.
        for record in input
            .predicates
            .inductive
            .values()
            .chain(input.predicates.sealed_inductive.values())
        {
            charge(budget, 1)?;
            if record.id.0 >= input.next_predicate_scope {
                return Err(invalid());
            }
            if record
                .construction
                .step()
                .is_some_and(|step| sources.iter().any(|s| s.instance == step.tail))
            {
                return Err(InductiveCheckError::Resource(
                    PredicateError::OutstandingCleanup,
                ));
            }
        }
        let mut output = input.transition_candidate();
        for source in sources {
            output.predicates.inductive.remove(&source.holder);
        }
        // The visible roots have just been consumed. Retire exactly the sealed
        // prefix through the cut. Descendants below the cut remain in the frame.
        for record in path
            .prefix
            .iter()
            .copied()
            .chain(std::iter::once(path.suffix))
        {
            if record.id != path.whole()
                && output
                    .predicates
                    .sealed_inductive
                    .remove(&record.id)
                    .is_none()
            {
                return Err(invalid());
            }
        }
        Ok(Self {
            path,
            candidate: output,
            destinations,
            first_fresh: input.next_predicate_scope,
        })
    }

    pub(super) fn fresh(&mut self) -> Result<InductiveInstanceId, InductiveCheckError> {
        let output = &mut self.candidate;
        let id = InductiveInstanceId(output.next_predicate_scope);
        output.next_predicate_scope = output
            .next_predicate_scope
            .checked_add(1)
            .ok_or(InductiveCheckError::Resource(PredicateError::Budget))?;
        if output.predicates.sealed_inductive.contains_key(&id)
            || output.predicates.inductive.values().any(|i| i.id == id)
        {
            return Err(invalid());
        }
        Ok(id)
    }

    pub(super) fn rebuild(
        &mut self,
        mut tail: InductiveInstance,
        target: &[Argument],
        shape: &SegmentShape<VirMemoryAccess>,
        budget: &mut LogicBudget,
    ) -> Result<InductiveInstance, InductiveCheckError> {
        for record in self.path.prefix.iter().rev() {
            charge(budget, 1)?;
            let mut parent = (*record).clone();
            parent.id = self.fresh()?;
            parent.arguments[shape.end] = target[shape.end].clone();
            if let Some((_, last)) = shape.predecessor {
                parent.arguments[last] = target[last].clone();
            }
            parent.construction.step_mut().ok_or_else(invalid)?.tail = tail.id;
            if self
                .candidate
                .predicates
                .sealed_inductive
                .insert(tail.id, tail)
                .is_some()
            {
                return Err(invalid());
            }
            tail = parent;
        }
        Ok(tail)
    }

    /// Arity is fixed by the checked frame. Install every root before auditing
    /// any of them, so cross-output overlap is visible to the decomposition check.
    pub(super) fn finish(
        mut self,
        outputs: [(InductiveInstance, InductiveInstanceId); N],
        module: u32,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        let checks = outputs.each_ref().map(|(record, cut)| (record.id, *cut));
        for (i, (holder, (record, _))) in self.destinations.into_iter().zip(outputs).enumerate() {
            if !(self.first_fresh..self.candidate.next_predicate_scope).contains(&record.id.0)
                || checks[..i].iter().any(|(id, _)| *id == record.id)
                || self
                    .candidate
                    .predicates
                    .sealed_inductive
                    .contains_key(&record.id)
                || self.candidate.predicates.contains(&holder)
            {
                return Err(invalid());
            }
            self.candidate.predicates.inductive.insert(holder, record);
        }
        for (holder, (instance, cut)) in self.destinations.into_iter().zip(checks) {
            audit(&self.candidate, holder, instance, cut, module, budget)?;
        }
        Ok(self.candidate)
    }
}

fn audit(
    state: &ResourceState,
    holder: PredicateHolder,
    instance: InductiveInstanceId,
    cut: InductiveInstanceId,
    module: u32,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    check_decomposition(
        state,
        DecompositionRequest {
            holder,
            instance,
            cut,
            module,
        },
        budget,
    )?;
    Ok(())
}

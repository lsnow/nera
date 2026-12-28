//! Admission for the existing finite syntax. Detect a changed arity, then
//! discharge a single physical product, never two sequential permissions.
use super::*;

type Fold = (PredicateHolder, PredicateDefinition, Vec<PredicateBinding>);
impl ResourceState {
    pub(in crate::verifier) fn open_arity(&self, holder: PredicateHolder) -> Option<usize> {
        let p = self.predicates.finite.get(&holder)?;
        (!p.folded && p.definition.plain_link_group()).then_some(p.resources.len())
    }

    pub(in crate::verifier) fn fold_product(
        &self,
        memory: &VirMemorySchema,
        folds: &[Fold],
        b: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        use PredicateError::*;
        let (holder, _, args) = folds.first().ok_or(InvalidBinding)?;
        let old = self.predicates.finite.get(holder).ok_or(MissingHolder)?;
        let def = &old.definition;
        let ty = def.linked_types.first().ok_or(InvalidDefinition)?;
        let shape = def.resources.first().ok_or(InvalidDefinition)?;
        let compatible = |p: &PredicateDefinition| {
            p.module == def.module
                && p.linked_types.iter().all(|t| t == ty)
                && p.resources.iter().all(|s| s == shape)
        };
        let mut selected = BTreeSet::new();
        let mut spend = |n| b.charge(n).map_err(|_| Budget);
        let mut carriers = BTreeSet::new();
        for (_, _, bindings) in folds {
            spend(1 + bindings.len())?;
            carriers.extend(bindings.iter().map(|x| x.permission));
        }
        for (&h, p) in &self.predicates.finite {
            spend(1 + p.resources.len())?;
            if p.resources
                .iter()
                .any(|r| r.carrier.is_some_and(|v| carriers.contains(&v)))
            {
                if !compatible(&p.definition) {
                    return Err(WrongDeclaration);
                }
                selected.insert(h);
            }
        }
        if !matches!((selected.len(), folds.len()), (1, 2) | (2, 1))
            || !selected.contains(holder)
            || old.resources.first().and_then(|r| r.carrier)
                != Some(args.first().ok_or(InvalidBinding)?.permission)
            || !folds
                .iter()
                .all(|(h, p, _)| compatible(p) && (h == holder || !self.predicates.contains(h)))
        {
            return Err(InvalidBinding);
        }
        if folds.iter().map(|(_, _, args)| args.len()).sum::<usize>() > MAX_PREDICATE_RESOURCES {
            return Err(Budget);
        }
        let reject = |e| {
            if e == Failure::Budget {
                Budget
            } else {
                OutstandingCleanup
            }
        };
        let (next, premise) = self
            .rebuild_product(memory, &selected, folds, 0, b)
            .map_err(reject)?;
        // Cut out only the participating authorities. Check the complete
        // residual state, including unselected open groups and loan records.
        let mut expected = self.transition_candidate();
        for h in selected {
            expected.predicates.finite.remove(&h);
        }
        for (h, _, _) in folds {
            let record = next.predicates.finite.get(h).ok_or(MissingHolder)?;
            expected.predicates.finite.insert(*h, record.clone());
        }
        for v in carriers {
            let Some(AbstractValue::Permission(p)) = expected.value_mut(v) else {
                return Err(MissingAuthority);
            };
            p.mark_consumed();
        }
        if expected != next {
            return Err(OutstandingCleanup);
        }
        premise
            .apply(&mut premise.input.clone(), &premise.required, b)
            .map_err(reject)?;
        Ok(next)
    }
}

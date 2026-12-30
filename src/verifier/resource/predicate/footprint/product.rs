//! A run of folds can discharge one connected product of named opens.
//! The proposed boundary is not evidence for any of its inputs or outputs.
use super::*;

type Fold = (PredicateHolder, PredicateDefinition, Vec<PredicateBinding>);
impl ResourceState {
    /// Propose the shortest prefix covering all touched groups. A single
    /// named link refold is a product too. A fresh fold has no input group.
    /// An incomplete prefix still goes to the checker; never try smaller cuts
    /// after rejection. Look only at the contiguous folds at this site.
    pub(in crate::verifier) fn fold_prefix<'a>(
        &self,
        run: impl Iterator<Item = &'a [crate::VirPredicateBinding]>,
    ) -> Option<usize> {
        let mut touched = BTreeSet::new();
        let mut pending = BTreeSet::new();
        let mut width = 0;
        let mut leaves = 0;
        for bindings in run {
            width += 1;
            leaves += bindings.len();
            if leaves > MAX_PREDICATE_RESOURCES || bindings.is_empty() {
                break;
            }
            for arg in bindings {
                let key = arg.permission;
                if let Some((holder, p)) = self.predicates.finite.iter().find(|(_, p)| {
                    !p.folded
                        && p.definition.plain_link_group()
                        && p.resources.iter().any(|r| r.carrier == Some(key))
                }) && touched.insert(*holder)
                {
                    pending.extend(p.resources.iter().filter_map(|r| r.carrier));
                }
                pending.remove(&key);
            }
            if pending.is_empty() {
                return (!touched.is_empty()).then_some(width);
            }
        }
        (width != 0).then_some(width)
    }

    /// Check one component independently of prefix discovery. The actual
    /// permission/owner bijection is established by rebuild_product below.
    pub(super) fn fold_domain(
        &self,
        folds: &[Fold],
        b: &mut LogicBudget,
    ) -> Result<BTreeSet<PredicateHolder>, PredicateError> {
        use PredicateError::*;
        let (_, def, _) = folds.first().ok_or(InvalidBinding)?;
        let mut declarations = BTreeMap::new();
        let compatible = |p: &PredicateDefinition| {
            p.module == def.module
                && p.plain_link_group()
                && p.linked_types.len() == p.resources.len()
        };
        let mut selected = BTreeSet::new();
        let mut spend = |n| b.charge(n).map_err(|_| Budget);
        let mut carriers = BTreeMap::new();
        let mut anchored = false;
        for (index, (h, p, bindings)) in folds.iter().enumerate() {
            spend(1 + bindings.len())?;
            if !compatible(p) || bindings.is_empty() || bindings.len() != p.resources.len() {
                return Err(InvalidBinding);
            }
            if declarations.insert(p.id, p).is_some_and(|prior| prior != p) {
                return Err(WrongDeclaration);
            }
            // A reused local name still denotes its own first owner. It
            // need not occur first in the run. No unrelated holder is freed.
            if self.predicates.contains(h) {
                let old = self.predicates.finite.get(h).ok_or(HolderOccupied)?;
                if old.resources.first().and_then(|r| r.carrier) != Some(bindings[0].permission) {
                    return Err(InvalidBinding);
                }
                anchored = true;
            }
            // Type and required initialization belong to this exact carrier,
            // not the first field of the first output or its byte size.
            for (slot, arg) in bindings.iter().enumerate() {
                if carriers.insert(arg.permission, (index, slot)).is_some() {
                    return Err(AliasedAuthority);
                }
                if carriers.len() > MAX_PREDICATE_RESOURCES {
                    return Err(Budget);
                }
            }
        }
        // Connect outputs sharing a source. An unrelated frame must not be
        // smuggled into a larger transaction, even with perfect coverage.
        let mut edges = vec![vec![]; folds.len()];
        for (&h, p) in &self.predicates.finite {
            spend(1 + p.resources.len())?;
            let mut uses = p
                .resources
                .iter()
                .enumerate()
                .filter_map(|(i, r)| Some((i, *carriers.get(&r.carrier?)?)))
                .peekable();
            let Some(&(_, (first, _))) = uses.peek() else {
                continue;
            };
            let old = &p.definition;
            if !compatible(old)
                || declarations
                    .insert(old.id, old)
                    .is_some_and(|prior| prior != old)
            {
                return Err(WrongDeclaration);
            }
            selected.insert(h);
            for (source, (other, slot)) in uses {
                let target = &folds[other].1;
                if old.linked_types.get(source) != Some(&target.linked_types[slot])
                    || old.resources.get(source) != Some(&target.resources[slot])
                {
                    return Err(WrongDeclaration);
                }
                if first != other {
                    edges[first].push(other);
                    edges[other].push(first);
                }
            }
        }
        let mut stack = vec![0];
        let mut reached = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if reached.insert(i) {
                spend(1 + edges[i].len())?;
                stack.extend(&edges[i]);
            }
        }
        if !anchored || reached.len() != folds.len() {
            return Err(InvalidBinding);
        }
        Ok(selected)
    }

    pub(in crate::verifier) fn fold_product(
        &self,
        memory: &VirMemorySchema,
        folds: &[Fold],
        b: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        use PredicateError::*;
        let selected = self.fold_domain(folds, b)?;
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
        for arg in folds.iter().flat_map(|(_, _, args)| args) {
            let Some(AbstractValue::Permission(p)) = expected.value_mut(arg.permission) else {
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

//! Atomic 1:2 and 2:1 changes of a plain linked ownership group. An output
//! can only redistribute the exact whole carriers of the participating opens.
//! Neither a raw equality nor equal input/output cardinalities establish this.
use super::*;

type Fold = (PredicateHolder, PredicateDefinition, Vec<PredicateBinding>);

impl ResourceState {
    pub(in crate::verifier) fn link_partition_width(
        &self,
        anchor: PredicateHolder,
        count: usize,
    ) -> Option<usize> {
        let old = self.predicates.finite.get(&anchor)?;
        (!old.folded && old.definition.plain_link_group() && old.resources.len() != count)
            .then_some(if count < old.resources.len() { 2 } else { 1 })
    }

    pub(in crate::verifier) fn repartition_links(
        &self,
        folds: &[Fold],
    ) -> Result<Self, PredicateError> {
        use PredicateError::*;
        let (anchor, _, first) = folds.first().ok_or(InvalidBinding)?;
        if self.link_partition_width(*anchor, first.len()) != Some(folds.len()) {
            return Err(InvalidBinding);
        }
        let original = &self.predicates.finite[anchor];
        let def = &original.definition;
        let ty = def.linked_types.first().ok_or(InvalidDefinition)?;
        let shape = def.resources.first().ok_or(InvalidDefinition)?;
        let compatible = |p: &PredicateDefinition| {
            p.module == def.module
                && p.plain_link_group()
                && p.linked_types.iter().all(|t| t == ty)
                && p.resources.iter().all(|s| s == shape)
        };
        let mut claims = BTreeSet::new();
        let mut destinations = BTreeSet::new();
        for (holder, p, bindings) in folds {
            if !destinations.insert(*holder)
                || !compatible(p)
                || p.resources.len() != bindings.len()
                || bindings.is_empty()
            {
                return Err(InvalidBinding);
            }
            for b in bindings {
                if !claims.insert(b.permission) {
                    return Err(AliasedAuthority);
                }
            }
        }
        if claims.len() > MAX_PREDICATE_RESOURCES {
            return Err(Budget);
        }
        // Select groups by actual SSA carriers. A partial overlap requires the
        // entire old group; no extra, dead or unclaimed member may be dropped.
        let mut sources = BTreeSet::new();
        let mut members = BTreeMap::new();
        for (&holder, old) in &self.predicates.finite {
            if !old
                .resources
                .iter()
                .any(|r| r.carrier.is_some_and(|c| claims.contains(&c)))
            {
                continue;
            }
            if !old.can_relink_to(&old.definition)
                || !compatible(&old.definition)
                || old.opening_action.is_none()
            {
                return Err(WrongDeclaration);
            }
            sources.insert(holder);
            for r in &old.resources {
                let owner = r.carrier.ok_or(MissingAuthority)?;
                if r.storage.is_some()
                    || r.permission.authority() != PermissionAuthority::Owner
                    || !claims.contains(&owner)
                    || members.insert(owner, r).is_some()
                {
                    return Err(OutstandingCleanup);
                }
            }
        }
        if !sources.contains(anchor)
            || sources.len() + folds.len() != 3
            || members.len() != claims.len()
            || original.resources[0].carrier != Some(first[0].permission)
            || destinations
                .iter()
                .any(|h| h != anchor && self.predicates.contains(h))
        {
            return Err(OutstandingCleanup);
        }
        let mut next = self.clone();
        for holder in sources {
            next.predicates.finite.remove(&holder);
        }
        for (holder, p, bindings) in folds {
            // Run normal fold and evidence checks, including permissions,
            // aliasing, initialization, loans and every post-write link.
            let effect = PredicateEffect::Fold {
                holder: *holder,
                bindings: bindings.clone(),
            };
            let proof = transfer_predicate(&next, p, def.module, &effect)?;
            check_predicate_evidence(&next, &proof)?;
            next = proof.output;
            let output = next.predicates.finite.get(holder).ok_or(MissingHolder)?;
            for r in &output.resources {
                if members.remove(&r.carrier.ok_or(MissingAuthority)?) != Some(r) {
                    return Err(OutstandingCleanup);
                }
            }
        }
        if !members.is_empty() {
            return Err(OutstandingCleanup);
        }
        Ok(next)
    }
}

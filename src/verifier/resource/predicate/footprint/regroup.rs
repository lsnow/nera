//! Separate all direct, open leaves and fold the declared products anew.
//! No partition width, head convention, container or input order here.
use super::*;
use Failure as E;
use algebra::{Boundary, Flow, ResourceDelta, physical::Premise};

type Fold = (PredicateHolder, PredicateDefinition, Vec<PredicateBinding>);
impl ResourceState {
    /// Replay the product independently of the frozen endpoint.
    pub(in crate::verifier) fn regroup(
        &self,
        memory: &VirMemorySchema,
        folds: &[Fold],
        expected: &Self,
        ordinal: usize,
        b: &mut LogicBudget,
    ) -> Result<Premise, E> {
        // This standalone target describes the whole direct state. The
        // production cut also accepts an independently preserved frame.
        let ledger = &self.predicates;
        if ledger.len() != ledger.finite.len()
            || !ledger.sealed_inductive.is_empty()
            || ledger.extraction.is_some()
        {
            return Err(E::Unsupported);
        }
        // A single proof point cannot combine independent transactions at
        // one instruction, even if their final product would be identical.
        let sources = self.fold_domain(folds, b).map_err(|e| match e {
            PredicateError::Budget => E::Budget,
            _ => E::Storage,
        })?;
        if sources.len() != ledger.finite.len() {
            return Err(E::Unsupported);
        }
        let (rebuilt, mut premise) = self.rebuild_product(memory, &sources, folds, ordinal, b)?;
        self.check_complete(&mut premise.input, b)?;
        rebuilt.check_complete(&mut premise.output, b)?;
        if &rebuilt != expected {
            return Err(E::Effect);
        }
        Ok(premise)
    }

    pub(in crate::verifier::resource::predicate) fn rebuild_product(
        &self,
        memory: &VirMemorySchema,
        sources: &BTreeSet<PredicateHolder>,
        folds: &[Fold],
        ordinal: usize,
        b: &mut LogicBudget,
    ) -> Result<(Self, Premise), E> {
        let mut bindings = BTreeMap::new();
        let mut destinations = BTreeSet::new();
        for (holder, def, args) in folds {
            algebra::charge(b, 1 + args.len())?;
            if !destinations.insert(*holder)
                || !def.plain_link_group()
                || args.is_empty()
                || args.len() != def.resources.len()
            {
                return Err(E::Storage);
            }
            for &arg in args {
                if bindings.insert(arg.permission, arg).is_some() {
                    return Err(E::Storage);
                }
            }
        }
        let input = self.direct_product(memory, sources, &bindings, false, b)?;
        // Only a refold of the same single group may describe partially
        // initialized storage. Regrouping requires full initialization of
        // every original. The fold itself cannot write any allocation.
        if sources.len() != 1 || *sources != destinations {
            for &id in input.owners.keys() {
                whole::check_node_initialized(self, id).map_err(|_| E::Source(id))?;
            }
        }
        let mut rebuilt = self.transition_candidate();
        for h in sources {
            rebuilt.predicates.finite.remove(h);
        }
        for (holder, def, args) in folds {
            let effect = PredicateEffect::Fold {
                holder: *holder,
                bindings: args.clone(),
            };
            let proof =
                transfer_predicate(&rebuilt, def, def.module, &effect).map_err(|_| E::Storage)?;
            check_predicate_evidence(&rebuilt, &proof).map_err(|_| E::Effect)?;
            rebuilt = proof.output;
        }
        let output = rebuilt.direct_product(memory, &destinations, &bindings, true, b)?;
        let mut flows = Vec::new();
        for (&source, owner) in &input.owners {
            let new = output.owners.get(&source).ok_or(E::Source(source))?;
            if new.carrier != owner.carrier {
                return Err(E::Destination(source));
            }
            flows.push(Flow {
                source,
                destination: Some(new.clone()),
            });
        }
        let required = ResourceDelta {
            flows,
            frame: BTreeSet::new(),
            accesses: vec![],
            returned_buffers: BTreeMap::new(),
            invalidated: BTreeSet::new(),
        };
        Ok((
            rebuilt,
            Premise {
                at: Boundary::Local(ordinal),
                input,
                output,
                required,
                released: BTreeSet::new(),
            },
        ))
    }

    fn direct_product(
        &self,
        memory: &VirMemorySchema,
        holders: &BTreeSet<PredicateHolder>,
        bindings: &BTreeMap<VirValueId, PredicateBinding>,
        closed: bool,
        b: &mut LogicBudget,
    ) -> Result<ResourceFootprint, E> {
        if holders.is_empty() {
            return Err(E::Unsupported);
        }
        let mut out = ResourceFootprint::default();
        let mut used = BTreeSet::new();
        for &holder in holders {
            let p = self.predicates.finite.get(&holder).ok_or(E::Storage)?;
            algebra::charge(b, 1 + p.resources.len())?;
            if p.folded != closed
                || p.resources.is_empty()
                || p.resources.len() != p.definition.resources.len()
                || !p.definition.plain_link_group()
                || p.logic_scope.is_some()
                || p.dropping
                || !p.borrowed_by.is_empty()
                || if closed {
                    !self.predicate_representation_valid(p)
                } else {
                    p.opening_action.is_none()
                }
            {
                return Err(E::Storage);
            }
            for (index, r) in p.resources.iter().enumerate() {
                let id = r.allocation;
                let ssa = r.carrier.ok_or(E::Source(id))?;
                let &arg = bindings.get(&ssa).ok_or(E::Source(id))?;
                let element = r.pointer.memory_access().ok_or(E::Storage)?;
                let status = if closed {
                    PermissionAvailability::Consumed
                } else {
                    PermissionAvailability::Available
                };
                if r.storage.is_some()
                    || p.definition.linked_types.get(index) != Some(&element)
                    || !used.insert(ssa)
                    || self.value(arg.pointer) != Some(&AbstractValue::Pointer(r.pointer))
                    || self.value(ssa)
                        != Some(&AbstractValue::Permission(
                            r.permission.with_availability(status),
                        ))
                    || whole::check_node_owner(
                        self,
                        memory,
                        element,
                        r.pointer,
                        r.permission,
                        PermissionAvailability::Available,
                    ) != Ok(id)
                    || whole::check_exclusive(self, id, Some(arg), r.pointer).is_err()
                {
                    return Err(E::Source(id));
                }
                // In particular a partial refold may not silently lose an
                // initialized field. No fold writes allocation contents.
                let allocation = self.allocation(id).ok_or(E::Source(id))?;
                if !p.definition.resources[index].holds(allocation) {
                    return Err(E::Source(id));
                }
                let AbstractByteRange::Exact(bytes) = r.permission.range() else {
                    return Err(E::Range(id));
                };
                let seal = Seal::Finite {
                    module: p.definition.module,
                    holder,
                    predicate: p.definition.id,
                    index,
                };
                out.insert(
                    id,
                    Owner {
                        element,
                        bytes,
                        carrier: Carrier::Direct(arg),
                        seal,
                        groups: BTreeMap::new(),
                    },
                )?;
            }
        }
        if used.len() != bindings.len() {
            return Err(E::Storage);
        }
        Ok(out)
    }

    fn check_complete(&self, out: &mut ResourceFootprint, b: &mut LogicBudget) -> Result<(), E> {
        for (&id, a) in self.allocations() {
            // This standalone proof still promises fully initialized leaves,
            // including when the concrete program only refolds one group.
            if out.owners.contains_key(&id) {
                whole::check_node_initialized(self, id).map_err(|_| E::Source(id))?;
            } else if a.ownership() != OwnershipState::Unowned {
                return Err(E::Source(id));
            }
        }
        out.loans_from(self, b)
    }
}

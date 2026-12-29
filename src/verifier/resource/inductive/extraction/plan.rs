//! Frozen constructor routes. A route records the actual, ordered stores
//! justified by one body proof. It contains neither heap values nor tokens.
use super::*;
use crate::{VirBasicBlock, predicate_logic::delivery::word::Cut};
use std::sync::Arc;
use step::Node;

// (write, original operand, declaration field), in instruction order.
pub(super) type Access = (bool, Node, VirFieldId);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Store {
    pub(super) block: VirBlockId,
    pub(super) index: usize,
    pub(super) owner: Node,
    pub(super) address: Option<Node>,
}

impl Store {
    // Called only after Frame::apply checked the actual write, its live
    // permission, the field and the corresponding product equation.
    pub(super) fn capture(frame: &Frame, b: &VirBasicBlock, index: usize) -> Option<Self> {
        let I::Write {
            pointer,
            permission,
            value,
            ..
        } = b.instructions.get(index)?.instruction
        else {
            return None;
        };
        let I::FieldAddress {
            result,
            base,
            field,
            ..
        } = b.instructions.get(index.checked_sub(1)?)?.instruction
        else {
            return None;
        };
        let Term::Address(owner) = frame.get(base)? else {
            return None;
        };
        if result.id != pointer
            || frame.get(pointer) != Some(Term::Field(owner, field))
            || frame.get(permission) != Some(Term::Owner(owner))
        {
            return None;
        }
        let address = match frame.get(value)? {
            Term::Address(n) => Some(n),
            Term::Null => None,
            _ => return None,
        };
        Some(Self {
            block: b.id,
            index,
            owner,
            address,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Route<K> {
    pub guard: K,
    pub join: Option<Cut>,
    pub returned: Node,
    pub probe: Option<selector::Probe>,
    pub exit: VirBlockId,
    pub blocks: Vec<VirBlockId>,
    pub accesses: Vec<Access>,
    pub stores: Vec<Store>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Plan<K> {
    body: Arc<VirFunction>,
    routes: Vec<Route<K>>,
    effects: SummaryEffects,
    // Retain the original all-branches budget ceiling on every use, even
    // though we no longer re-run the proof search on each application.
    cost: usize,
}

impl<K: Copy + Eq> Plan<K> {
    pub(super) fn new(
        body: &VirFunction,
        routes: Vec<Route<K>>,
        effects: &SummaryEffects,
        cost: usize,
    ) -> Self {
        Self {
            body: Arc::new(body.clone()),
            routes,
            effects: effects.clone(),
            cost,
        }
    }

    pub(in crate::verifier) fn matches(
        &self,
        f: &VirFunction,
        exits: &[(K, VirBlockId)],
        effects: &SummaryEffects,
    ) -> bool {
        self.body.as_ref() == f
            && self.effects == *effects
            && self
                .routes
                .iter()
                .map(|r| (r.guard, r.exit))
                .eq(exits.iter().copied())
    }

    // Count actual visits separately even when both pre-states compare
    // equal. Reconstruct the effects from typed physical accesses, not
    // from the walker's symbolic field set or a number of writes.
    pub(in crate::verifier) fn observed(&self, traces: &[Trace]) -> bool {
        if traces.len() != self.routes.len() {
            return false;
        }
        let mut counts = BTreeMap::new();
        let recursive = traces.iter().any(|t| t.cut.is_some());
        let mut reads = vec![];
        let mut writes = vec![];
        let blocks: BTreeMap<_, _> = self.body.blocks.iter().map(|b| (b.id, b)).collect();
        for (r, t) in self.routes.iter().zip(traces) {
            if r.join.is_some() == t.joined.is_empty()
                || Some(r.returned) != t.returned
                || r.stores != t.stores
                || r.accesses.iter().ne(t.accesses.iter().map(|(a, _)| a))
                || r.blocks.len() != t.visits.len()
                || r.blocks.first() != Some(&self.body.entry)
                || r.blocks.last() != Some(&r.exit)
            {
                return false;
            }
            let mut accesses = t.accesses.iter();
            let mut stores = t.stores.iter();
            for (i, (&id, &(actual, ordinal))) in r.blocks.iter().zip(&t.visits).enumerate() {
                let rank = counts.entry(id).or_insert(0usize);
                if id != actual || *rank != ordinal {
                    return false;
                }
                *rank += 1;
                let Some(block) = blocks.get(&id) else {
                    return false;
                };
                let next = r.blocks.get(i + 1).copied();
                let valid = match &block.terminator.terminator {
                    T::Jump { target } => next == Some(target.block),
                    T::Branch {
                        then_target,
                        else_target,
                        ..
                    } => (next == Some(then_target.block)) ^ (next == Some(else_target.block)),
                    T::Return { .. } => next.is_none(),
                };
                if !valid {
                    return false;
                }
                for (index, op) in block.instructions.iter().enumerate() {
                    let write = match op.instruction {
                        I::Write { .. } => true,
                        I::Load { .. } => false,
                        _ => continue,
                    };
                    let Some(((kind, _, _), event)) = accesses.next() else {
                        return false;
                    };
                    if *kind != write
                        || (write && stores.next().map(|s| (s.block, s.index)) != Some((id, index)))
                    {
                        return false;
                    }
                    let events = if write { &mut writes } else { &mut reads };
                    if !events.contains(event) {
                        events.push(event.clone());
                    }
                    if recursive && let ResourceName::Input { parameter, .. } = event.resource {
                        let child = SummaryFootprint {
                            resource: ResourceName::InductiveChild { parameter },
                            range: event.range.clone(),
                        };
                        if !events.contains(&child) {
                            events.push(child);
                        }
                    }
                }
            }
            if accesses.next().is_some() || stores.next().is_some() {
                return false;
            }
        }
        let exact = |recorded: &Knowledge<Vec<SummaryFootprint>>, observed: &[SummaryFootprint]| {
            let Knowledge::Known(events) = recorded else {
                return false;
            };
            events.len() == observed.len() && observed.iter().all(|e| events.contains(e))
        };
        counts.len() == blocks.len()
            && exact(&self.effects.may_read, &reads)
            && exact(&self.effects.may_write, &writes)
    }

    pub(super) fn paths(&self) -> impl Iterator<Item = (K, &[VirBlockId])> {
        self.routes.iter().map(|r| (r.guard, r.blocks.as_slice()))
    }

    pub(super) fn effects(&self) -> &SummaryEffects {
        &self.effects
    }

    pub(super) fn bind(
        &self,
        f: &VirFunction,
        exits: &[(K, VirBlockId)],
        effects: &SummaryEffects,
        budget: &mut LogicBudget,
    ) -> Result<(), Error> {
        charge(budget, self.cost)?;
        if !self.matches(f, exits, effects) {
            return Err(Error::Profile);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(in crate::verifier) fn exchange_guards(&mut self, i: usize, j: usize) {
        let a = self.routes[i].guard;
        self.routes[i].guard = self.routes[j].guard;
        self.routes[j].guard = a;
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_path(&mut self, fault: usize) {
        let route = self.routes.last_mut().unwrap();
        match fault {
            0 => {
                route.blocks.remove(0);
            }
            1 => route.blocks.swap(0, 1),
            2 => {
                route.accesses.remove(0);
            }
            3 => route.accesses[0].1 = Node::Selected,
            4 => route.accesses[0].0 = true,
            _ => route.accesses.swap(0, 1),
        }
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_stores(&mut self, fault: usize) {
        let stores = &mut self
            .routes
            .iter_mut()
            .find(|r| !r.stores.is_empty())
            .unwrap()
            .stores;
        match fault {
            0 => {
                stores.pop();
            }
            1 => stores.swap(0, 1),
            2 => stores[0].owner = Node::Selected,
            3 => stores[0].address = Some(Node::Selected),
            4 => stores[0].index += 1,
            _ => stores.push(stores[0].clone()),
        }
    }

    pub(super) fn route(&self, guard: K) -> Result<(usize, &Route<K>), Error> {
        let mut found = self
            .routes
            .iter()
            .enumerate()
            .filter(|(_, r)| r.guard == guard);
        let (i, r) = found.next().ok_or(Error::Profile)?;
        if found.next().is_some() {
            return Err(Error::Profile);
        }
        Ok((i, r))
    }
}

impl Plan<bool> {
    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_join(&mut self, index: usize, t: &mut Trace, fault: usize) {
        let r = &mut self.routes[index];
        match fault {
            0 => r.join.as_mut().unwrap().left = 0,
            1 => r.join.as_mut().unwrap().middle += 1,
            2 => r.join.as_mut().unwrap().right += 1,
            3 => {
                t.joined.swap(0, 1);
                r.returned = Node::Child;
                t.returned = Some(r.returned);
            }
            4 => {
                t.joined.pop();
            }
            5 => t.joined.push(Node::Child),
            6 => {
                r.stores[0].address = None;
                t.stores = r.stores.clone();
            }
            7 => {
                r.stores[0].owner = if r.stores[0].owner == Node::Root {
                    Node::Child
                } else {
                    Node::Root
                };
                t.stores = r.stores.clone();
            }
            _ => unreachable!(),
        }
    }

    pub(in crate::verifier) fn placement(&self, evidence: usize, suffix: bool) -> Option<Cut> {
        let r = self.routes.get(evidence)?;
        let cut = r.join?;
        let product = step::Boundary::insertion(suffix, cut)?;
        (r.guard == suffix && r.probe.is_none() && product.result == r.returned).then_some(cut)
    }

    // The opaque suffix denotes all remaining original members, not one
    // allocated object. Expand only after binding the actual closed word.
    pub(in crate::verifier) fn expand(&self, evidence: usize, width: usize) -> Option<Cut> {
        let cut = self.placement(evidence, width > 1)?;
        let right = width.checked_sub(cut.left)?;
        ((cut.right == 0) == (right == 0)).then_some(Cut { right, ..cut })
    }

    pub(crate) fn after_root(&self) -> bool {
        self.routes
            .iter()
            .all(|r| r.join.is_some_and(|cut| cut.left == 1))
    }
}

pub(super) struct Selection<'a> {
    pub case: Case,
    pub selected: Option<usize>,
    pub stores: &'a [Store],
}

impl Plan<Case> {
    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_return(
        &mut self,
        index: usize,
        traces: &mut [Trace],
        also_trace: bool,
    ) {
        let r = &mut self.routes[index];
        r.returned = match r.returned {
            Node::Root => Node::Child,
            Node::Child => Node::Selected,
            Node::Selected => Node::Child,
            Node::Rest => unreachable!(),
        };
        if also_trace {
            traces[index].returned = Some(r.returned);
        }
    }

    pub(in crate::verifier) fn equality_selector(&self) -> bool {
        self.probe()
            .is_some_and(|p| p.predicate == VirIntegerPredicate::Equal)
    }

    // Child witnesses are paired by the proven return operand, not by a
    // parent's predicted name for a successful or unsuccessful extraction.
    pub(in crate::verifier) fn child_evidence(&self, detached: bool) -> Option<Vec<usize>> {
        let evidence: Vec<_> = self
            .routes
            .iter()
            .enumerate()
            .filter_map(|(i, r)| {
                (r.guard.has_child() && (r.returned != Node::Root) == detached).then_some(i)
            })
            .collect();
        (!evidence.is_empty()).then_some(evidence)
    }

    pub(super) fn probe(&self) -> Option<selector::Probe> {
        let mut active = None;
        for route in &self.routes {
            if route.probe.is_some() != route.guard.take_here().is_some() {
                return None;
            }
            if let Some(by) = route.probe
                && active.replace(by).is_some_and(|old| old != by)
            {
                return None;
            }
        }
        active
    }

    pub(in crate::verifier) fn observed_selection(
        &self,
        traces: &[Trace],
        abi: &crate::VirAbiSignature,
        memory: &VirMemorySchema,
    ) -> bool {
        let blocks: BTreeMap<_, _> = self.body.blocks.iter().map(|b| (b.id, b)).collect();
        let Some(&[slot]) = abi.parameters().get(1).map(|b| b.parameter_slots()) else {
            return false;
        };
        let Some(source) = blocks
            .get(&self.body.entry)
            .and_then(|b| b.parameters.get(slot as usize))
        else {
            return false;
        };
        self.observed(traces)
            && self.probe().is_some()
            && self.routes.iter().zip(traces).all(|(route, trace)| {
                trace
                    .decision(&blocks, source.id, memory, route.guard, route.probe)
                    .is_some()
            })
    }

    #[cfg(test)]
    pub(in crate::verifier) fn replace_probe(
        &mut self,
        other: &Self,
        traces: &mut [Trace],
        exchange_reads: bool,
    ) {
        let other = other.probe().unwrap();
        assert_ne!(self.probe().unwrap(), other);
        for (route, trace) in self.routes.iter_mut().zip(traces) {
            if route.probe.is_none() {
                continue;
            }
            route.probe = Some(other);
            if exchange_reads {
                let keys = route
                    .accesses
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (write, node, _))| {
                        (!write && *node == Node::Child).then_some(i)
                    })
                    .collect::<Vec<_>>();
                let [_, a, b] = keys.as_slice() else { panic!() };
                route.accesses.swap(*a, *b);
                trace.accesses.swap(*a, *b);
            }
        }
    }

    // Descend the checked guard dependencies. A skipped member defers
    // the parent result; only the terminal local step can expose a write.
    pub(super) fn select(
        &self,
        length: usize,
        mut matches: impl FnMut(usize) -> Result<bool, Error>,
        budget: &mut LogicBudget,
    ) -> Result<Selection<'_>, Error> {
        let invalid = Error::Profile;
        if length == 0 || !Case::covers(self.routes.iter().map(|r| r.guard)) {
            return Err(invalid);
        }
        let mut pending = Vec::new();
        let (mut route, stores, selected) = loop {
            let depth = pending.len();
            let width = length.checked_sub(depth).ok_or(invalid)?;
            let enabled = self
                .routes
                .iter()
                .filter(|r| r.guard.enabled(width > 1, width > 2));
            let test = if enabled.clone().any(|r| r.probe.is_some()) {
                charge(budget, 1)?;
                Some(matches(depth + 1)?)
            } else {
                None
            };
            let mut routes = enabled.filter(|r| r.guard.take_here() == test);
            let first = routes.next().ok_or(invalid)?;
            if let Some(second) = routes.next() {
                // These are two continuations of the same strict child call,
                // not two possible choices for the caller. Save both.
                if routes.next().is_some()
                    || width <= 1
                    || !matches!((first.guard.child_result(), second.guard.child_result()), (Some(a),Some(b)) if a != b)
                    || !first.stores.is_empty()
                    || !second.stores.is_empty()
                {
                    return Err(invalid);
                }
                pending.push([first, second]);
                continue;
            }
            let selected = match first.returned {
                Node::Root if first.stores.is_empty() => None,
                Node::Child if !first.stores.is_empty() => Some(depth + 1),
                _ => return Err(invalid),
            };
            if first.guard.child_result().is_some() || test.unwrap_or(false) != selected.is_some() {
                return Err(invalid);
            }
            break (first, first.stores.as_slice(), selected);
        };
        for continuations in pending.into_iter().rev() {
            if !route.guard.has_child() {
                return Err(invalid);
            }
            let detached = route.returned != Node::Root;
            route = continuations
                .into_iter()
                .find(|r| r.guard.child_result() == Some(detached))
                .ok_or(invalid)?;
            if route.returned != if detached { Node::Selected } else { Node::Root } {
                return Err(invalid);
            }
        }
        let case = route.guard;
        if Case::at(length, selected) != Some(case) {
            return Err(invalid);
        }
        Ok(Selection {
            case,
            selected,
            stores,
        })
    }
}

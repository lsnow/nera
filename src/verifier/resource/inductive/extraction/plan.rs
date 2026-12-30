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
    // Capture only a typed, authorized write. Frame::finish checks its
    // equation against the recovered cut before a route may be published.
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
    pub questions: step::Questions,
    // Local split or join. An IH may expose a member without a local cut.
    pub cut: Option<Cut>,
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
            if Some(r.returned) != t.returned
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
    pub(in crate::verifier) fn exchange_questions(&mut self, i: usize, j: usize) {
        let [a, b] = self.routes.get_disjoint_mut([i, j]).unwrap();
        std::mem::swap(&mut a.questions, &mut b.questions);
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
    pub(super) fn covers_suffix(&self, exits: &[(bool, VirBlockId)]) -> bool {
        step::Questions::covers(self.routes.iter().map(|r| &r.questions))
            && self
                .routes
                .iter()
                .map(|r| (r.guard, r.exit))
                .eq(exits.iter().copied())
            && self
                .routes
                .iter()
                .all(|r| r.questions.present(Node::Root) == Some(r.guard))
    }

    pub(in crate::verifier) fn observed_suffix(&self, traces: &[Trace]) -> bool {
        if !self.observed(traces) {
            return false;
        }
        let blocks: BTreeMap<_, _> = self.body.blocks.iter().map(|b| (b.id, b)).collect();
        self.routes.iter().zip(traces).all(|(r, t)| {
            let mut row = step::Questions::default();
            // The inverse step can only read the original root's forward
            // link. Pair every Load with its actual access, including repeats.
            let reads = t
                .visits
                .iter()
                .flat_map(|(id, _)| &blocks[id].instructions)
                .filter_map(|op| match op.instruction {
                    I::Load { result, .. } => Some(result.id),
                    _ => None,
                });
            for (source, ((_, owner, _), _)) in
                reads.zip(t.accesses.iter().filter(|((write, _, _), _)| !write))
            {
                if *owner != Node::Root || row.link(*owner, source, t.occupied()).is_none() {
                    return false;
                }
            }
            row == r.questions && row.present(Node::Root) == Some(r.guard)
        })
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_join(&mut self, index: usize, t: &mut Trace, fault: usize) {
        let r = &mut self.routes[index];
        match fault {
            0 => r.cut.as_mut().unwrap().left = 0,
            1 => r.cut.as_mut().unwrap().middle += 1,
            2 => r.cut.as_mut().unwrap().right += 1,
            3 => {
                t.transport.swap(0, 1);
                r.returned = Node::Child;
                t.returned = Some(r.returned);
            }
            4 => {
                t.transport.pop();
            }
            5 => t.transport.push(Node::Child),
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
            8 => r.questions.corrupt(0),
            9 => self.routes.iter_mut().for_each(|r| r.questions.corrupt(0)),
            _ => unreachable!(),
        }
    }

    pub(in crate::verifier) fn placement(&self, evidence: usize, suffix: bool) -> Option<Cut> {
        let r = self.routes.get(evidence)?;
        let cut = r.cut?;
        let product = step::Boundary::insertion(suffix, cut)?;
        (r.guard == suffix && r.probe.is_none() && product.result == Some(r.returned))
            .then_some(cut)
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
            .all(|r| r.cut.is_some_and(|cut| cut.left == 1))
    }
}

pub(super) struct Selection<'a> {
    pub case: Case,
    pub selected: Option<usize>,
    pub stores: &'a [Store],
}

impl Plan<Case> {
    pub(in crate::verifier) fn covers_cases(&self, exits: &[(Case, VirBlockId)]) -> bool {
        Case::covers(exits.iter().map(|p| p.0))
            && self.probe().is_some()
            && self
                .routes
                .iter()
                .map(|r| (r.guard, r.exit))
                .eq(exits.iter().copied())
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_question(&mut self, fault: usize) -> bool {
        for route in &mut self.routes {
            if fault >= 6 || route.guard == Case::ThereHit {
                route.questions.corrupt(fault % 6);
            }
            assert_eq!(route.questions.case(), Some(route.guard));
        }
        step::Questions::covers(self.routes.iter().map(|r| &r.questions))
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_split(&mut self, fault: usize) {
        let (i, cut) = self
            .routes
            .iter()
            .enumerate()
            .find_map(|(i, r)| Some((i, r.cut?)))
            .unwrap();
        let mut bad = cut;
        match fault {
            0 => self.routes[i].cut = None,
            1..=4 => {
                let other = self
                    .routes
                    .iter_mut()
                    .filter(|r| r.cut.is_none())
                    .nth(fault - 1)
                    .unwrap();
                other.cut = Some(cut);
            }
            _ => {
                let k = fault - 5;
                let value = [0, 2, usize::MAX][k % 3];
                match k / 3 {
                    0 => bad.left = value,
                    1 => bad.middle = value,
                    2 => bad.right = value,
                    _ => unreachable!(),
                }
                self.routes[i].cut = Some(bad);
            }
        }
    }

    #[cfg(test)]
    pub(in crate::verifier) fn corrupt_incidence(&mut self, trace: &mut Trace, fault: usize) {
        let route = self
            .routes
            .iter_mut()
            .find(|r| !r.stores.is_empty())
            .unwrap();
        assert_eq!(route.stores, trace.stores);
        let store = &mut route.stores[fault / 2];
        if fault.is_multiple_of(2) {
            store.owner = Node::Selected;
        } else {
            store.address = Some(Node::Selected);
        }
        trace.stores.clone_from(&route.stores);
    }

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

    pub(super) fn frontier(&self, case: Case) -> Option<step::Boundary> {
        let (_, route) = self.route(case).ok()?;
        if route.questions.case()? != case {
            return None;
        }
        let boundary = step::Boundary::frontier(&route.questions, route.cut)?;
        (boundary.result == Some(route.returned)).then_some(boundary)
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
                (r.questions.present(Node::Root) == Some(true)
                    && (r.returned != Node::Root) == detached)
                    .then_some(i)
            })
            .collect();
        (!evidence.is_empty()).then_some(evidence)
    }

    pub(super) fn probe(&self) -> Option<selector::Probe> {
        if !step::Questions::covers(self.routes.iter().map(|r| &r.questions)) {
            return None;
        }
        let mut active = None;
        for route in &self.routes {
            if route.questions.case() != Some(route.guard)
                || route.cut.is_some() != (route.questions.selected() == Some(true))
                || route
                    .cut
                    .is_some_and(|cut| !step::Boundary::valid_split(&route.questions, cut))
                || (route.questions.selected().is_some() && route.probe.is_none())
            {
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
        if !self.observed(traces) || self.probe().is_none() {
            return false;
        }
        let mut actual = Vec::new();
        for (route, trace) in self.routes.iter().zip(traces) {
            let Some(row) = trace.decision(&blocks, source.id, memory, route) else {
                return false;
            };
            if row != route.questions {
                return false;
            }
            actual.push(row);
        }
        step::Questions::covers(&actual)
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
        if length == 0
            || self.probe().is_none()
            || !Case::covers(self.routes.iter().map(|r| r.guard))
        {
            return Err(invalid);
        }
        let mut pending = Vec::new();
        let (mut route, stores, selected) = loop {
            let depth = pending.len();
            let width = length.checked_sub(depth).ok_or(invalid)?;
            let enabled = self.routes.iter().filter(|r| {
                r.questions.present(Node::Root) == Some(width > 1)
                    && r.questions.present(Node::Child) == (width > 1).then_some(width > 2)
            });
            let test = if enabled.clone().any(|r| r.questions.selected().is_some()) {
                charge(budget, 1)?;
                Some(matches(depth + 1)?)
            } else {
                None
            };
            let mut routes = enabled.filter(|r| r.questions.selected() == test);
            let first = routes.next().ok_or(invalid)?;
            if let Some(second) = routes.next() {
                // These are two continuations of the same strict child call,
                // not two possible choices for the caller. Save both.
                if routes.next().is_some()
                    || width <= 1
                    || !matches!((first.questions.child_result(), second.questions.child_result()), (Some(a),Some(b)) if a != b)
                    || first.cut.is_some()
                    || second.cut.is_some()
                    || !first.stores.is_empty()
                    || !second.stores.is_empty()
                {
                    return Err(invalid);
                }
                pending.push([first, second]);
                continue;
            }
            let selected = match (first.returned, first.cut) {
                (Node::Root, None) if first.stores.is_empty() => None,
                (Node::Child, Some(cut)) if !first.stores.is_empty() => {
                    // The final exposed component stands for the entire
                    // remaining suffix, not one concrete allocation.
                    if cut.left >= width.saturating_sub(1) {
                        return Err(invalid);
                    }
                    Some(depth + cut.left)
                }
                _ => return Err(invalid),
            };
            if first.questions.child_result().is_some()
                || test.unwrap_or(false) != selected.is_some()
            {
                return Err(invalid);
            }
            break (first, first.stores.as_slice(), selected);
        };
        for continuations in pending.into_iter().rev() {
            if route.questions.present(Node::Root) != Some(true) {
                return Err(invalid);
            }
            let detached = route.returned != Node::Root;
            route = continuations
                .into_iter()
                .find(|r| r.questions.child_result() == Some(detached))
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

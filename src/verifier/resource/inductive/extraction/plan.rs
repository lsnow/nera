//! Frozen constructor routes. A route records the actual, ordered stores
//! justified by one body proof. It contains neither heap values nor tokens.
use super::*;
mod instance;
use crate::{
    VirBasicBlock,
    predicate_logic::delivery::{
        cover::{Branch, Tree},
        word::{Cut, Delivery},
    },
};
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
    pub spine: Spine<Node>,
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

    // Summary copies can agree with one another and still refer to a
    // different predicate application. Bind to the actual implementation.
    pub(in crate::verifier) fn declared(
        &self,
        unit: &crate::VirUnit,
        predicate: crate::VirPredicateId,
    ) -> bool {
        let [decl] = unit.specs.predicates() else {
            return false;
        };
        let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
            return false;
        };
        decl.id == predicate
            && !self.routes.is_empty()
            && self.routes.iter().all(|r| r.spine.declared(d))
    }

    #[cfg(test)]
    pub(in crate::verifier) fn rebind_spines(
        &mut self,
        traces: &mut [Trace],
        d: &InductiveDefinition<VirMemoryAccess>,
    ) {
        for (r, t) in self.routes.iter_mut().zip(traces) {
            let other = Spine::derive(d, r.spine.prefix().clone()).unwrap();
            assert_ne!(other, r.spine);
            r.spine = other.clone();
            t.spine = other;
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
            if r.spine != t.spine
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

    pub(super) fn answers(&self) -> impl DoubleEndedIterator<Item = Vec<bool>> + '_ {
        self.routes.iter().map(|r| r.questions.answers())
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
            3 => route.accesses[0].1 = step::ANSWER,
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
            2 => stores[0].owner = step::ANSWER,
            3 => stores[0].address = Some(step::ANSWER),
            4 => stores[0].index += 1,
            _ => stores.push(stores[0].clone()),
        }
    }

    #[cfg(test)]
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
                .all(|r| r.questions.suffix() == Some(r.guard))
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
            row == r.questions && row.suffix() == Some(r.guard)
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
                r.returned = step::ITEM;
                t.returned = Some(r.returned);
            }
            4 => {
                t.transport.pop();
            }
            5 => t.transport.push(step::ITEM),
            6 => {
                r.stores[0].address = None;
                t.stores = r.stores.clone();
            }
            7 => {
                r.stores[0].owner = if r.stores[0].owner == Node::Root {
                    step::ITEM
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

    pub(super) fn insertions(
        &self,
    ) -> impl Iterator<Item = Option<(&Route<bool>, step::Boundary)>> {
        self.routes.iter().map(|r| {
            if !r.spine.matches(&r.questions.prefix(true)?) {
                return None;
            }
            let occupied = r.questions.suffix()?;
            let product = step::Boundary::insertion(occupied, r.cut?)?;
            (r.guard == occupied && r.probe.is_none() && product.result == Some(r.returned))
                .then_some((r, product))
        })
    }

    // Follow the observed Load, not the boolean label of an exit. The
    // insertion premise admits exactly one question, at the original root.
    pub(super) fn insertion(
        &self,
        occupied: bool,
    ) -> Option<(usize, &Route<bool>, step::Boundary)> {
        let tree = step::Questions::tree(self.routes.iter().map(|r| &r.questions))?;
        let Branch::Fork(step::Question::Link(Node::Root, _), arms) = tree.at(0)? else {
            return None;
        };
        let Branch::Leaf(i) = tree.at(arms[usize::from(occupied)])? else {
            return None;
        };
        let (route, boundary) = self.insertions().nth(i)??;
        (route.questions.present(Node::Root)? == occupied).then_some((i, route, boundary))
    }

    pub(in crate::verifier) fn placement(&self, evidence: usize, suffix: bool) -> Option<Cut> {
        let (i, route, _) = self.insertion(suffix)?;
        (i == evidence).then_some(route.cut?)
    }

    // The opaque suffix denotes all remaining original members, not one
    // allocated object. Expand only after binding the actual closed word.
    pub(in crate::verifier) fn expand(&self, evidence: usize, width: usize) -> Option<Delivery> {
        let cut = self.placement(evidence, width > 1)?;
        Some(Delivery::under(width.checked_add(cut.middle)?, 0, cut)?.inverse())
    }

    pub(crate) fn after_root(&self) -> bool {
        self.routes
            .iter()
            .all(|r| r.cut.is_some_and(|cut| cut.left == 1))
    }
}

pub(super) struct Selection<'a> {
    pub evidence: usize,
    #[cfg(test)]
    pub case: Case,
    pub delivery: Delivery,
    pub stores: &'a [Store],
    pub local: step::Boundary,
    pub start: usize,
}

struct Decisions {
    probe: selector::Probe,
    tree: Tree<step::Question>,
    // A child excluded by the strict input has no continuation. Each other
    // leaf belongs to one actual parent row, in the submitted namespace.
    parents: Vec<Option<usize>>,
}

impl Plan<Case> {
    pub(in crate::verifier) fn covers_cases(&self, exits: &[(Case, VirBlockId)]) -> bool {
        self.probe().is_some()
            && self
                .routes
                .iter()
                .map(|r| (r.guard, r.exit))
                .eq(exits.iter().copied())
    }

    #[cfg(test)]
    pub(in crate::verifier) fn question_coverage(&self, exits: &[(Case, VirBlockId)]) -> bool {
        step::Questions::covers(self.routes.iter().map(|r| &r.questions))
            && self
                .routes
                .iter()
                .map(|r| (r.questions.case(), r.exit))
                .eq(exits.iter().map(|&(case, block)| (Some(case), block)))
    }

    #[cfg(test)]
    pub(super) fn check_child_partition(&self) {
        let rows = &self.routes;
        let reject = |p: &Self| {
            assert!(p.decisions().is_none());
            for world in 0..p.routes.len() {
                for hit in [false, true] {
                    assert!(p.child_evidence(world, hit).is_none());
                }
            }
        };
        assert_eq!(
            self.decisions().unwrap().parents,
            [None, Some(3), Some(4), Some(3), Some(4)]
        );
        for mask in 0..(1 << rows.len()) - 1 {
            let mut partial = self.clone();
            partial.routes = rows
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, r)| r.clone())
                .collect();
            reject(&partial);
        }
        for (i, row) in rows.iter().enumerate() {
            let mut duplicate = self.clone();
            duplicate.routes.push(row.clone());
            reject(&duplicate);
            for (j, other) in rows.iter().enumerate().skip(i + 1) {
                let mut swapped = self.clone();
                if row.spine != other.spine {
                    swapped.routes[i].spine = other.spine.clone();
                    reject(&swapped);
                    swapped = self.clone();
                }
                swapped.exchange_guards(i, j);
                assert!(Case::covers(swapped.routes.iter().map(|r| r.guard)));
                reject(&swapped);
            }
        }
    }

    #[cfg(test)]
    pub(super) fn check_inactive_comparisons(&self) {
        let by = self.probe().unwrap();
        let mut inactive = 0;
        for (index, route) in self.routes.iter().enumerate() {
            let mut bad = self.clone();
            let enabled = route.questions.selected().is_some();
            inactive += usize::from(!enabled);
            assert_eq!(route.probe, enabled.then_some(by));
            bad.routes[index].probe = (!enabled).then_some(by);
            assert!(bad.probe().is_none());
            assert!(
                bad.select(4, |_| panic!(), &mut LogicBudget::default())
                    .is_err()
            );
        }
        assert_eq!(inactive, 2);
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
            store.owner = step::ANSWER;
        } else {
            store.address = Some(step::ANSWER);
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
            Node::Root | step::ANSWER => step::ITEM,
            step::ITEM => step::ANSWER,
            _ => unreachable!(),
        };
        if also_trace {
            traces[index].returned = Some(r.returned);
        }
    }

    // Keep the exact row paired with its obligations. Diagnostic labels
    // are checked separately; they cannot select the physical premise.
    pub(super) fn frontiers(&self) -> impl Iterator<Item = Option<(&Route<Case>, step::Boundary)>> {
        self.routes.iter().map(|route| {
            if !route.spine.matches(&route.questions.prefix(false)?) {
                return None;
            }
            let boundary = step::Boundary::frontier(&route.questions, route.cut)?;
            (boundary.result == Some(route.returned)).then_some((route, boundary))
        })
    }

    pub(in crate::verifier) fn equality_selector(&self) -> bool {
        self.probe()
            .is_some_and(|p| p.predicate == VirIntegerPredicate::Equal)
    }

    // Partition the entire compatible child domain between the actual
    // continuations. Neither a result bit alone nor a diagnostic exit name
    // identifies the strict application. Preserve submitted witness order.
    pub(in crate::verifier) fn child_evidence(
        &self,
        world: usize,
        detached: bool,
    ) -> Option<Vec<usize>> {
        let decisions = self.decisions()?;
        if self.routes.get(world)?.questions.child_result()? != detached {
            return None;
        }
        let evidence: Vec<_> = decisions
            .parents
            .iter()
            .enumerate()
            .filter_map(|(i, &parent)| (parent == Some(world)).then_some(i))
            .collect();
        (!evidence.is_empty()).then_some(evidence)
    }

    // Materialize legacy named sites only for the read-only replay API.
    pub(super) fn report(&self, descent: VirLocation) -> Result<ExtractionReplay, Error> {
        let exit = |case| {
            let mut sites = self.routes.iter().filter(|r| r.guard == case);
            let site = sites.next()?.exit;
            sites.next().is_none().then_some(site)
        };
        Ok(ExtractionReplay {
            effects: self.effects.clone(),
            descent,
            singleton: exit(Case::Singleton).ok_or(Error::Profile)?,
            last_child: exit(Case::LastChild).ok_or(Error::Profile)?,
            local_hit: exit(Case::Here).ok_or(Error::Profile)?,
            deeper_miss: exit(Case::ThereMiss).ok_or(Error::Profile)?,
            deeper_hit: exit(Case::ThereHit).ok_or(Error::Profile)?,
        })
    }

    pub(super) fn probe(&self) -> Option<selector::Probe> {
        Some(self.decisions()?.probe)
    }

    fn decisions(&self) -> Option<Decisions> {
        let tree = step::Questions::tree(self.routes.iter().map(|r| &r.questions))?;
        let mut active = None;
        let mut continuations = BTreeMap::new();
        let rows = self.frontiers().collect::<Option<Vec<_>>>()?;
        let mut strict: Option<&Spine<Node>> = None;
        for (i, (route, boundary)) in rows.iter().enumerate() {
            let outcome = boundary.child_detached();
            if route.questions.selected().is_some() != route.probe.is_some()
                || route.cut.is_some() == route.stores.is_empty()
                || outcome != route.questions.child_result()
                || route.guard
                    != Case::classify(
                        route.questions.present(Node::Root)?,
                        route.cut.is_some(),
                        outcome,
                    )
            {
                return None;
            }
            if let Some(by) = route.probe
                && active.replace(by).is_some_and(|old| old != by)
            {
                return None;
            }
            if let Some(hit) = outcome {
                let input = *strict.get_or_insert(&route.spine);
                let binding = boundary.application()?;
                if input != &route.spine
                    || input.child(binding.parent)? != binding.child
                    || input.child(binding.child)? != binding.tail
                    || continuations.insert(hit, i).is_some()
                {
                    return None;
                }
            }
        }
        let strict = strict?;
        let mut parents = Vec::new();
        for (route, child) in &rows {
            parents.push(if strict.admits(Node::Root, &route.spine)? {
                Some(*continuations.get(&(child.result? != Node::Root))?)
            } else {
                None
            });
        }
        if continuations.values().any(|&i| !parents.contains(&Some(i))) {
            return None;
        }
        Some(Decisions {
            probe: active?,
            tree,
            parents,
        })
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
                        (!write && *node == step::ITEM).then_some(i)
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
        if length == 0 {
            return Err(invalid);
        }
        let Decisions { tree, parents, .. } = self.decisions().ok_or(invalid)?;
        let mut pending = Vec::new();
        let (mut evidence, stores, delivery, local, start) = 'step: loop {
            let depth = pending.len();
            let mut cursor = 0;
            let mut input = instance::Input::new(depth, length);
            let mut test = None;
            // Interpret only questions actually asked on this prefix. A
            // Link advances through the audited input word. Do not consult
            // a selector on an endpoint or before exposing the right context.
            let i = loop {
                let (question, arms) = match tree.at(cursor).ok_or(invalid)? {
                    Branch::Leaf(i) => break i,
                    Branch::Fork(q, arms) => (q, arms),
                };
                let answer = match question {
                    step::Question::Link(owner, _) => input.advance(owner).ok_or(invalid)?,
                    step::Question::Decision { .. } => {
                        let member = input.interior().ok_or(invalid)?;
                        charge(budget, 1)?;
                        let yes = matches(member)?;
                        test = Some((member, yes));
                        yes
                    }
                    step::Question::Descent(_) => {
                        if test != Some((depth + 1, false)) {
                            return Err(invalid);
                        }
                        pending.push(arms);
                        continue 'step;
                    }
                };
                cursor = arms[usize::from(answer)];
            };
            let first = self.routes.get(i).ok_or(invalid)?;
            let delivery = match first.cut {
                Some(cut) => Delivery::under(length, depth, cut),
                None => Delivery::identity(length),
            }
            .ok_or(invalid)?;
            let selected = delivery.envelope(length).ok_or(invalid)?;
            if first.questions.child_result().is_some() || test != selected.map(|i| (i, true)) {
                return Err(invalid);
            }
            break (i, first.stores.as_slice(), delivery, input.boundary, depth);
        };
        for continuations in pending.into_iter().rev() {
            let detached = delivery.edited();
            let child = self.routes.get(evidence).ok_or(invalid)?;
            if (child.returned != Node::Root) != detached {
                return Err(invalid);
            }
            let Branch::Leaf(i) = tree
                .at(continuations[usize::from(detached)])
                .ok_or(invalid)?
            else {
                return Err(invalid);
            };
            if parents.get(evidence) != Some(&Some(i))
                || self.routes.get(i).ok_or(invalid)?.questions.child_result() != Some(detached)
            {
                return Err(invalid);
            }
            evidence = i;
        }
        Ok(Selection {
            evidence,
            #[cfg(test)]
            case: self.routes[evidence].guard,
            delivery,
            stores,
            local,
            start,
        })
    }
}

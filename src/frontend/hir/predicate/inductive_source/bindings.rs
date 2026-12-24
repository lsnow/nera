//! Untrusted selection across straight-line regions, closed branches and
//! branches that close an opened opaque input before returning or continuing.
//! This is not a resource ledger. Entries
//! record requested holders only; guard, identity, field and authority checks
//! remain mandatory in the independent resource consumer.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Closed,
    Open,
    Hidden,
    // A removed step retains only its head cleanup, never its former tail.
    Detached,
    Finished,
}
#[derive(Clone, PartialEq, Eq)]
struct Entry {
    predicate: HirPredicateId,
    root: HirLocalId,
    parameters: Vec<HirLocalId>,
    // None is an opaque input candidate, never a base constructor.
    carrier: Option<Carrier<HirLocalId>>,
    phase: Phase,
    opening_action: Option<u32>,
}
#[derive(Clone, Default)]
pub(in crate::frontend::hir) struct Bindings {
    entries: BTreeMap<u32, Entry>,
    tails: BTreeMap<u32, Tail>,
    // These are source coordinates, never a prediction of which member won.
    result: Option<HirLocalId>,
    frontier: Option<Frontier>,
}
#[derive(Clone, Copy)]
struct Frontier {
    parent: HirLocalId,
    tail: u32,
    root: usize,
    before: usize,
}
#[derive(Clone, PartialEq, Eq)]
struct Tail {
    parent: u32,
    predicate: HirPredicateId,
    parameters: Vec<Option<HirLocalId>>,
    phase: Phase,
}
impl Bindings {
    /// Exact source selection only. Several segment instances may share a root
    /// after a split; parameters distinguish them without asserting equality.
    pub(super) fn action_holder(
        &self,
        predicate: HirPredicateId,
        parameters: &[HirLocalId],
        root: HirLocalId,
    ) -> Result<u32, &'static str> {
        let mut matching = self.entries.iter().filter(|(_, e)| {
            e.root == root
                && e.predicate == predicate
                && e.parameters == parameters
                && matches!(e.phase, Phase::Closed | Phase::Open)
        });
        if let Some((&holder, _)) = matching.next() {
            if matching.next().is_some() {
                return Err("inductive action has ambiguous exact package candidates");
            }
            return Ok(holder);
        }
        // Keep tombstones and the existing changed-arguments rejection. This
        // fallback cannot create a second package at an occupied source root.
        Ok(self.holder(root))
    }

    pub(super) fn split(
        &mut self,
        predicate: HirPredicateId,
        whole: &[HirLocalId],
        left: &[HirLocalId],
        right: &[HirLocalId],
        shape: &crate::predicate_logic::auxiliary::induction::SegmentShape<HirTypeId>,
    ) -> Result<(u32, u32, u32), &'static str> {
        let bad = "auxiliary split requires a closed concrete nonempty prefix and an exact sealed suffix candidate";
        if !self.frameable() {
            return Err(bad);
        }
        let holder = self.action_holder(predicate, whole, whole[shape.root])?;
        let entry = self.entries.get(&holder).ok_or(bad)?;
        if entry.predicate != predicate || entry.parameters != whole || entry.phase != Phase::Closed
        {
            return Err(bad);
        }
        let mut path = Vec::new();
        let mut seen = BTreeSet::new();
        let mut current = holder;
        loop {
            if !seen.insert(current) || seen.len() > 4096 {
                return Err(bad);
            }
            let entry = self.entries.get(&current).ok_or(bad)?;
            if entry.predicate != predicate
                || entry.parameters.len() != whole.len()
                || entry.phase
                    != if current == holder {
                        Phase::Closed
                    } else {
                        Phase::Hidden
                    }
            {
                return Err(bad);
            }
            if current != holder && entry.parameters == right {
                break;
            }
            let Some(Carrier::Step { tail, .. }) = entry.carrier else {
                return Err(bad);
            };
            path.push(current);
            current = tail;
        }
        // The generated empty boundary has a separate synthetic holder even
        // when its root local also names the right (nonempty) segment.
        let base_holder = self.opaque_tail(holder)?;
        let mut base = right.to_vec();
        base[shape.end] = base[shape.root];
        if let Some((before, last)) = shape.predecessor {
            base[last] = base[before];
        }
        for id in &path {
            let e = self.entries.get_mut(id).unwrap();
            e.parameters[shape.end] = left[shape.end];
            if let Some((_, last)) = shape.predecessor {
                e.parameters[last] = left[last];
            }
        }
        let Some(Carrier::Step { tail, .. }) =
            &mut self.entries.get_mut(path.last().unwrap()).unwrap().carrier
        else {
            unreachable!()
        };
        *tail = base_holder;
        self.entries.insert(
            base_holder,
            Entry {
                predicate,
                root: base[shape.root],
                parameters: base,
                carrier: Some(Carrier::Base),
                phase: Phase::Hidden,
                opening_action: None,
            },
        );
        self.entries.get_mut(&current).unwrap().phase = Phase::Closed;
        Ok((holder, current, path.len() as u32))
    }

    pub(super) fn concatenate(
        &mut self,
        predicate: HirPredicateId,
        left: &[HirLocalId],
        right: &[HirLocalId],
        whole: &[HirLocalId],
        shape: &crate::predicate_logic::auxiliary::induction::SegmentShape<HirTypeId>,
    ) -> Result<(u32, u32, u32), &'static str> {
        let bad = "auxiliary concatenation requires a concrete closed left prefix and an independent closed right package";
        if !self.frameable() {
            return Err(bad);
        }
        let select = |parameters: &[HirLocalId]| {
            let mut found = self.entries.iter().filter(|(_, e)| {
                e.predicate == predicate && e.phase == Phase::Closed && e.parameters == parameters
            });
            let (&id, _) = found.next()?;
            found.next().is_none().then_some(id)
        };
        let left_holder = select(left).ok_or(bad)?;
        let right_holder = select(right).ok_or(bad)?;
        if left_holder == right_holder {
            return Err(bad);
        }
        let mut path = Vec::new();
        let mut seen = BTreeSet::new();
        let mut current = left_holder;
        loop {
            if !seen.insert(current) || seen.len() > 4096 || current == right_holder {
                return Err(bad);
            }
            let entry = self.entries.get(&current).ok_or(bad)?;
            if entry.predicate != predicate
                || entry.parameters.len() != whole.len()
                || entry.phase
                    != if current == left_holder {
                        Phase::Closed
                    } else {
                        Phase::Hidden
                    }
            {
                return Err(bad);
            }
            match entry.carrier {
                Some(Carrier::Step { tail, .. }) => {
                    path.push(current);
                    current = tail;
                }
                Some(Carrier::Base) => break,
                _ => return Err(bad),
            }
        }
        if path.is_empty() {
            return Err(
                "auxiliary local concatenation currently requires a nonempty concrete left prefix",
            );
        }
        for holder in &path {
            let entry = self.entries.get_mut(holder).unwrap();
            entry.parameters[shape.end] = whole[shape.end];
            if let Some((_, last)) = shape.predecessor {
                entry.parameters[last] = whole[last];
            }
        }
        let last = self.entries.get_mut(path.last().unwrap()).unwrap();
        let Some(Carrier::Step { tail, .. }) = &mut last.carrier else {
            unreachable!()
        };
        *tail = right_holder;
        self.entries.get_mut(&current).unwrap().phase = Phase::Finished;
        self.entries.get_mut(&right_holder).unwrap().phase = Phase::Hidden;
        Ok((left_holder, right_holder, path.len() as u32))
    }
    /// Carry requests into each branch; these are not resource facts. A branch
    /// may close an incoming opening before merging or returning. Resource joins still
    /// independently reject any open responsibility at an actual merge.
    pub(in crate::frontend::hir) fn branch_input(&self) -> Self {
        // Concrete openings can carry named ghost witnesses whose CFG
        // transport is not admitted yet. Only opaque openings enter branches.
        if self
            .entries
            .values()
            .any(|entry| entry.phase == Phase::Open && entry.carrier.is_some())
        {
            Self::default()
        } else {
            self.clone()
        }
    }

    /// Preserve unchanged closed requests, or recover incoming opaque roots
    /// that both arms have explicitly closed after returning every tail. This
    /// is candidate selection only: the resource join rechecks exact identity,
    /// restored fields and ended loans independently.
    pub(in crate::frontend::hir) fn merge_branches(&self, left: &Self, right: &Self) -> Self {
        let present_on_both = |expected: &Self| {
            expected.entries.iter().all(|(holder, entry)| {
                left.entries.get(holder) == Some(entry) && right.entries.get(holder) == Some(entry)
            })
        };
        if self.closed_for_call()
            && self.tails == left.tails
            && self.tails == right.tails
            && present_on_both(self)
        {
            return self.clone();
        }
        if !left.tails.is_empty()
            || !right.tails.is_empty()
            || !left.closed_for_call()
            || !right.closed_for_call()
        {
            return Self::default();
        }
        let mut closed = Self::default();
        for (&holder, entry) in &self.entries {
            // An exposed child is not a new root at the merge. Its request
            // disappears only after both arms have closed all ancestor tails.
            if self.tails.contains_key(&holder) {
                continue;
            }
            let mut entry = entry.clone();
            if entry.phase == Phase::Open {
                if entry.carrier.is_some() {
                    return Self::default();
                }
                entry.phase = Phase::Closed;
                entry.opening_action = None;
            }
            closed.entries.insert(holder, entry);
        }
        if present_on_both(&closed) {
            closed
        } else {
            Self::default()
        }
    }

    /// A concrete candidate must be a closed step over a hidden base.
    /// The resource frame still rechecks both and the entire head allocation.
    pub(in crate::frontend::hir) fn loop_input(&self) -> Self {
        if self.stable_candidates() {
            self.clone()
        } else {
            Self::default()
        }
    }

    fn stable_candidates(&self) -> bool {
        self.tails.is_empty()
            && self.entries.values().all(|e| match e.carrier {
                None => e.phase == Phase::Closed,
                Some(Carrier::Step { tail, .. }) => {
                    e.phase == Phase::Closed
                        && self.entries.get(&tail).is_some_and(|b| {
                            b.phase == Phase::Hidden && b.carrier == Some(Carrier::Base)
                        })
                }
                Some(Carrier::Base) => e.phase == Phase::Hidden,
                _ => false,
            })
    }

    pub(in crate::frontend::hir) fn retains_after_rebinding(&self, local: HirLocalId) -> bool {
        self.stable_candidates()
            && self
                .entries
                .values()
                .all(|e| e.root != local && !e.parameters.contains(&local))
    }

    pub(super) fn opaque(&self, holder: u32) -> bool {
        self.entries
            .get(&holder)
            .is_some_and(|entry| entry.carrier.is_none())
    }

    /// A local reference may request the unique closed tail candidate. This
    /// only selects a holder; the resource adapter must prove the checked loan.
    pub(super) fn select_borrowed(
        &mut self,
        predicate: HirPredicateId,
        parameters: &[HirLocalId],
        root: HirLocalId,
        root_index: usize,
    ) -> Result<(), &'static str> {
        if self.entries.values().any(|entry| entry.root == root) {
            return Ok(());
        }
        let mut eligible =
            self.tails.iter().filter(|(holder, tail)| {
                !self.entries.contains_key(holder)
                    && tail.phase == Phase::Closed
                    && tail.predicate == predicate
                    && tail.parameters.len() == parameters.len()
                    && tail.parameters.iter().zip(parameters).enumerate().all(
                        |(i, (known, actual))| {
                            i == root_index || known.is_none_or(|known| known == *actual)
                        },
                    )
            });
        let (&holder, _) = eligible
            .next()
            .ok_or("reference unfold requires a closed tail candidate")?;
        if eligible.next().is_some() {
            return Err("reference unfold has ambiguous tail candidates");
        }
        self.entries.insert(
            holder,
            Entry {
                predicate,
                root,
                parameters: parameters.to_vec(),
                carrier: None,
                phase: Phase::Closed,
                opening_action: None,
            },
        );
        Ok(())
    }

    fn opaque_tail(&self, holder: u32) -> Result<u32, &'static str> {
        if let Some((&tail, _)) = self.tails.iter().find(|(_, t)| t.parent == holder) {
            return Ok(tail);
        }
        (0..4096)
            .map(|i| u32::MAX - i)
            .find(|id| {
                *id != holder && !self.entries.contains_key(id) && !self.tails.contains_key(id)
            })
            .ok_or("opaque tail candidate budget exceeded")
    }

    /// Holders survive local renaming, including all hidden child references.
    /// Original holder slots remain reserved to prevent source-level ABA reuse.
    pub(super) fn holder(&self, root: HirLocalId) -> u32 {
        self.entries
            .iter()
            .find_map(|(&holder, entry)| (entry.root == root).then_some(holder))
            .unwrap_or(root.get())
    }

    // Calls must already pass can_forward. A direct local move may also
    // rename an independent receipt, without turning it into a closed step.
    pub(super) fn move_owner(&mut self, source: HirLocalId, destination: HirLocalId) {
        if source == destination {
            return;
        }
        let holder = self.holder(source);
        let Some(entry) = self.entries.get(&holder) else {
            return;
        };
        let movable = match entry.phase {
            Phase::Closed => self.can_forward(source),
            Phase::Detached => self.frameable(),
            _ => false,
        };
        if !movable
            || entry.root != source
            || self.entries.values().any(|entry| entry.root == destination)
            || (destination.get() != holder && self.entries.contains_key(&destination.get()))
        {
            return;
        }
        self.rename_carrier(source, destination);
    }

    pub(super) fn mark_result(&mut self, local: HirLocalId) {
        self.result = self
            .entries
            .get(&self.holder(local))
            .filter(|e| {
                e.root == local
                    && e.phase == Phase::Closed
                    && matches!(e.carrier, Some(Carrier::Step { .. }))
            })
            .map(|e| e.root);
    }

    pub(in crate::frontend::hir) fn preserves_fallthrough(&self) -> bool {
        self.result.is_some() || self.closed_for_call()
    }

    // An owner-returning call followed by a slot elimination can propose a
    // shortened root and a distinct receipt. Forget ALL old child coordinates:
    // new requests follow only the locals bound by subsequent detach operations.
    // Actual discrimination, identities and the holder frame are checked in VIR.
    fn unpack(
        &mut self,
        answer: HirLocalId,
        fresh: HirLocalId,
        predicates: &[HirPredicate],
    ) -> Option<()> {
        let holder = self.holder(answer);
        let input = self.entries.get(&holder)?;
        if input.phase != Phase::Closed
            || input.root != answer
            || !self.tails.is_empty()
            || !matches!(input.carrier, Some(Carrier::Step { .. }))
        {
            return None;
        }
        let crate::PredicateBody::Inductive(body) = predicates
            .get(input.predicate.index())?
            .representation
            .as_ref()?
        else {
            return None;
        };
        let shape = crate::predicate_logic::auxiliary::induction::segment_shape(body)?;
        let (before, _) = shape.predecessor?;
        let removed = crate::vir::inductive_interface::result_receipt_holder(holder);
        let mut receipt = input.clone();
        receipt.phase = Phase::Detached;
        receipt.carrier = None;
        let mut root = input.clone();
        // Preserve the requests of unrelated packages. Retire only the
        // original child path, never reuse it to choose the new successor.
        let mut retired = BTreeSet::new();
        let mut current = holder;
        while let Some(e) = self.entries.get(&current) {
            if !retired.insert(current) || (current != holder && e.phase != Phase::Hidden) {
                return None;
            }
            let Some(Carrier::Step { tail, .. }) = e.carrier else {
                break;
            };
            current = tail;
        }
        if self.entries.contains_key(&removed) && !retired.contains(&removed) {
            return None;
        }
        let tail = self.opaque_tail(removed).ok()?;
        self.entries.retain(|id, _| !retired.contains(id));
        self.entries.insert(removed, receipt);
        root.root = fresh;
        root.parameters[shape.root] = fresh;
        root.carrier = Some(Carrier::Step { head: fresh, tail });
        self.entries.insert(holder, root);
        self.frontier = Some(Frontier {
            parent: fresh,
            tail,
            root: shape.root,
            before,
        });
        Some(())
    }

    fn extend(&mut self, position: Frontier, fresh: HirLocalId) -> Option<()> {
        let Frontier {
            parent,
            tail,
            root,
            before,
        } = position;
        let mut child = self.entries.get(&self.holder(parent))?.clone();
        if !matches!(child.carrier,Some(Carrier::Step{head,tail:t}) if head==parent && t==tail)
            || self.entries.contains_key(&tail)
        {
            return None;
        }
        let next = self.opaque_tail(tail).ok()?;
        child.phase = Phase::Hidden;
        child.root = fresh;
        child.parameters[root] = fresh;
        child.parameters[before] = parent;
        child.carrier = Some(Carrier::Step {
            head: fresh,
            tail: next,
        });
        self.entries.insert(tail, child);
        self.frontier = Some(Frontier {
            parent: fresh,
            tail: next,
            ..position
        });
        Some(())
    }

    // A detach proposes the existing hidden child, never a lookup by raw
    // address. Preserve its holder and every incident frozen coordinate. The
    // consumer independently checks the real attachment, pointer and token.
    pub(in crate::frontend::hir) fn propose_recovered_child(
        &mut self,
        parent: HirLocalId,
        fresh: HirLocalId,
        predicates: &[HirPredicate],
    ) {
        if !self.frameable()
            || self.entries.contains_key(&fresh.get())
            || self.entries.values().any(|e| e.root == fresh)
        {
            return;
        }
        if self.result.take() == Some(parent) && self.unpack(parent, fresh, predicates).is_some() {
            return;
        }
        if let Some(position) = self.frontier
            && position.parent == parent
        {
            let _ = self.extend(position, fresh);
            return;
        }
        let mut children = self.entries.values().filter_map(|e| match e.carrier {
            Some(Carrier::Step { head, tail })
                if e.root == parent
                    && head == parent
                    && matches!(e.phase, Phase::Closed | Phase::Hidden) =>
            {
                Some(tail)
            }
            _ => None,
        });
        let Some(tail) = children.next() else {
            return;
        };
        if children.next().is_some() {
            return;
        }
        let Some(child) = self.entries.get(&tail) else {
            return;
        };
        if child.phase != Phase::Hidden
            || !matches!(child.carrier,Some(Carrier::Step{head,..}) if head==child.root)
            || self
                .entries
                .values()
                .filter(|e| e.root == child.root)
                .count()
                != 1
        {
            return;
        }
        self.rename_carrier(child.root, fresh);
    }

    fn rename_carrier(&mut self, source: HirLocalId, destination: HirLocalId) {
        if let Some(f) = &mut self.frontier
            && f.parent == source
        {
            f.parent = destination;
        }
        for entry in self.entries.values_mut() {
            if entry.root == source {
                entry.root = destination;
            }
            for parameter in &mut entry.parameters {
                if *parameter == source {
                    *parameter = destination;
                }
            }
            if let Some(Carrier::Step { head, .. }) = &mut entry.carrier
                && *head == source
            {
                *head = destination;
            }
        }
    }

    // A detached head holds its own cleanup receipt, not the old tail.
    // It may frame a distinct closed package, never participate as one.
    // Branch merges and borrowed calls keep the stricter closed-only gate.
    fn frameable(&self) -> bool {
        self.tails.is_empty() && self.entries.values().all(|e| e.phase != Phase::Open)
    }

    pub(super) fn can_forward(&self, source: HirLocalId) -> bool {
        self.closed_for_call()
            || (self.frameable()
                && self
                    .entries
                    .get(&self.holder(source))
                    .is_some_and(|e| e.root == source && e.phase == Phase::Closed))
    }

    pub(super) fn closed_for_call(&self) -> bool {
        self.entries
            .values()
            .all(|entry| !matches!(entry.phase, Phase::Open | Phase::Detached))
    }
    pub(in crate::frontend::hir) fn seed_opaque(
        &mut self,
        predicate: HirPredicateId,
        parameters: Vec<HirLocalId>,
        root: HirLocalId,
    ) -> Result<(), &'static str> {
        if self.entries.contains_key(&root.get()) {
            return Err("overlapping inductive input candidates");
        }
        self.entries.insert(
            root.get(),
            Entry {
                predicate,
                root,
                parameters,
                carrier: None,
                phase: Phase::Closed,
                opening_action: None,
            },
        );
        Ok(())
    }

    /// Propose one local change of predecessor in an opened two-way segment.
    /// Only source coordinates change here. The ledger must independently
    /// recognize and certify the entire consecutive fold group.
    pub(super) fn propose_relink(
        &mut self,
        predicate: HirPredicateId,
        holder: u32,
        parameters: &[HirLocalId],
        before: usize,
    ) -> Option<()> {
        let right = self.entries.get(&holder)?;
        if right.predicate != predicate
            || before >= parameters.len()
            || right.phase != Phase::Open
            || !matches!(right.carrier, Some(Carrier::Step { .. }))
            || right.parameters.len() != parameters.len()
            || right
                .parameters
                .iter()
                .zip(parameters)
                .enumerate()
                .any(|(i, (old, new))| (old != new) != (i == before))
        {
            return None;
        }
        let previous = self.holder(right.parameters[before]);
        let next = self.holder(parameters[before]);
        let parent = |id, child| {
            self.entries.get(&id).is_some_and(|e| {
                e.predicate == predicate
                    && e.phase == Phase::Open
                    && matches!(e.carrier, Some(Carrier::Step { tail, .. }) if tail == child)
            })
        };
        if !parent(previous, holder) || previous == next || next == holder {
            return None;
        }
        // A detached head can be proposed for a new insertion, never
        // refolded on its own. The consumer authenticates its live receipt.
        let detached = self.entries.get(&next).is_some_and(|e| {
            e.phase == Phase::Detached && e.predicate == predicate && e.root == parameters[before]
        });
        let (left, child) =
            if (!self.entries.contains_key(&next) || detached) && !self.tails.contains_key(&next) {
                (previous, next) // insert one independent head
            } else if parent(next, previous) {
                (next, holder) // detach the old predecessor
            } else {
                return None;
            };
        let Some(Carrier::Step { tail, .. }) = &mut self.entries.get_mut(&left)?.carrier else {
            return None;
        };
        *tail = child;
        // Keep a detached candidate's old holder even when its owner has
        // moved to a new SSA local. Only a successful grouped fold replaces it.
        if left == next {
            let removed = self.entries.get_mut(&previous)?;
            removed.phase = Phase::Detached;
            removed.opening_action = None;
        }
        self.entries.get_mut(&holder)?.parameters[before] = parameters[before];
        Some(())
    }

    pub(super) fn propose_local_change(
        &mut self,
        predicate: HirPredicateId,
        holder: u32,
        body: &InductiveDefinition<HirTypeId>,
        parameters: &[HirLocalId],
    ) {
        let Some(entry) = self.entries.get(&holder) else {
            return;
        };
        let Some(Carrier::Step { tail, .. }) = entry.carrier else {
            return;
        };
        if entry.predicate == predicate
            && entry.phase == Phase::Open
            && self
                .entries
                .get(&tail)
                .is_some_and(|e| e.phase == Phase::Closed && e.carrier == Some(Carrier::Base))
            && body.local_address_change(&entry.parameters, parameters)
        {
            self.entries.get_mut(&holder).unwrap().parameters = parameters.to_vec();
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn select(
        &self,
        predicate: HirPredicateId,
        parameters: &[HirLocalId],
        head: HirLocalId,
        base: bool,
        child: &[Option<HirLocalId>],
        operation: Op,
    ) -> Result<Carrier<HirLocalId>, &'static str> {
        let holder = self.action_holder(predicate, parameters, head)?;
        let inserting = operation == Op::Fold
            && self.entries.get(&holder).is_some_and(|e| {
                e.phase == Phase::Detached
                    && e.root == head
                    && e.predicate == predicate
                    && self.entries.values().any(|p| {
                        p.phase == Phase::Open
                            && p.predicate == predicate
                            && matches!(p.carrier, Some(Carrier::Step{tail,..}) if tail==holder)
                    })
            });
        if !inserting && let Some(entry) = self.entries.get(&holder) {
            let carrier = match entry.carrier {
                Some(carrier) => carrier,
                None if operation != Op::Finish => Carrier::Opaque {
                    head,
                    // Synthetic holder namespace, never a runtime local or a
                    // resource identity. Independent consumers check occupancy.
                    tail: Some(self.opaque_tail(holder)?),
                },
                None => return Err("opaque inductive input cannot be finished directly"),
            };
            if entry.root != head || entry.predicate != predicate || entry.parameters != parameters
            {
                return Err(
                    "inductive holder declaration or arguments changed within source region",
                );
            }
            if entry.phase == Phase::Detached && operation == Op::Finish {
                return Ok(carrier);
            }
            let expected = match operation {
                Op::Fold | Op::Finish => Phase::Open,
                Op::Unfold => Phase::Closed,
            };
            if entry.phase != expected {
                return Err("inductive action requires a matching preceding local fold or unfold");
            }
            if let Carrier::Opaque {
                tail: Some(tail), ..
            } = carrier
                && operation == Op::Unfold
                && (self.entries.contains_key(&tail) || self.tails.contains_key(&tail))
            {
                return Err("opaque tail destination is already occupied");
            }
            if let Carrier::Opaque {
                tail: Some(tail), ..
            } = carrier
                && operation == Op::Fold
                && self
                    .tails
                    .get(&tail)
                    .is_none_or(|t| t.parent != holder || t.phase != Phase::Closed)
            {
                return Err("opaque refold requires its original tail candidate to be returned");
            }
            if let Carrier::Step { tail, .. } = carrier {
                let phase = self.phase(tail).ok_or("missing original tail candidate")?;
                let valid = match operation {
                    Op::Fold => phase == Phase::Closed,
                    Op::Unfold => phase == Phase::Hidden,
                    Op::Finish => matches!(phase, Phase::Closed | Phase::Finished),
                };
                if !valid {
                    return Err("inductive action requires its original closed or finished tail");
                }
            }
            return Ok(carrier);
        }
        if operation != Op::Fold {
            return Err("inductive action requires a preceding fold in the same source region");
        }
        if base {
            return Ok(Carrier::Base);
        }
        let eligible = || {
            self.entries
                .iter()
                .filter(|(id, entry)| {
                    **id != holder
                        && entry.predicate == predicate
                        && entry.phase == Phase::Closed
                        && entry.parameters.len() == child.len()
                })
                .map(|(id, entry)| {
                    (
                        *id,
                        entry
                            .parameters
                            .iter()
                            .copied()
                            .map(Some)
                            .collect::<Vec<_>>(),
                    )
                })
                .chain(
                    self.tails
                        .iter()
                        .filter(|(id, t)| {
                            **id != holder
                                && t.predicate == predicate
                                && t.phase == Phase::Closed
                                && t.parameters.len() == child.len()
                        })
                        .map(|(id, t)| (*id, t.parameters.clone())),
                )
        };
        let mut matching = eligible().filter(|(_, parameters)| {
            parameters
                .iter()
                .zip(child)
                .all(|(actual, known)| actual.is_none() || known.is_none() || actual == known)
        });
        // Prefer the unique syntactically matching request. Distinct local IDs
        // cannot prove distinct values: if none matches, a sole eligible tail
        // may still be checked by the resource consumer. Never guess among
        // multiple remaining candidates or retry after a resource failure.
        let tail = if let Some((tail, _)) = matching.next() {
            if matching.next().is_some() {
                return Err("inductive step has ambiguous local tail candidates");
            }
            tail
        } else {
            let mut remaining = eligible();
            let Some((tail, _)) = remaining.next() else {
                return Err(
                    "inductive step requires resource-checked tail selection: no local candidate",
                );
            };
            if remaining.next().is_some() {
                return Err("inductive step has ambiguous local tail candidates");
            }
            tail
        };
        Ok(Carrier::Step { head, tail })
    }

    pub(super) fn live_opening(&self, source: crate::InductiveOpenedInput) -> bool {
        self.entries.get(&source.holder).is_some_and(|entry| {
            entry.phase == Phase::Open && entry.opening_action == Some(source.action)
        })
    }

    pub(super) fn finish_tail(&self, holder: u32, carrier: Carrier<HirLocalId>) -> Option<u32> {
        if self.phase(holder) == Some(Phase::Detached) {
            return None;
        }
        match carrier {
            Carrier::Base | Carrier::Opaque { .. } => None,
            Carrier::Step { tail, .. } => {
                (self.phase(tail) != Some(Phase::Finished)).then_some(tail)
            }
        }
    }

    fn phase(&self, holder: u32) -> Option<Phase> {
        if self.frontier.is_some_and(|p| p.tail == holder) {
            return Some(Phase::Hidden);
        }
        self.entries
            .get(&holder)
            .map(|e| e.phase)
            .or_else(|| self.tails.get(&holder).map(|t| t.phase))
    }
    fn set_phase(&mut self, holder: u32, phase: Phase) {
        if let Some(entry) = self.entries.get_mut(&holder) {
            entry.phase = phase;
        } else if let Some(tail) = self.tails.get_mut(&holder) {
            tail.phase = phase;
        }
    }

    /// Commit only after all source inputs have been checked. Tombstones prevent
    /// rebinding a finished child holder to a different empty token (ABA). Actual
    /// instance identity and finish receipts are still checked by the consumer.
    pub(super) fn record(
        &mut self,
        action_id: u32,
        predicate: HirPredicateId,
        root: HirLocalId,
        request: &Request<HirLocalId, HirLocalId>,
        child: Vec<Option<HirLocalId>>,
    ) {
        if matches!(
            request.kind,
            Kind::Fold {
                carrier: Carrier::Opaque { .. },
                ..
            } | Kind::Unfold {
                carrier: Carrier::Opaque { .. },
                ..
            }
        ) {
            let entry = self.entries.get_mut(&request.holder).unwrap();
            entry.phase = if matches!(request.kind, Kind::Unfold { .. }) {
                Phase::Open
            } else {
                Phase::Closed
            };
            entry.opening_action = None;
            let carrier = match request.kind {
                Kind::Fold { carrier, .. } | Kind::Unfold { carrier, .. } => carrier,
                _ => unreachable!(),
            };
            if let Carrier::Opaque {
                tail: Some(tail), ..
            } = carrier
            {
                if matches!(request.kind, Kind::Unfold { .. }) {
                    self.tails.insert(
                        tail,
                        Tail {
                            parent: request.holder,
                            predicate,
                            parameters: child,
                            phase: Phase::Closed,
                        },
                    );
                } else {
                    self.tails.remove(&tail);
                    self.entries.remove(&tail);
                }
            }
            if let Some(tail) = self.tails.get_mut(&request.holder) {
                tail.phase = if matches!(request.kind, Kind::Unfold { .. }) {
                    Phase::Open
                } else {
                    Phase::Closed
                };
            }
            return;
        }
        match request.kind {
            Kind::Concatenate { .. } | Kind::Split { .. } => {
                unreachable!("recorded by explicit auxiliary binding")
            }
            Kind::Fold { carrier, .. } => {
                if let Carrier::Step { tail, .. } = carrier {
                    self.set_phase(tail, Phase::Hidden);
                }
                self.entries.insert(
                    request.holder,
                    Entry {
                        predicate,
                        root,
                        parameters: request.parameters.clone(),
                        carrier: Some(carrier),
                        phase: Phase::Closed,
                        opening_action: None,
                    },
                );
            }
            Kind::Unfold { carrier, .. } => {
                if let Carrier::Step { tail, .. } = carrier
                    && self.frontier.is_some_and(|p| p.tail == tail)
                {
                    self.frontier = None;
                    self.tails.insert(
                        tail,
                        Tail {
                            parent: request.holder,
                            predicate,
                            parameters: child,
                            phase: Phase::Hidden,
                        },
                    );
                }
                let entry = self.entries.get_mut(&request.holder).unwrap();
                entry.phase = Phase::Open;
                entry.opening_action = Some(action_id);
                if let Carrier::Step { tail, .. } = carrier {
                    self.set_phase(tail, Phase::Closed);
                }
            }
            Kind::Finish { .. } => {
                self.entries.get_mut(&request.holder).unwrap().phase = Phase::Finished;
            }
        }
    }
}

/// Substitute only local-valued terms. A field/default expression is deliberately
/// unknown here: a unique candidate is a request, never evidence about the heap.
pub(super) fn child_local(
    term: &InductiveTerm<HirTypeId>,
    body: &InductiveDefinition<HirTypeId>,
    parameters: &[HirLocalId],
    witnesses: &[Option<HirLocalId>],
) -> Option<HirLocalId> {
    let mut term = term;
    use crate::predicate_logic::{LogicBinder, LogicNodeKind};
    for _ in 0..=body.step.witnesses.len() {
        let witness = match term {
            InductiveTerm::Parameter(index) => return parameters.get(*index as usize).copied(),
            InductiveTerm::Witness {
                branch: BranchId::Step,
                index,
            } => *index,
            InductiveTerm::Scalar {
                branch: BranchId::Step,
                expression,
            } => match &expression.nodes.get(expression.root as usize)?.kind {
                LogicNodeKind::Binder(LogicBinder::Parameter(index)) => {
                    return parameters.get(*index as usize).copied();
                }
                LogicNodeKind::Binder(LogicBinder::Existential(index)) => *index,
                _ => return None,
            },
            _ => return None,
        };
        if let Some(local) = witnesses.get(witness as usize).copied().flatten() {
            return Some(local);
        }
        term = body
            .step
            .witnesses
            .get(witness as usize)?
            .default
            .as_ref()?;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_branch_candidates_recover_only_the_same_original_roots() {
        let predicate = HirPredicateId::new(0);
        let root = HirLocalId::new(0);
        let end = HirLocalId::new(1);
        let view = HirLocalId::new(2);
        let mut incoming = Bindings::default();
        incoming
            .seed_opaque(predicate, vec![root, end], root)
            .unwrap();
        incoming.entries.get_mut(&0).unwrap().phase = Phase::Open;
        incoming.tails.insert(
            u32::MAX,
            Tail {
                parent: 0,
                predicate,
                parameters: vec![None, Some(end)],
                phase: Phase::Open,
            },
        );
        incoming.entries.insert(
            u32::MAX,
            Entry {
                predicate,
                root: view,
                parameters: vec![view, end],
                carrier: None,
                phase: Phase::Open,
                opening_action: None,
            },
        );
        incoming.tails.insert(
            u32::MAX - 1,
            Tail {
                parent: u32::MAX,
                predicate,
                parameters: vec![None, Some(end)],
                phase: Phase::Closed,
            },
        );
        let mut closed = Bindings::default();
        closed
            .seed_opaque(predicate, vec![root, end], root)
            .unwrap();
        let merged = incoming.merge_branches(&closed, &closed);
        assert!(merged.entries == closed.entries && merged.tails.is_empty());
        for fault in 0..5 {
            let mut bad = closed.clone();
            match fault {
                0 => {
                    bad.entries.get_mut(&0).unwrap().phase = Phase::Open;
                }
                1 => {
                    bad.entries.get_mut(&0).unwrap().root = view;
                }
                2 => {
                    bad.entries.get_mut(&0).unwrap().parameters[1] = view;
                }
                3 => {
                    bad.entries.clear();
                }
                _ => {
                    bad.tails = incoming.tails.clone();
                }
            }
            assert!(
                incoming.merge_branches(&bad, &closed).entries.is_empty(),
                "left fault {fault}"
            );
            assert!(
                incoming.merge_branches(&closed, &bad).entries.is_empty(),
                "right fault {fault}"
            );
        }
        assert!(incoming.entries[&0].phase == Phase::Open);
        assert_eq!(
            incoming.tails.len(),
            2,
            "selection does not mutate incoming requests"
        );
    }

    #[test]
    fn ambiguous_selection_is_rejected_without_preferring_order_or_changing_candidates() {
        // Selection must neither guess among candidates nor consume them.
        let predicate = HirPredicateId::new(0);
        let head = HirLocalId::new(0);
        let end = HirLocalId::new(1);
        let first = HirLocalId::new(2);
        let second = HirLocalId::new(3);
        let mut bindings = Bindings::default();
        for root in [first, second] {
            bindings.entries.insert(
                root.get(),
                Entry {
                    predicate,
                    root,
                    parameters: vec![root, end],
                    carrier: Some(Carrier::Base),
                    phase: Phase::Closed,
                    opening_action: None,
                },
            );
        }
        assert_eq!(
            bindings.select(
                predicate,
                &[head, end],
                head,
                false,
                &[None, Some(end)],
                Op::Fold
            ),
            Err("inductive step has ambiguous local tail candidates")
        );
        assert_eq!(
            bindings.select(
                predicate,
                &[head, end],
                head,
                false,
                &[Some(second), Some(end)],
                Op::Fold
            ),
            Ok(Carrier::Step {
                head,
                tail: second.get()
            })
        );
        assert!(
            bindings
                .entries
                .values()
                .all(|entry| entry.phase == Phase::Closed)
        );
        let different = HirLocalId::new(4);
        assert_eq!(
            bindings.select(
                predicate,
                &[head, end],
                head,
                false,
                &[Some(different), Some(different)],
                Op::Fold
            ),
            Err("inductive step has ambiguous local tail candidates")
        );
        bindings.entries.remove(&first.get());
        assert_eq!(
            bindings.select(
                predicate,
                &[head, end],
                head,
                false,
                &[Some(different), Some(different)],
                Op::Fold
            ),
            Ok(Carrier::Step {
                head,
                tail: second.get()
            })
        );
        assert!(bindings.entries[&second.get()].phase == Phase::Closed);
    }
}

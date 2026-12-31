//! Instantiate the constructor equation of the declared segment at its
//! exposed frontier. The stored links and the linear envelope are different
//! projections: packing two results does not write an edge between them.
use super::*;
use crate::predicate_logic::delivery::word::{Cells, Cut, Side, Strict, expose};

struct Product {
    word: Vec<Node>,
    separate: Option<Node>,
    open_tail: bool,
}

impl Product {
    fn cells(&self) -> Cells<Node> {
        let mut cells = Cells::new();
        expose(&mut cells, &self.word, true, self.open_tail).unwrap();
        if let Some(item) = self.separate {
            expose(&mut cells, &[item], false, false).unwrap();
        }
        cells
    }

    fn slots(&self, packed: bool) -> Slots {
        let mut slots = Slots::new();
        let mut tail = if self.open_tail { Opaque } else { Empty };
        for &node in self.word.iter().rev() {
            slots.insert(node, tail);
            tail = Attached(node);
        }
        if let Some(item) = self.separate {
            slots.insert(item, if packed { tail } else { Empty });
        }
        slots
    }
}

pub(in crate::verifier::resource::inductive::extraction) struct Boundary {
    pub(in crate::verifier::resource::inductive::extraction) input: Slots,
    pub(in crate::verifier::resource::inductive::extraction) output: Slots,
    pub(in crate::verifier::resource::inductive::extraction) result: Option<Node>,
    pub(in crate::verifier::resource::inductive::extraction) before: Cells<Node>,
    pub(in crate::verifier::resource::inductive::extraction) after: Cells<Node>,
    // Actual strict call result operand, not the parent's exit label.
    child: Option<Node>,
    pub(super) writes: Cells<Node>,
}

impl Boundary {
    fn between(before: Product, after: Product) -> Self {
        // The only local stores are changes to *exposed* incidences. A
        // strict-child IH already accounts for its own internal stores.
        let old = before.cells();
        let new = after.cells();
        let mut writes = new.clone();
        writes.retain(|key, value| old.get(key) != Some(value));
        Self {
            input: before.slots(false),
            output: after.slots(true),
            result: Some(after.separate.unwrap_or(after.word[0])),
            child: None,
            before: old,
            after: new,
            writes,
        }
    }

    pub(in crate::verifier::resource::inductive::extraction) fn child_detached(
        &self,
    ) -> Option<bool> {
        let returned = self.child?;
        let binding = self.application()?;
        binding.reclose(&self.segment_input()?.word, returned)?;
        Some(returned != binding.child)
    }

    pub(super) fn recursive(&self) -> bool {
        self.child.is_some()
    }

    // The address equation alone cannot authorize a call. Match each edge
    // against the original reservation, including the incoming predecessor.
    pub(in crate::verifier::resource::inductive::extraction) fn application(
        &self,
    ) -> Option<Strict<Node>> {
        let binding = Strict::bind(Root, |owner| {
            let Attached(next) = *self.input.get(&owner)? else {
                return None;
            };
            (self.read(owner, true)? == Address(next) && self.read(next, false)? == Address(owner))
                .then_some(next)
        })?;
        Self::order(binding.parent, &self.input)?;
        (self.input.get(&binding.tail) == Some(&Opaque)
            && !self.before.contains_key(&(binding.tail, Side::Next)))
        .then_some(binding)
    }

    // A fresh binder in this scope, not a fresh physical allocation. The
    // chosen spelling must not determine what stays in the child segment.
    fn answer(&self, hit: bool) -> Option<Node> {
        let binding = self.application()?;
        if hit {
            [Child, Rest, Selected]
                .into_iter()
                .find(|n| !self.input.contains_key(n))
        } else {
            Some(binding.child)
        }
    }

    pub(in crate::verifier::resource::inductive::extraction) fn child_operand(
        &self,
    ) -> Option<Node> {
        let returned = self.child?;
        self.application()?.handoff(returned)?;
        Some(returned)
    }

    // Only the actual call exchanges the two non-frame operands. The
    // parent's empty slot stays empty, even if its link still names a child.
    pub(super) fn descend(&mut self, slots: &mut Slots, hit: bool) -> Option<Node> {
        let binding = self.application()?;
        let mut expected = self.input.clone();
        expected.insert(binding.parent, Empty);
        if self.recursive() || *slots != expected {
            return None;
        }
        let handoff = binding.handoff(self.answer(hit)?)?;
        if let Some(hidden) = handoff.hidden {
            expected.remove(&hidden)?;
        }
        expected.insert(handoff.carrier, Attached(handoff.reserved));
        expected.insert(handoff.reserved, Opaque);
        *slots = expected;
        self.child = Some(handoff.carrier);
        self.child
    }

    pub(super) fn framed_link(&self, owner: Node, forward: bool) -> Option<Term> {
        let binding = self.application()?;
        let input = self.segment_input()?;
        let remaining = binding.reclose(&input.word, self.child?)?;
        // The incoming incidence survives on both sides. The read still
        // needs the actual operand's permission, not its address.
        let edge = remaining.windows(2).find(|w| w[1] == binding.child)?;
        match (owner, forward) {
            (n, true) if n == edge[0] => Some(Address(edge[1])),
            (n, false) if n == edge[1] => Some(Address(edge[0])),
            _ => None,
        }
    }

    // Bind the formal pre-state to an audited spine. An opaque name
    // exposes just the head of a nonempty suffix. An independent input
    // must pay for exactly one remaining singleton. These coordinates
    // do not authorize a read, write or transport by themselves.
    pub(in crate::verifier::resource::inductive::extraction) fn operands<T>(
        &self,
        mut spine: impl Iterator<Item = T>,
        independent: Option<T>,
    ) -> Option<BTreeMap<Node, T>> {
        let mut bound = BTreeMap::new();
        let mut next = Root;
        loop {
            if bound.insert(next, spine.next()?).is_some() {
                return None;
            }
            match self.input.get(&next)? {
                Attached(child) => next = *child,
                Empty if spine.next().is_some() => return None,
                Empty | Opaque => break,
            }
        }
        if let Some(item) = independent {
            let (&name, slot) = self.input.iter().find(|(k, _)| !bound.contains_key(*k))?;
            if *slot != Empty {
                return None;
            }
            bound.insert(name, item);
        }
        (bound.len() == self.input.len()).then_some(bound)
    }

    fn segment_input(&self) -> Option<Product> {
        let word = Self::order(Root, &self.input)?;
        let open_tail = self.input.get(word.last()?)? == &Opaque;
        Some(Product {
            word,
            separate: None,
            open_tail,
        })
    }

    // At entry only the root is exposed. In the inverse direction the
    // independent member is a separate operand, not the first successor.
    pub(in crate::verifier::resource::inductive::extraction) fn start(inverse: bool) -> Self {
        Self::open(&Product {
            word: vec![Root],
            separate: inverse.then_some(Child),
            open_tail: true,
        })
    }

    // Specialize an unopened continuation to Base or Step. Repeated reads
    // consult `before`, never the current permission slot after a detach.
    pub(in crate::verifier::resource::inductive::extraction) fn reveal(
        &mut self,
        owner: Node,
        present: bool,
    ) -> Option<Slot> {
        if self.input.get(&owner) != Some(&Opaque) || self.recursive() {
            return None;
        }
        // Reserve a fresh formal name, skipping the independent argument
        // if present. The last opaque operand is not open for another read.
        let next = [Child, Rest]
            .into_iter()
            .find(|n| !self.input.contains_key(n))?;
        let slot = if present {
            self.input.insert(next, Opaque);
            self.before.insert((next, Side::Previous), Some(owner));
            Attached(next)
        } else {
            Empty
        };
        self.before
            .insert((owner, Side::Next), present.then_some(next));
        self.input.insert(owner, slot);
        Some(slot)
    }

    pub(super) fn read(&self, owner: Node, forward: bool) -> Option<Term> {
        let side = if forward { Side::Next } else { Side::Previous };
        Some(self.before.get(&(owner, side))?.map_or(Null, Address))
    }

    #[cfg(test)]
    pub(super) fn premise(case: Case) -> Self {
        let mut premise = Self::start(false);
        premise.reveal(Root, case.has_child()).unwrap();
        if case.has_child() {
            premise.reveal(Child, case.has_suffix()).unwrap();
        }
        premise
    }

    pub(super) fn observed_prefix(row: &Questions) -> Option<Self> {
        let mut premise = Self::start(false);
        for (owner, present) in row.links() {
            premise.reveal(owner, present)?;
        }
        Some(premise)
    }

    // Rename a proposed child's root to the actual strict argument. Compare
    // every exposed incidence until either side reaches its opaque tail.
    // A known end is incompatible with a known successor, not with an
    // unopened suffix. The two namespaces must not be compared by name.
    pub(in crate::verifier::resource::inductive::extraction) fn admits_child(
        &self,
        candidate: &Self,
    ) -> Option<bool> {
        let mut parent = self.application()?.child;
        let mut child = Root;
        loop {
            match (*self.input.get(&parent)?, *candidate.input.get(&child)?) {
                (Opaque, _) | (_, Opaque) | (Empty, Empty) => return Some(true),
                (Attached(a), Attached(b)) => {
                    parent = a;
                    child = b;
                }
                _ => return Some(false),
            }
        }
    }

    pub(in crate::verifier::resource::inductive::extraction) fn frontier(
        row: &Questions,
        cut: Option<Cut>,
    ) -> Option<Self> {
        let premise = row.premise(false)?;
        let input = premise.segment_input()?;
        if (row.selected() == Some(true)) != cut.is_some()
            || (row.selected() == Some(false)) != row.child_result().is_some()
        {
            return None;
        }
        let child = match row.child_result() {
            Some(hit) => Some(premise.answer(hit)?),
            None => None,
        };
        Self::extraction(input, child, cut)
    }

    // The read operand is the direct child. Keep both contexts: neither
    // the outer root nor the unopened last operand can be removed.
    fn valid_gap(input: &Product, cut: Cut) -> bool {
        Self::open(input)
            .application()
            .is_some_and(|binding| cut.interior(&input.word) == Some(&binding.child))
    }

    // Reconstruct the equation from a submitted cut, not a predicted gap.
    fn extraction(input: Product, child: Option<Node>, cut: Option<Cut>) -> Option<Self> {
        let mut boundary = Self::open(&input);
        // A closed endpoint has neither a local cut nor a strict call.
        // An open interior must discharge exactly one of those obligations.
        if child.is_some() && cut.is_some() || input.open_tail != (child.is_some() || cut.is_some())
        {
            return None;
        }
        if let Some(returned) = child {
            let binding = boundary.application()?;
            let residual = Product {
                word: binding.reclose(&input.word, returned)?.to_vec(),
                separate: (returned != binding.child).then_some(returned),
                open_tail: true,
            };
            boundary.child = Some(returned);
            boundary.output = residual.slots(true);
            boundary.after = residual.cells();
            boundary.result = Some(residual.separate.unwrap_or(binding.parent));
            return Some(boundary);
        }
        let Some(cut) = cut else {
            boundary.output.clone_from(&boundary.input);
            boundary.after.clone_from(&boundary.before);
            boundary.result = input.word.first().copied();
            return Some(boundary);
        };
        if !Self::valid_gap(&input, cut) {
            return None;
        }
        let mut word = cut.split().instantiate(&[&input.word])?;
        let separate = Some(word.pop()?);
        let open_tail = input.open_tail;
        Some(Self::between(
            input,
            Product {
                word,
                separate,
                open_tail,
            },
        ))
    }

    pub(super) fn resolve(&self, returned: Node, slots: &Slots) -> Option<(Self, Option<Cut>)> {
        let input = self.segment_input()?;
        let order = Self::order(returned, slots)?;
        let cut = if self.recursive() || returned == Root {
            None
        } else {
            Some(Cut::recover(&order[1..], &[returned], &input.word)?)
        };
        let result = Self::extraction(input, self.child, cut)?;
        (result.result == Some(returned) && result.output == *slots).then_some((result, cut))
    }

    fn independent(suffix: bool) -> Product {
        let mut word = vec![Root];
        if suffix {
            word.push(Rest);
        }
        Product {
            word,
            separate: Some(Child),
            open_tail: suffix,
        }
    }

    // Only an input premise. Until the actual transports are known there
    // is no proposed placement, no output chain and no authorized write set.
    #[cfg(test)]
    pub(super) fn pending(suffix: bool) -> Self {
        Self::open(&Self::independent(suffix))
    }

    fn open(before: &Product) -> Self {
        Self {
            input: before.slots(false),
            before: before.cells(),
            output: Slots::new(),
            after: Cells::new(),
            result: None,
            child: None,
            writes: Cells::new(),
        }
    }

    fn order(returned: Node, slots: &Slots) -> Option<Vec<Node>> {
        let mut word = Vec::new();
        let mut next = returned;
        loop {
            if word.contains(&next) {
                return None;
            }
            word.push(next);
            match slots.get(&next)? {
                Attached(n) => next = *n,
                Opaque | Empty => break,
            }
        }
        if word.len() != slots.len() {
            return None;
        }
        Some(word)
    }

    pub(super) fn placement(&self, returned: Node, slots: &Slots) -> Option<(Self, Cut)> {
        let suffix = self.input.contains_key(&Rest);
        let word = Self::order(returned, slots)?;
        let cut = Cut::recover(&Self::independent(suffix).word, &[Child], &word)?;
        let result = Self::insertion(suffix, cut)?;
        (result.output == *slots).then_some((result, cut))
    }

    pub(in crate::verifier::resource::inductive::extraction) fn insertion(
        suffix: bool,
        cut: Cut,
    ) -> Option<Self> {
        let before = Self::independent(suffix);
        // The outer owner must survive. An opaque tail is a whole context:
        // there is no proof of a writable gap beyond it.
        if cut.left == 0
            || cut.middle != 1
            || cut.left.checked_add(cut.right)? != before.word.len()
            || (suffix && cut.right == 0)
        {
            return None;
        }
        let word = cut.join().instantiate(&[&before.word, &[Child]])?;
        Some(Self::between(
            before,
            Product {
                word,
                separate: None,
                open_tail: suffix,
            },
        ))
    }

    pub(super) fn write(&self, layout: &Layout, node: Node, field: VirFieldId) -> Option<Term> {
        let side = if field == layout.forward {
            Side::Next
        } else if field == layout.backward {
            Side::Previous
        } else {
            return None;
        };
        Some(self.writes.get(&(node, side))?.map_or(Null, Address))
    }
}

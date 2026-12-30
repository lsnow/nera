//! Instantiate the constructor equation of the declared segment at its
//! exposed frontier. The stored links and the linear envelope are different
//! projections: packing two results does not write an edge between them.
use super::*;
use crate::predicate_logic::delivery::word::{Cells, Cut, Side, expose};

struct Product {
    word: Vec<Node>,
    separate: Option<Node>,
    open_tail: bool,
}

impl Product {
    fn segment(occupied: bool, open_tail: bool) -> Self {
        let mut word = vec![Root];
        if occupied {
            word.push(Child);
        }
        if open_tail {
            word.push(Rest);
        }
        Self {
            word,
            separate: None,
            open_tail,
        }
    }

    // This is the strict child's premise, not the parent result. On an IH
    // hit the old tail is no longer addressable, even if its head was the
    // selected member. Its replacement remains opaque inside the child.
    fn suffix(&self, hit: bool) -> Self {
        let mut word = self.word[1..].to_vec();
        if hit {
            word.truncate(1);
        }
        Self {
            word,
            separate: hit.then_some(Selected),
            open_tail: self.open_tail,
        }
    }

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
    child: Option<bool>,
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
        self.child
    }

    pub(super) fn recursive(&self) -> bool {
        self.child.is_some()
    }

    // Open the IH only at the actual call, after taking the direct child.
    // Its parent is framed and its opaque continuation is still attached.
    pub(super) fn descend(&mut self, slots: &mut Slots, hit: bool) -> Option<Node> {
        let mut expected = self.input.clone();
        if self.child.is_some()
            || expected.insert(Root, Empty) != Some(Attached(Child))
            || expected.get(&Child) != Some(&Attached(Rest))
            || expected.get(&Rest) != Some(&Opaque)
            || *slots != expected
        {
            return None;
        }
        let input = self.segment_input()?;
        let child = input.suffix(hit);
        let result = child.separate.unwrap_or(child.word[0]);
        *slots = child.slots(true);
        slots.insert(Root, Empty);
        self.child = Some(result != Child);
        Some(result)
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

    // No IH, parent output, local cut or write equation at entry.
    pub(super) fn premise(case: Case) -> Self {
        Self::open(&Product::segment(case.has_child(), case.has_suffix()))
    }

    pub(in crate::verifier::resource::inductive::extraction) fn frontier(
        row: &Questions,
        cut: Option<Cut>,
    ) -> Option<Self> {
        let case = row.case()?;
        let input = Product::segment(row.present(Root)?, row.present(Child) == Some(true));
        Self::extraction(input, row.child_result(), case, cut)
    }

    // The read operand is the direct child. Keep both contexts: neither
    // the outer root nor the unopened last operand can be removed.
    pub(in crate::verifier::resource::inductive::extraction) fn valid_split(
        row: &Questions,
        cut: Cut,
    ) -> bool {
        Self::valid_gap(
            &Product::segment(
                row.present(Root) == Some(true),
                row.present(Child) == Some(true),
            ),
            cut,
        )
    }

    fn valid_gap(input: &Product, cut: Cut) -> bool {
        cut.left != 0
            && cut.right != 0
            && cut.middle == 1
            && input.word.get(cut.left) == Some(&Child)
            && cut
                .left
                .checked_add(cut.middle)
                .and_then(|n| n.checked_add(cut.right))
                == Some(input.word.len())
    }

    // Reconstruct the equation from a submitted cut, not a predicted gap.
    fn extraction(
        input: Product,
        child: Option<bool>,
        case: Case,
        cut: Option<Cut>,
    ) -> Option<Self> {
        let mut boundary = Self::open(&input);
        boundary.child = child;
        if Case::observed(
            input.word.contains(&Child),
            input.word.contains(&Child).then_some(input.open_tail),
            cut.is_some(),
            child,
        )? != case
        {
            return None;
        }
        if let Some(hit) = child {
            let mut residual = input.suffix(hit);
            residual.word.insert(0, Root);
            boundary.output = residual.slots(true);
            boundary.after = residual.cells();
            boundary.result = Some(residual.separate.unwrap_or(Root));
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

    pub(super) fn resolve(
        &self,
        case: Case,
        returned: Node,
        slots: &Slots,
    ) -> Option<(Self, Option<Cut>)> {
        let input = self.segment_input()?;
        let order = Self::order(returned, slots)?;
        let cut = if self.recursive() || returned == Root {
            None
        } else {
            Some(Cut::recover(&order[1..], &[returned], &input.word)?)
        };
        let result = Self::extraction(input, self.child, case, cut)?;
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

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

struct ChildCall {
    input: Slots,
    output: Slots,
    result: Node,
}

pub(in crate::verifier::resource::inductive::extraction) struct Boundary {
    pub(in crate::verifier::resource::inductive::extraction) input: Slots,
    pub(in crate::verifier::resource::inductive::extraction) output: Slots,
    pub(in crate::verifier::resource::inductive::extraction) result: Node,
    pub(in crate::verifier::resource::inductive::extraction) before: Cells<Node>,
    pub(in crate::verifier::resource::inductive::extraction) after: Cells<Node>,
    child: Option<ChildCall>,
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
            result: after.separate.unwrap_or(after.word[0]),
            child: None,
            before: old,
            after: new,
            writes,
        }
    }

    pub(super) fn recursive(&self) -> bool {
        self.child.is_some()
    }

    pub(super) fn descend(&self, slots: &mut Slots) -> Option<Node> {
        let call = self.child.as_ref()?;
        if *slots != call.input {
            return None;
        }
        slots.clone_from(&call.output);
        Some(call.result)
    }

    pub(in crate::verifier::resource::inductive::extraction) fn selection(case: Case) -> Self {
        let mut word = vec![Root];
        if case.has_child() {
            word.push(Child);
        }
        let open_tail = case.has_suffix();
        if open_tail {
            word.push(Rest);
        }
        let input = Product {
            word,
            separate: None,
            open_tail,
        };
        match case.take_here() {
            Some(true) => {
                let cut = Cut {
                    left: 1,
                    middle: 1,
                    right: 1,
                };
                let mut word = cut.split().instantiate(&[&input.word]).unwrap();
                let separate = word.pop();
                Self::between(
                    input,
                    Product {
                        word,
                        separate,
                        open_tail,
                    },
                )
            }
            Some(false) => {
                // Apply the IH to the strict suffix, framing only the parent.
                // A miss preserves the entire suffix. On a hit its tail is
                // existential again and the old Rest is no longer addressable.
                let mut cut = input.slots(false);
                cut.insert(Root, Empty);
                let mut child = Product {
                    word: input.word[1..].to_vec(),
                    separate: None,
                    open_tail,
                };
                if case.child_result() == Some(true) {
                    child.word.truncate(1);
                    child.separate = Some(Selected);
                }
                let mut output = child.slots(true);
                output.insert(Root, Empty);
                let call = ChildCall {
                    input: cut,
                    output,
                    result: child.separate.unwrap_or(child.word[0]),
                };
                child.word.insert(0, Root);
                Self {
                    input: input.slots(false),
                    output: child.slots(true),
                    result: child.separate.unwrap_or(Root),
                    child: Some(call),
                    before: input.cells(),
                    after: child.cells(),
                    writes: Cells::new(),
                }
            }
            _ => {
                let after = Product {
                    word: input.word.clone(),
                    separate: None,
                    open_tail,
                };
                Self::between(input, after)
            }
        }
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
        let before = Self::independent(suffix);
        Self {
            input: before.slots(false),
            before: before.cells(),
            output: Slots::new(),
            after: Cells::new(),
            result: Root,
            child: None,
            writes: Cells::new(),
        }
    }

    pub(super) fn placement(&self, returned: Node, slots: &Slots) -> Option<Cut> {
        let suffix = self.input.contains_key(&Rest);
        let mut word = Vec::new();
        let mut next = returned;
        loop {
            if word.contains(&next) {
                return None;
            }
            word.push(next);
            match slots.get(&next)? {
                Attached(n) => next = *n,
                Opaque if suffix && next == Rest => break,
                Empty if !suffix => break,
                _ => return None,
            }
        }
        if word.len() != slots.len() {
            return None;
        }
        Cut::recover(&Self::independent(suffix).word, &[Child], &word)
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

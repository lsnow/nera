//! One constructor step. Symbols denote positions in the separated input,
//! never physical addresses. Only SSA owner moves and real attachment edges
//! transport authority. Both possible IH results are checked at the caller.
use super::*;
mod partition;
mod product;
#[cfg(test)]
mod tests;
pub(super) use partition::{Question, Questions};
pub(super) use product::Boundary;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Singleton,
    LastChild,
    Here,
    ThereMiss,
    ThereHit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Node {
    Root,
    Local(usize),
}

impl Node {
    pub(super) fn fresh(mut used: impl FnMut(Self) -> bool) -> Option<Self> {
        (0..=usize::MAX).map(Self::Local).find(|&n| !used(n))
    }
}

// Independent item in the insertion ABI. The other historical names are
// only for differential tests, never a domain of available binders.
pub(super) const ITEM: Node = Node::Local(0);
#[cfg(test)]
pub(super) const SUFFIX: Node = Node::Local(1);
#[cfg(test)]
pub(super) const ANSWER: Node = Node::Local(2);
use Node::Root;
#[cfg(test)]
use {ANSWER as Selected, ITEM as Child, SUFFIX as Rest};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Term {
    Address(Node),
    Null,
    Target,
    ChildKey(VirFieldId),
    Owner(Node),
    Field(Node, VirFieldId),
    Guard(bool),
    // A computed comparison has no assumed truth until a real branch
    // consumes this SSA origin. In particular it may die on the last item.
    Comparison(VirValueId, bool),
}
use Term::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Slot {
    Empty,
    Attached(Node),
    Opaque,
}
use Slot::*;

type Slots = BTreeMap<Node, Slot>;
impl Case {
    #[cfg(test)]
    fn input(self) -> Slots {
        match self {
            Self::Singleton => Slots::from([(Root, Empty)]),
            Self::LastChild => Slots::from([(Root, Attached(Child)), (Child, Empty)]),
            _ => Slots::from([
                (Root, Attached(Child)),
                (Child, Attached(Rest)),
                (Rest, Opaque),
            ]),
        }
    }
}

pub(super) struct Frame {
    // In the inverse step Child is the independent input. No path label
    // or supposed return value is available during execution.
    inverse: bool,
    #[cfg(test)]
    case: Option<Case>,
    boundary: Boundary,
    values: BTreeMap<VirValueId, Term>,
    slots: Slots,
    called: bool,
    // Once per changed cell. The schema supplies the actual field IDs.
    writes: BTreeMap<(Node, VirFieldId), Term>,
}

impl Frame {
    pub(super) fn start(inverse: bool) -> Self {
        let boundary = Boundary::start(inverse);
        Self {
            inverse,
            #[cfg(test)]
            case: None,
            values: BTreeMap::new(),
            slots: boundary.input.clone(),
            boundary,
            called: false,
            writes: BTreeMap::new(),
        }
    }
    pub(super) fn entry() -> Vec<Term> {
        vec![Address(Root), Owner(Root), Target]
    }
    pub(super) fn bind(&mut self, params: &[VirValue], args: Vec<Term>) {
        self.values = params.iter().map(|v| v.id).zip(args).collect();
    }
    pub(super) fn get(&self, id: VirValueId) -> Option<Term> {
        self.values.get(&id).copied()
    }
    pub(super) fn attached(&self, parent: Node) -> Option<Node> {
        match self.slots.get(&parent)? {
            Attached(child) => Some(*child),
            _ => None,
        }
    }
    fn define(&mut self, result: VirValue, value: Term) -> Option<()> {
        self.values.insert(result.id, value).is_none().then_some(())
    }
    fn owner(&self, id: VirValueId) -> Option<Node> {
        let Owner(node) = self.get(id)? else {
            return None;
        };
        Some(node)
    }
    fn take(&mut self, id: VirValueId) -> Option<Node> {
        let node = self.owner(id)?;
        self.values.remove(&id);
        Some(node)
    }
    fn no_owners(&self) -> bool {
        !self.values.values().any(|t| matches!(t, Owner(_)))
    }
    pub(super) fn forward(
        &self,
        target: &crate::VirBlockTarget,
        block: &crate::VirBasicBlock,
    ) -> Option<Vec<Term>> {
        let edge = BlockArguments::to(target, block)?;
        edge.coordinates.covers(
            self.values
                .iter()
                .filter_map(|(&id, term)| matches!(term, Owner(_)).then_some(id)),
        )?;
        target.arguments.iter().map(|&id| self.get(id)).collect()
    }

    // Only the branch relation of each constructor is available. In
    // particular the selector cannot name a node for any memory operation.
    fn equal(&self, left: Term, right: Term) -> Option<bool> {
        match (left, right) {
            (Null, Null) => Some(true),
            (Null, Address(n)) | (Address(n), Null) if self.slots.contains_key(&n) => Some(false),
            (Address(a), Address(b))
                if self.slots.contains_key(&a) && self.slots.contains_key(&b) =>
            {
                Some(a == b)
            }
            _ => None,
        }
    }
    fn read_link(
        &mut self,
        node: Node,
        forward: bool,
        choices: &mut impl walk::Choices,
    ) -> Option<Term> {
        if !self.writes.is_empty() || (self.inverse && (node != Root || !forward)) {
            return None;
        }
        if self.called {
            // Parent.next is framed. The other side, Child.prev, can
            // only be used once the returned child is independently held.
            // A reservation in the result is not yet that owner.
            if !forward && !self.values.values().any(|&v| v == Owner(node)) {
                return None;
            }
            return self.boundary.framed_link(node, forward);
        }
        // A predecessor is a consequence of the step that exposed this
        // operand. It is never a new question or a permission to detach.
        if forward && self.boundary.input.get(&node) == Some(&Opaque) {
            // The one-item algorithm stops at the first interior. This is
            // not a limit on how deeply a declaration can be instantiated.
            if self.boundary.application().is_some() {
                return None;
            }
            let slot = self.slots.get_mut(&node)?;
            if *slot != Opaque {
                return None;
            }
            *slot = self.boundary.reveal(node, choices.answer(false)?)?;
            if let Attached(next) = *slot
                && self.slots.insert(next, Opaque).is_some()
            {
                return None;
            }
        }
        self.boundary.read(node, forward)
    }
    // Both directions defer link equations until the actual owner chain
    // is known. A second write to the same incidence is never a repair.
    fn write(&mut self, node: Node, field: VirFieldId, value: Term) -> Option<()> {
        let std::collections::btree_map::Entry::Vacant(cell) = self.writes.entry((node, field))
        else {
            return None;
        };
        cell.insert(value);
        Some(())
    }

    pub(super) fn valid_write(&self, layout: &Layout, node: Node, field: VirFieldId) -> bool {
        self.writes
            .get(&(node, field))
            .is_some_and(|&value| self.boundary.write(layout, node, field) == Some(value))
    }
    #[cfg(test)]
    fn legacy_write(
        &mut self,
        layout: &Layout,
        node: Node,
        field: VirFieldId,
        value: Term,
    ) -> Option<()> {
        if self.case.is_none() {
            let expected = match node {
                Root if field == layout.forward => Address(Child),
                ITEM if field == layout.backward => Address(Root),
                ITEM if field == layout.forward && self.slots.contains_key(&Rest) => Address(Rest),
                SUFFIX if field == layout.backward => Address(Child),
                _ => return None,
            };
            return (expected == value && self.writes.insert((node, field), value).is_none())
                .then_some(());
        }
        if self.case != Some(Case::Here) {
            return None;
        }
        let expected = match node {
            Root if field == layout.forward => Address(Rest),
            SUFFIX if field == layout.backward => Address(Root),
            ITEM => Null,
            _ => return None,
        };
        (expected == value && self.writes.insert((node, field), value).is_none()).then_some(())
    }
    fn descend(
        &mut self,
        arguments: &[VirValueId],
        results: &[VirValue],
        choices: &mut impl walk::Choices,
    ) -> Option<()> {
        let [pointer, permission, selector] = arguments else {
            return None;
        };
        let [address, owner] = results else {
            return None;
        };
        // The *direct* child is still a whole, nonempty segment with the
        // parent's address as predecessor. Frame the parent and pass only
        // the child. No new premise about the length or target is needed.
        let binding = self.boundary.application()?;
        if self.inverse
            || self.called
            || !self.writes.is_empty()
            || self.get(*pointer) != Some(Address(binding.child))
            || self.get(*selector) != Some(Target)
            || self.take(*permission)? != binding.child
            || self
                .values
                .values()
                .filter(|v| matches!(v, Owner(_)))
                .copied()
                .ne([Owner(binding.parent)])
        {
            return None;
        }
        let result = self
            .boundary
            .descend(&mut self.slots, choices.answer(false)?)?;
        self.called = true;
        self.define(*address, Address(result))?;
        self.define(*owner, Owner(result))
    }
    pub(super) fn apply(
        &mut self,
        layout: &Layout,
        op: &I,
        choices: &mut impl walk::Choices,
    ) -> Option<()> {
        match *op {
            I::Constant {
                result,
                value: VirConstant::Bool(flag),
            } => self.define(result, Guard(flag)),
            I::Constant {
                result,
                value: VirConstant::NullPointer(access),
            } if access == layout.node => self.define(result, Null),
            I::PermissionMove { result, source } => {
                let original = self.take(source)?;
                self.define(result, Owner(original))
            }
            I::RawAddress {
                result,
                base,
                source_permission,
                raw_type,
            } if raw_type == layout.raw => {
                let node = self.owner(source_permission)?;
                (self.get(base)? == Address(node)).then_some(())?;
                self.define(result, Address(node))
            }
            I::FieldAddress {
                result,
                base,
                field,
                owner,
                field_access,
                ..
            } if owner == layout.node && layout.key == Some(field_access) => {
                let Address(child) = self.boundary.read(Root, true)? else {
                    return None;
                };
                (self.get(base)? == Address(child) && !self.called && self.writes.is_empty())
                    .then_some(())?;
                self.define(result, Field(child, field))
            }
            I::Load {
                result,
                pointer,
                permission,
                access,
            } if layout.key == Some(access) => {
                let Field(child, field) = self.get(pointer)? else {
                    return None;
                };
                (self.boundary.read(Root, true)? == Address(child)
                    && self.owner(permission)? == child
                    && !self.called
                    && self.writes.is_empty())
                .then_some(())?;
                self.define(result, ChildKey(field))
            }
            I::Compare {
                result,
                predicate,
                left,
                right,
            } if layout.key.is_some() => {
                let pair = (self.get(left)?, self.get(right)?);
                if !matches!(pair, (ChildKey(_), Target) | (Target, ChildKey(_))) {
                    return None;
                }
                self.define(
                    result,
                    Comparison(result.id, predicate != VirIntegerPredicate::NotEqual),
                )
            }
            I::FieldAddress {
                result,
                base,
                field,
                owner,
                field_access,
                ..
            } if owner == layout.node
                && field_access == layout.raw
                && (field == layout.forward || field == layout.backward) =>
            {
                let Address(node) = self.get(base)? else {
                    return None;
                };
                // Typed VIR validation checked the canonical field offset.
                self.slots.contains_key(&node).then_some(())?;
                self.define(result, Field(node, field))
            }
            I::Load {
                result,
                pointer,
                permission,
                access,
            } if access == layout.raw => {
                let node = self.owner(permission)?;
                let Field(base, field) = self.get(pointer)? else {
                    return None;
                };
                if base != node || (field != layout.forward && field != layout.backward) {
                    return None;
                }
                let value = self.read_link(node, field == layout.forward, choices)?;
                self.define(result, value)
            }
            I::Write {
                pointer,
                value,
                permission,
                access,
            } if access == layout.raw => {
                let Field(node, field) = self.get(pointer)? else {
                    return None;
                };
                (self.owner(permission)? == node).then_some(())?;
                self.write(node, field, self.get(value)?)
            }
            I::PointerCompare {
                result,
                predicate,
                left,
                right,
            } => {
                let pair = (self.get(left)?, self.get(right)?);
                if let (Address(child), Target) | (Target, Address(child)) = pair
                    && self.boundary.read(Root, true)? == Address(child)
                {
                    return self.define(
                        result,
                        Comparison(result.id, predicate != VirIntegerPredicate::NotEqual),
                    );
                }
                let same = self.equal(pair.0, pair.1)?;
                self.define(
                    result,
                    Guard(match predicate {
                        VirIntegerPredicate::Equal => same,
                        VirIntegerPredicate::NotEqual => !same,
                        _ => return None,
                    }),
                )
            }
            I::PermissionDetach {
                result,
                parent,
                pointer,
            } => {
                let parent = self.owner(parent)?;
                let Attached(child) = *self.slots.get(&parent)? else {
                    return None;
                };
                (self.get(pointer)? == Address(child)).then_some(())?;
                self.slots.insert(parent, Empty);
                self.define(result, Owner(child))
            }
            I::PermissionAttach { parent, child } => {
                let parent = self.owner(parent)?;
                let child = self.take(child)?;
                (parent != child && self.slots.get(&parent) == Some(&Empty)).then_some(())?;
                self.slots.insert(parent, Attached(child));
                Some(())
            }
            I::Call {
                ref arguments,
                ref results,
                ..
            } => self.descend(arguments, results, choices),
            _ => None,
        }
    }
    pub(super) fn branch(
        &self,
        block: VirBlockId,
        condition: VirValueId,
        questions: &mut Questions,
        choices: &mut impl walk::Choices,
    ) -> Option<bool> {
        match self.get(condition)? {
            Guard(truth) => Some(truth),
            Comparison(source, positive) => {
                let selected = match questions.selected() {
                    Some(old) => old,
                    None => choices.answer(true)?,
                };
                questions.decide(source, block, condition, selected)?;
                Some(selected == positive)
            }
            _ => None,
        }
    }

    pub(super) fn child_result(&self) -> Option<bool> {
        self.boundary.child_detached()
    }

    pub(super) fn complete(
        &mut self,
        returned: Node,
    ) -> Option<Option<crate::predicate_logic::delivery::word::Cut>> {
        let (resolved, cut) = if !self.inverse {
            self.boundary.resolve(returned, &self.slots)?
        } else {
            let (resolved, cut) = self.boundary.placement(returned, &self.slots)?;
            (resolved, Some(cut))
        };
        if resolved.input != self.boundary.input
            || resolved.before != self.boundary.before
            || resolved.recursive() != self.called
        {
            return None;
        }
        self.boundary = resolved;
        Some(cut)
    }

    pub(super) fn finish(&mut self, layout: &Layout, values: &[VirValueId]) -> bool {
        let [pointer, permission] = values else {
            return false;
        };
        let Some(result) = self.boundary.result else {
            return false;
        };
        !self.boundary.output.is_empty()
            && self.slots == self.boundary.output
            && self.called == self.boundary.recursive()
            && self.writes.len() == self.boundary.writes.len()
            && self
                .writes
                .keys()
                .all(|&(node, field)| self.valid_write(layout, node, field))
            && self.get(*pointer) == Some(Address(result))
            && self.take(*permission) == Some(result)
            && self.no_owners()
    }
    #[cfg(test)]
    fn legacy_finish(&mut self, values: &[VirValueId]) -> bool {
        let [pointer, permission] = values else {
            return false;
        };
        let Some(case) = self.case else {
            let suffix = self.slots.contains_key(&Rest);
            let mut expected = Slots::from([(Root, Attached(Child)), (Child, Empty)]);
            if suffix {
                expected.insert(Child, Attached(Rest));
                expected.insert(Rest, Opaque);
            }
            return self.get(*pointer) == Some(Address(Root))
                && self.take(*permission) == Some(Root)
                && self.no_owners()
                && !self.called
                && self.slots == expected
                && self.writes.len() == if suffix { 4 } else { 2 };
        };
        let (result, expected, descent, writes) = match case {
            Case::Singleton | Case::LastChild => (Root, case.input(), false, 0),
            Case::Here => (
                Child,
                Slots::from([
                    (Root, Attached(Rest)),
                    (Rest, Opaque),
                    (Child, Attached(Root)),
                ]),
                false,
                4,
            ),
            Case::ThereMiss => (Root, case.input(), true, 0),
            Case::ThereHit => (
                Selected,
                Slots::from([
                    (Root, Attached(Child)),
                    (Child, Opaque),
                    (Selected, Attached(Root)),
                ]),
                true,
                0,
            ),
        };
        self.get(*pointer) == Some(Address(result))
            && self.take(*permission) == Some(result)
            && self.no_owners()
            && self.called == descent
            && self.slots == expected
            && self.writes.len() == writes
    }
}

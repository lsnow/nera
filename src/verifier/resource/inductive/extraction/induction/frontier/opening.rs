//! Derive the formal inputs independently of the term interpreter. The
//! declared Step supplies the child arguments (including the predecessor);
//! a null successor must discharge the declared Base, not just end a walk.
use super::*;
use crate::predicate_logic::delivery::spine::Address::{self as Point, *};
use crate::predicate_logic::{
    LogicError, ObservationTime, TypedLogicValue,
    delivery::word::Cells,
    inductive::{
        BranchId,
        evaluation::{BranchObservations, BranchValue},
    },
};
type Address = Point<Node>;
type Value = BranchValue<VirMemoryAccess, (), Address>;

struct Fields {
    node: VirMemoryAccess,
    root: usize,
    forward: u32,
    backward: u32,
    previous: Address,
    next: Option<Address>,
}

impl Fields {
    fn value(&self, value: Address) -> Value {
        Value::Address {
            pointee: self.node,
            value,
        }
    }
}

impl BranchObservations<VirMemoryAccess, (), Address> for Fields {
    fn null(&self, _: VirMemoryAccess) -> Address {
        End
    }
    fn address_equal(&self, a: &Address, b: &Address) -> Option<bool> {
        match (a, b) {
            _ if a == b => Some(true),
            (Outside | Last, _) | (_, Outside | Last) => None,
            _ => Some(false),
        }
    }
    fn address_field(&self, root: u32, field: u32) -> Result<Value, LogicError> {
        if root as usize == self.root {
            if field == self.forward {
                return self.next.map(|v| self.value(v)).ok_or(LogicError::Unbound);
            }
            if field == self.backward {
                return Ok(self.value(self.previous));
            }
        }
        Err(LogicError::Unbound)
    }
    fn scalar_field(
        &self,
        _: u32,
        _: u64,
        _: VirMemoryAccess,
        _: ObservationTime,
    ) -> Result<TypedLogicValue<VirMemoryAccess, (), ()>, LogicError> {
        Err(LogicError::Unbound)
    }
}

pub(super) struct Opening {
    pub spine: Spine<Node>,
    pub slots: BTreeMap<Node, Slot>,
    pub cells: Cells<Node>,
}

impl Opening {
    pub(super) fn derive(
        memory: &VirMemorySchema,
        definition: &InductiveDefinition<VirMemoryAccess>,
        layout: Layout,
        questions: &step::Questions,
        inverse: bool,
        budget: &mut LogicBudget,
    ) -> Option<Self> {
        let shape = traversal_shape(definition)?;
        let VirMemoryTypeKind::Struct { fields } = memory.kind(shape.ty.ty)? else {
            return None;
        };
        let backward = shape.back_field?;
        if shape.ty != layout.node
            || *fields.get(shape.field as usize)? != layout.forward
            || *fields.get(backward as usize)? != layout.backward
        {
            return None;
        }
        let schema = crate::vir::inductive_schema::Schema(memory);
        let mut view = Fields {
            node: shape.ty,
            root: shape.root,
            forward: shape.field,
            backward,
            previous: Outside,
            next: None,
        };
        let spine = Spine::derive(definition, questions.prefix(inverse)?)?;
        let mut args = vec![view.value(End); definition.parameters.len()];
        args[shape.root] = view.value(At(Node::Root));
        args[shape.before?] = view.value(Outside);
        if let Some(last) = shape.last {
            let (node, open) = questions.links().last()?;
            args[last] = view.value(if open { Last } else { At(node) });
        }
        if args
            .iter()
            .cloned()
            .ne(spine.arguments(0)?.iter().map(|&a| view.value(a)))
        {
            return None;
        }
        let mut slots = BTreeMap::from([(Node::Root, Slot::Opaque)]);
        let mut cells = Cells::new();
        if inverse {
            slots.insert(step::ITEM, Slot::Empty);
            cells.insert((step::ITEM, Side::Previous), None);
            cells.insert((step::ITEM, Side::Next), None);
        }
        let defaults = vec![None; definition.step.witnesses.len()];
        for (depth, (owner, present)) in questions.links().enumerate() {
            if args[shape.root] != view.value(At(owner))
                || args[shape.end] != view.value(End)
                || slots.get(&owner) != Some(&Slot::Opaque)
            {
                return None;
            }
            let next = if present {
                Some(Node::fresh(|n| slots.contains_key(&n))?)
            } else {
                None
            };
            view.next = Some(next.map_or(End, At));
            let step = definition
                .evaluate_branch(&schema, BranchId::Step, &args, &defaults, &view, budget)
                .ok()?;
            args = step.child_arguments?;
            if args
                .iter()
                .cloned()
                .ne(spine.arguments(depth + 1)?.iter().map(|&a| view.value(a)))
                || args[shape.root] != view.value(view.next?)
                || args[shape.end] != view.value(End)
                || args[shape.before?] != view.value(At(owner))
            {
                return None;
            }
            view.previous = At(owner);
            view.next = None;
            cells.insert((owner, Side::Next), next);
            let slot = if let Some(node) = next {
                cells.insert((node, Side::Previous), Some(owner));
                slots.insert(node, Slot::Opaque);
                Slot::Attached(node)
            } else {
                Slot::Empty
            };
            slots.insert(owner, slot);
        }
        match definition
            .select_branch(&schema, &args, &view, budget)
            .ok()?
        {
            BranchId::Base => {
                definition
                    .evaluate_branch(&schema, BranchId::Base, &args, &[], &view, budget)
                    .ok()?;
            }
            BranchId::Step => {
                // The unexpanded operand is nonempty. Its incoming edge is
                // known but selecting Step does not read its successor.
                let tail = *spine.prefix().names().last()?;
                if spine.prefix().closed()
                    || args[shape.root] != view.value(At(tail))
                    || slots.get(&tail) != Some(&Slot::Opaque)
                {
                    return None;
                }
            }
        }
        Some(Self {
            spine,
            slots,
            cells,
        })
    }
}

//! Derive the formal inputs independently of the term interpreter. The
//! declared Step supplies the child arguments (including the predecessor);
//! a null successor must discharge the declared Base, not just end a walk.
use super::*;
use crate::predicate_logic::{
    LogicError, ObservationTime, TypedLogicValue,
    delivery::word::Cells,
    inductive::{
        BranchId,
        evaluation::{BranchObservations, BranchValue},
    },
};
use Node::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Address {
    At(Node),
    End,
    Outside,
    Last,
}
use Address::*;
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
        let mut args = vec![view.value(End); definition.parameters.len()];
        args[shape.root] = view.value(At(Root));
        args[shape.before?] = view.value(Outside);
        if let Some(last) = shape.last {
            // In a closed window Base equates `last` to the last Step's
            // root. An unopened tail tells us nothing about that address.
            let (node, open) = questions.links().last()?;
            args[last] = view.value(if open { Last } else { At(node) });
        }
        let mut slots = BTreeMap::from([(Root, Slot::Opaque)]);
        let mut cells = Cells::new();
        if inverse {
            slots.insert(Child, Slot::Empty);
            cells.insert((Child, Side::Previous), None);
            cells.insert((Child, Side::Next), None);
        }
        let mut names = [Child, Rest].into_iter().skip(usize::from(inverse));
        let defaults = vec![None; definition.step.witnesses.len()];
        for (owner, present) in questions.links() {
            if args[shape.root] != view.value(At(owner))
                || args[shape.end] != view.value(End)
                || slots.get(&owner) != Some(&Slot::Opaque)
            {
                return None;
            }
            let next = if present { Some(names.next()?) } else { None };
            view.next = Some(next.map_or(End, At));
            let step = definition
                .evaluate_branch(&schema, BranchId::Step, &args, &defaults, &view, budget)
                .ok()?;
            args = step.child_arguments?;
            if args[shape.root] != view.value(view.next?)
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
                if args[shape.root] != view.value(At(Rest))
                    || slots.get(&Rest) != Some(&Slot::Opaque)
                {
                    return None;
                }
            }
        }
        Some(Self { slots, cells })
    }
}

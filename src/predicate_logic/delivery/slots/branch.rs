//! Instantiate a checked branching constructor with a carried endpoint and
//! one back reference. The declaration, not a field number or an address,
//! determines which argument changes when a child acquires a new parent.
use crate::predicate_logic::{
    LogicBudget, LogicType,
    inductive::{InductiveDefinition, InductiveSchema, InductiveTerm},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Branch<T> {
    pub(crate) access: T,
    pub(crate) backlink: u32,
    root: usize,
    prior: usize,
    fields: Vec<u32>,
}

impl<T: Copy + Eq> Branch<T> {
    pub(crate) fn compile(
        d: &InductiveDefinition<T>,
        schema: &impl InductiveSchema<T>,
        budget: &mut LogicBudget,
    ) -> Option<Self> {
        use InductiveTerm::{Field, Parameter};
        let positions = d.validate_positions(schema, budget, false).ok()?;
        let shape = positions.first()?;
        let root = shape.root;
        let Parameter(end) = shape.endpoint else {
            return None;
        };
        let [rel] = d.step.relations.as_slice() else {
            return None;
        };
        let (backlink, prior) = match (&rel.left, &rel.right) {
            (Field { root: r, field }, Parameter(p)) | (Parameter(p), Field { root: r, field })
                if rel.equal && *r == root =>
            {
                (*field, *p)
            }
            _ => return None,
        };
        let fields = positions.iter().map(|p| p.child_field).collect::<Vec<_>>();
        // validate_positions resolves each child root (including witnesses)
        // and checks the endpoint and predecessor substitutions. Require
        // these to account for *all* arguments and observations.
        let field_witnesses = d.step.witnesses.iter().all(|w| {
            matches!(w.default, Some(Field { root: r, field }) if r == root && fields.contains(&field))
        });
        if d.parameters.len() != 3
            || prior == root
            || prior == end
            || d.parameters
                .iter()
                .any(|p| p.ty != LogicType::Address(shape.pointee))
            || !d.base.relations.is_empty()
            || !d.base.constraints.is_empty()
            || !d.base.witnesses.is_empty()
            || !d.step.constraints.is_empty()
            || fields.contains(&backlink)
            || !field_witnesses
        {
            return None;
        }
        Some(Self {
            access: shape.pointee,
            backlink,
            root: root as usize,
            prior: prior as usize,
            fields,
        })
    }

    pub(crate) fn contains(&self, field: u32) -> bool {
        self.fields.contains(&field)
    }

    pub(crate) fn application<N: Copy>(&self, node: N, end: N, parent: N) -> [N; 3] {
        let mut args = [end; 3];
        args[self.root] = node;
        args[self.prior] = parent;
        args
    }
}

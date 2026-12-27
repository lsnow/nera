//! Contracts for computations whose entire resource population stays private.
//! A demand selects a proof, not a returned constant or a heap to assume.
use crate::verifier::owner_sets::{
    buckets::{Range, joint},
    shared,
};
use crate::{HirIntegerType as I, InterfaceFunction, InterfaceType as Ty};

/// Private proof input, local to one provider unit. Column selectors are VIR
/// fields in that unit. Never transport them into an application namespace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Demand {
    Pool,
    Indexed(joint::Spec),
    Shared(shared::Spec),
}

/// A pure projection of a completed, empty-to-empty resource computation.
/// No owner, member, slot, loan or reference credential crosses this ABI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Computation {
    pub domain: Domain,
    pub result: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Domain {
    /// Universal word parameters; every normal exit drains the original pool.
    Pool { words: usize },
    /// Only this capacity and inclusive query interval. A hit returning zero
    /// is distinct from a miss. No physical fields or allocation sites escape.
    Indexed {
        capacity: u64,
        query: Range,
        operations: Vec<joint::Operation>,
        hit: bool,
    },
    /// The selected actual shared read, after discharging all obligations.
    Shared {
        read: usize,
        denied: Vec<usize>,
        retired: usize,
    },
}

impl super::Operation {
    /// A scalar postcondition cannot discharge a linear input or an ABI
    /// buffer. Charge variable-size public data before installing it.
    pub(crate) fn bind_computation(
        &mut self,
        f: &InterfaceFunction,
        relation: Option<&Computation>,
        b: &mut super::LogicBudget,
    ) -> Result<(), super::Failure> {
        let Some(c) = relation else { return Ok(()) };
        let extra = match &c.domain {
            Domain::Pool { .. } => 0,
            Domain::Indexed { operations, .. } => operations.len(),
            Domain::Shared { denied, .. } => denied.len(),
        };
        super::spend(b, 1 + extra)?;
        if self.computation.is_some()
            || !self.inputs.is_empty()
            || !self.buffers.is_empty()
            || !matches!(self.branches.as_slice(),[arm] if arm.case==super::Case::Normal && arm.flows.is_empty())
            || !c.signature(f)
        {
            return Err(super::Failure::Projection(Box::new(f.identity.clone())));
        }
        self.computation = Some(c.clone());
        Ok(())
    }
}

impl Computation {
    pub(crate) fn signature(&self, f: &InterfaceFunction) -> bool {
        f.result == Ty::Integer(I::U64)
            && match &self.domain {
                Domain::Pool { words } => {
                    *words == f.parameters.len()
                        && f.parameters.iter().all(|t| *t == Ty::Integer(I::U64))
                }
                Domain::Indexed { .. } => {
                    f.parameters == [Ty::Integer(I::Usize), Ty::Integer(I::Usize)]
                }
                Domain::Shared { .. } => f.parameters.is_empty(),
            }
    }
    /// Check the actual argument tuple, including source sorts. Used once
    /// before erasing the call and again on the linked, resolved SSA values.
    pub(crate) fn accepts(&self, args: &[(I, u64)]) -> bool {
        match &self.domain {
            Domain::Pool { words } => {
                args.len() == *words && args.iter().all(|(t, _)| *t == I::U64)
            }
            Domain::Indexed {
                capacity, query, ..
            } => {
                matches!(args, [(I::Usize, n), (I::Usize, q)] if n == capacity && (query.min..=query.max).contains(q))
            }
            Domain::Shared { .. } => args.is_empty(),
        }
    }
}

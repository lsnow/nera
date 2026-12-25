//! One-branch instantiation, without heap access or resource construction.
//! The adapter supplies current authorized observations. Success establishes
//! pure premises only; it is never a head/tail ownership or separation proof.
use super::*;
use crate::predicate_logic::{LogicBinder, LogicNodeKind, LogicValue, TypedLogicValue};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BranchValue<T, A: Ord, P> {
    Address { pointee: T, value: P },
    Scalar(TypedLogicValue<T, A, ()>),
}
impl<T: Copy, A: Ord, P> BranchValue<T, A, P> {
    pub fn ty(&self) -> LogicType<T> {
        match self {
            Self::Address { pointee, .. } => LogicType::Address(*pointee),
            Self::Scalar(value) => value.ty,
        }
    }
}

pub trait BranchObservations<T, A: Ord, P> {
    fn null(&self, pointee: T) -> P;
    fn address_equal(&self, left: &P, right: &P) -> Option<bool>;
    fn address_field(&self, root: u32, field: u32) -> Result<BranchValue<T, A, P>, LogicError>;
    fn scalar_field(
        &self,
        root: u32,
        offset: u64,
        access: T,
        time: ObservationTime,
    ) -> Result<TypedLogicValue<T, A, ()>, LogicError>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BranchError {
    Definition(DefinitionError),
    Logic(LogicError),
    Arguments,
    Guard,
    Witness(u32),
    Relation(u32),
    Constraint(u32),
}
impl From<LogicError> for BranchError {
    fn from(error: LogicError) -> Self {
        Self::Logic(error)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchEvaluation<T, A: Ord, P> {
    pub branch: BranchId,
    pub witnesses: Vec<BranchValue<T, A, P>>,
    /// Ordered actuals, not an existing child token or authority.
    pub child_arguments: Option<Vec<BranchValue<T, A, P>>>,
}

pub(crate) struct PositionEvaluation<T, A: Ord, P> {
    pub witnesses: Vec<BranchValue<T, A, P>>,
    pub children: Vec<Vec<BranchValue<T, A, P>>>,
}

impl<T: Copy + Eq> InductiveDefinition<T> {
    /// Instantiate child actuals from observations of an already held step.
    /// Unlike introduction this does not prove the branch's pure constraints.
    /// The result is only values: the resource adapter must authenticate the
    /// parent and keep a linear connection to the resulting child responsibility.
    pub fn observe_step_child<A: Ord + Clone, P: Clone>(
        &self,
        schema: &impl InductiveSchema<T>,
        parameters: &[BranchValue<T, A, P>],
        observations: &impl BranchObservations<T, A, P>,
        budget: &mut LogicBudget,
    ) -> Result<Vec<BranchValue<T, A, P>>, BranchError> {
        if self.select_branch(schema, parameters, observations, budget)? != BranchId::Step {
            return Err(BranchError::Guard);
        }
        let mut context = Evaluation {
            branch: BranchId::Step,
            parameters,
            witnesses: vec![],
            observations,
            schema,
        };
        for (index, witness) in self.step.witnesses.iter().enumerate() {
            budget.charge(1)?;
            let term = witness
                .default
                .as_ref()
                .ok_or(BranchError::Witness(index as u32))?;
            let value = context.term(term, budget)?;
            if !valid_value(&value, witness.binder.ty) {
                return Err(BranchError::Witness(index as u32));
            }
            context.witnesses.push(value);
        }
        self.step.children[0]
            .iter()
            .map(|term| context.term(term, budget))
            .collect()
    }

    /// Select a constructor of an already held predicate. This checks only
    /// the discriminant; it neither establishes the predicate nor supplies
    /// witnesses, heap facts or authority. Resource elimination is separate.
    pub fn select_branch<A: Ord + Clone, P: Clone>(
        &self,
        schema: &impl InductiveSchema<T>,
        parameters: &[BranchValue<T, A, P>],
        observations: &impl BranchObservations<T, A, P>,
        budget: &mut LogicBudget,
    ) -> Result<BranchId, BranchError> {
        self.validate(schema, budget)
            .map_err(BranchError::Definition)?;
        if parameters.len() != self.parameters.len()
            || parameters
                .iter()
                .zip(&self.parameters)
                .any(|(v, p)| !valid_value(v, p.ty))
        {
            return Err(BranchError::Arguments);
        }
        let context = Evaluation {
            // Validated guards mention parameters/null only; neither branch
            // witnesses nor memory observations participate in selection.
            branch: BranchId::Base,
            parameters,
            witnesses: vec![],
            observations,
            schema,
        };
        match context.relation(&self.guard, budget)? {
            Some(true) => Ok(BranchId::Base),
            Some(false) => Ok(BranchId::Step),
            None => Err(BranchError::Guard),
        }
    }

    /// Rechecks structure and actuals with one shared budget. Defaults are
    /// evaluated observations, never assumptions. Unknown premises reject.
    pub fn evaluate_branch<A: Ord + Clone, P: Clone>(
        &self,
        schema: &impl InductiveSchema<T>,
        branch: BranchId,
        parameters: &[BranchValue<T, A, P>],
        supplied: &[Option<BranchValue<T, A, P>>],
        observations: &impl BranchObservations<T, A, P>,
        budget: &mut LogicBudget,
    ) -> Result<BranchEvaluation<T, A, P>, BranchError> {
        self.validate(schema, budget)
            .map_err(BranchError::Definition)?;
        let mut result =
            self.evaluate_validated(schema, branch, parameters, supplied, observations, budget)?;
        Ok(BranchEvaluation {
            branch,
            witnesses: result.witnesses,
            child_arguments: result.children.pop(),
        })
    }

    /// One shared witness environment for every declared child. No explicit
    /// witness overrides in the local composition profile.
    pub(crate) fn evaluate_positions<A: Ord + Clone, P: Clone>(
        &self,
        schema: &impl InductiveSchema<T>,
        branch: BranchId,
        parameters: &[BranchValue<T, A, P>],
        observations: &impl BranchObservations<T, A, P>,
        budget: &mut LogicBudget,
    ) -> Result<PositionEvaluation<T, A, P>, BranchError> {
        self.validate_positions(schema, budget, false)
            .map_err(BranchError::Definition)?;
        let n = match branch {
            BranchId::Step => self.step.witnesses.len(),
            BranchId::Base => self.base.witnesses.len(),
        };
        self.evaluate_validated(
            schema,
            branch,
            parameters,
            &vec![None; n],
            observations,
            budget,
        )
    }

    fn evaluate_validated<A: Ord + Clone, P: Clone>(
        &self,
        schema: &impl InductiveSchema<T>,
        branch: BranchId,
        parameters: &[BranchValue<T, A, P>],
        supplied: &[Option<BranchValue<T, A, P>>],
        observations: &impl BranchObservations<T, A, P>,
        budget: &mut LogicBudget,
    ) -> Result<PositionEvaluation<T, A, P>, BranchError> {
        let body = match branch {
            BranchId::Base => &self.base,
            BranchId::Step => &self.step,
        };
        if parameters.len() != self.parameters.len()
            || supplied.len() != body.witnesses.len()
            || parameters
                .iter()
                .zip(&self.parameters)
                .any(|(v, p)| !valid_value(v, p.ty))
        {
            return Err(BranchError::Arguments);
        }
        let mut context = Evaluation {
            branch,
            parameters,
            witnesses: vec![],
            observations,
            schema,
        };
        if context.relation(&self.guard, budget)? != Some(branch == BranchId::Base) {
            return Err(BranchError::Guard);
        }
        for (index, (witness, actual)) in body.witnesses.iter().zip(supplied).enumerate() {
            budget.charge(1)?;
            let default = witness
                .default
                .as_ref()
                .map(|t| context.term(t, budget))
                .transpose()?;
            let value = actual
                .clone()
                .or_else(|| default.clone())
                .ok_or(BranchError::Witness(index as u32))?;
            if !valid_value(&value, witness.binder.ty)
                || actual.is_some()
                    && default
                        .as_ref()
                        .is_some_and(|d| context.equal(&value, d) != Some(true))
            {
                return Err(BranchError::Witness(index as u32));
            }
            context.witnesses.push(value);
        }
        for (index, relation) in body.relations.iter().enumerate() {
            if context.relation(relation, budget)? != Some(true) {
                return Err(BranchError::Relation(index as u32));
            }
        }
        for (index, constraint) in body.constraints.iter().enumerate() {
            let BranchValue::Scalar(value) = context.term(constraint, budget)? else {
                return Err(BranchError::Constraint(index as u32));
            };
            if value.ty != LogicType::Bool || value.value.known_boolean() != Some(true) {
                return Err(BranchError::Constraint(index as u32));
            }
        }
        let children = body
            .children
            .iter()
            .map(|terms| {
                terms
                    .iter()
                    .map(|t| context.term(t, budget))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(PositionEvaluation {
            witnesses: context.witnesses,
            children,
        })
    }
}

fn valid_value<T: Copy + Eq, A: Ord, P>(value: &BranchValue<T, A, P>, ty: LogicType<T>) -> bool {
    if value.ty() != ty {
        return false;
    }
    match value {
        BranchValue::Address { .. } => true,
        BranchValue::Scalar(v) => matches!(
            (&v.ty, &v.value),
            (LogicType::U64 | LogicType::Usize, LogicValue::Word(_))
                | (
                    LogicType::Bool,
                    LogicValue::Bool(_)
                        | LogicValue::BoolAtom { .. }
                        | LogicValue::BoolComparison { .. }
                        | LogicValue::BoolBinary { .. }
                )
        ),
    }
}

struct Evaluation<'a, T, A: Ord, P, O, S> {
    branch: BranchId,
    parameters: &'a [BranchValue<T, A, P>],
    witnesses: Vec<BranchValue<T, A, P>>,
    observations: &'a O,
    schema: &'a S,
}
impl<T: Copy + Eq, A: Ord + Clone, P: Clone, O: BranchObservations<T, A, P>, S: InductiveSchema<T>>
    Evaluation<'_, T, A, P, O, S>
{
    fn equal(&self, a: &BranchValue<T, A, P>, b: &BranchValue<T, A, P>) -> Option<bool> {
        if a.ty() != b.ty() {
            return None;
        }
        match (a, b) {
            (BranchValue::Address { value: a, .. }, BranchValue::Address { value: b, .. }) => {
                self.observations.address_equal(a, b)
            }
            (BranchValue::Scalar(a), BranchValue::Scalar(b)) => match (&a.value, &b.value) {
                (LogicValue::Word(a), LogicValue::Word(b)) => a.equal(b),
                (a, b) => a.bool_equal(b),
            },
            _ => None,
        }
    }
    fn relation(
        &self,
        relation: &AddressRelation<T>,
        budget: &mut LogicBudget,
    ) -> Result<Option<bool>, BranchError> {
        let a = self.term(&relation.left, budget)?;
        let b = self.term(&relation.right, budget)?;
        Ok(self.equal(&a, &b).map(|equal| equal == relation.equal))
    }
    fn term(
        &self,
        term: &InductiveTerm<T>,
        budget: &mut LogicBudget,
    ) -> Result<BranchValue<T, A, P>, BranchError> {
        budget.charge(1)?;
        Ok(match term {
            InductiveTerm::Parameter(i) => self
                .parameters
                .get(*i as usize)
                .cloned()
                .ok_or(LogicError::Unbound)?,
            InductiveTerm::Witness { branch, index } if *branch == self.branch => self
                .witnesses
                .get(*index as usize)
                .cloned()
                .ok_or(LogicError::Unbound)?,
            InductiveTerm::Witness { .. } => return Err(LogicError::Unbound.into()),
            InductiveTerm::Null(pointee) => BranchValue::Address {
                pointee: *pointee,
                value: self.observations.null(*pointee),
            },
            InductiveTerm::Field { root, field } => {
                let Some(BranchValue::Address { pointee, .. }) =
                    self.parameters.get(*root as usize)
                else {
                    return Err(LogicError::TypeMismatch.into());
                };
                let ty = LogicType::Address(
                    self.schema
                        .raw_field(*pointee, *field)
                        .ok_or(LogicError::TypeMismatch)?,
                );
                let value = self.observations.address_field(*root, *field)?;
                if !valid_value(&value, ty) {
                    return Err(LogicError::TypeMismatch.into());
                }
                value
            }
            InductiveTerm::Scalar { branch, expression } => {
                if *branch != self.branch {
                    return Err(LogicError::Unbound.into());
                }
                // Keep source positions while projecting scalar slots. Addresses
                // never become Resource values or ill-typed scalar placeholders.
                let compact = |values: &[BranchValue<T, A, P>]| {
                    let mut scalars = Vec::new();
                    let indices = values
                        .iter()
                        .map(|v| match v {
                            BranchValue::Scalar(v) => {
                                let i = scalars.len() as u32;
                                scalars.push(v.clone());
                                Some(i)
                            }
                            BranchValue::Address { .. } => None,
                        })
                        .collect::<Vec<_>>();
                    (scalars, indices)
                };
                budget.charge(
                    self.parameters.len() + self.witnesses.len() + expression.nodes.len(),
                )?;
                let (parameters, pi) = compact(self.parameters);
                let (witnesses, wi) = compact(&self.witnesses);
                let mut expression = expression.clone();
                for node in &mut expression.nodes {
                    let (map, index) = match &mut node.kind {
                        LogicNodeKind::Binder(LogicBinder::Parameter(i)) => (&pi, i),
                        LogicNodeKind::Binder(LogicBinder::Existential(i)) => (&wi, i),
                        _ => continue,
                    };
                    *index = map
                        .get(*index as usize)
                        .copied()
                        .flatten()
                        .ok_or(LogicError::TypeMismatch)?;
                }
                BranchValue::Scalar(expression.evaluate(
                    &parameters,
                    &witnesses,
                    &mut |r, o, a, t| self.observations.scalar_field(r, o, a, t),
                    &mut |_, _| Err(LogicError::TypeMismatch),
                    budget,
                )?)
            }
        })
    }
}

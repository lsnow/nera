//! Structural checks for the address and scalar slice of linear inductive definitions.
//! No heap, permissions, compiler tables, or proof search live here. A successful
//! check describes a constructor; it does not construct a resource instance.
use super::{
    LogicBudget, LogicError, LogicExpression, LogicType, MAX_EXISTENTIALS, ObservationTime,
};
use std::collections::BTreeSet;

pub mod evaluation;

pub const MAX_PARAMETERS: usize = super::MAX_PREDICATE_PARAMETERS;
pub const MAX_CLAUSES: usize = 96;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchId {
    Base,
    Step,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InductiveTerm<T> {
    Scalar {
        branch: BranchId,
        expression: LogicExpression<T>,
    },
    Parameter(u32),
    Witness {
        branch: BranchId,
        index: u32,
    },
    Null(T),
    /// A direct field, indexed in the root pointee's canonical field table.
    Field {
        root: u32,
        field: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AddressRelation<T> {
    pub left: InductiveTerm<T>,
    pub right: InductiveTerm<T>,
    pub equal: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveBinder<T> {
    pub name: String,
    pub ty: LogicType<T>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveWitness<T> {
    pub binder: InductiveBinder<T>,
    pub default: Option<InductiveTerm<T>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveBranch<T> {
    pub witnesses: Vec<InductiveWitness<T>>,
    pub relations: Vec<AddressRelation<T>>,
    pub constraints: Vec<InductiveTerm<T>>,
    pub owns: Vec<InductiveTerm<T>>,
    /// These are explicit whole-node 0..1 declarations, never inferred from
    /// observing a field or giving a witness a default.
    pub initialized: Vec<InductiveTerm<T>>,
    /// Each occurrence is a direct, positive self application. Nested/foreign
    /// calls have no representation in this restricted constructor language.
    pub children: Vec<Vec<InductiveTerm<T>>>,
}

impl<T> Default for InductiveBranch<T> {
    fn default() -> Self {
        Self {
            witnesses: vec![],
            relations: vec![],
            constraints: vec![],
            owns: vec![],
            initialized: vec![],
            children: vec![],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveDefinition<T> {
    pub parameters: Vec<InductiveBinder<T>>,
    pub guard: AddressRelation<T>,
    pub base: InductiveBranch<T>,
    pub step: InductiveBranch<T>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefinitionError {
    Budget,
    DuplicateBinder,
    AddressType,
    ScalarExpression,
    Unbound,
    BranchScope,
    Field,
    Guard,
    BaseResources,
    HeadOwnership,
    Initialization,
    ChildCount,
    ChildArity,
    Descent,
    Endpoint,
    Predecessor,
    NodeShape,
}

impl From<LogicError> for DefinitionError {
    fn from(error: LogicError) -> Self {
        if error == LogicError::Budget {
            Self::Budget
        } else {
            Self::ScalarExpression
        }
    }
}

/// Input supplied by an IR-specific schema adapter, not by the definition.
pub trait InductiveSchema<T> {
    fn address_type_valid(&self, pointee: T) -> bool;
    fn node_supported(&self, pointee: T) -> bool;
    fn raw_field(&self, pointee: T, field: u32) -> Option<T>;
    /// Only exact direct scalar fields; this checks shape, never grants access.
    fn scalar_field(&self, pointee: T, offset: u64, access: T) -> Option<LogicType<T>>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstructorShape<T> {
    pub root: u32,
    pub pointee: T,
    pub endpoint: InductiveTerm<T>,
    pub child_field: u32,
}

impl<T: Copy + Eq> InductiveDefinition<T> {
    /// Syntactic candidate for rebuilding a singleton with one changed
    /// address observation. The descent field must point at the unchanged
    /// endpoint; the other field's parameter is replaced by the root in the
    /// child. Both equalities and the base are checked independently by the
    /// resource consumer. No ownership of either target follows from this.
    pub(crate) fn local_address_change<A: Eq>(&self, old: &[A], new: &[A]) -> bool {
        use InductiveTerm::{Field, Parameter, Witness};
        let [Parameter(root)] = self.step.owns.as_slice() else {
            return false;
        };
        let [child] = self.step.children.as_slice() else {
            return false;
        };
        fn equal_to<T>(r: &AddressRelation<T>, parameter: u32) -> Option<&InductiveTerm<T>> {
            match (&r.left, &r.right) {
                (Parameter(p), term) if r.equal && *p == parameter => Some(term),
                (term, Parameter(p)) if r.equal && *p == parameter => Some(term),
                _ => None,
            }
        }
        let Some(&Parameter(end)) = equal_to(&self.guard, *root) else {
            return false;
        };
        let descent = match child.get(*root as usize) {
            Some(Witness {
                branch: BranchId::Step,
                index,
            }) => self
                .step
                .witnesses
                .get(*index as usize)
                .and_then(|w| w.default.as_ref()),
            other => other,
        };
        let Some(Field {
            root: r,
            field: link,
        }) = descent
        else {
            return false;
        };
        if r != root
            || old.len() != self.parameters.len()
            || old.len() != new.len()
            || !self
                .step
                .relations
                .iter()
                .any(|rel| equal_to(rel, end) == descent)
        {
            return false;
        }
        let mut changes = old.iter().zip(new).enumerate().filter(|(_, (a, b))| a != b);
        let Some((i, _)) = changes.next() else {
            return false;
        };
        changes.next().is_none()
            && i != *root as usize
            && i != end as usize
            && child.get(i) == Some(&Parameter(*root))
            && self.step.relations.iter().any(|rel| {
                matches!(equal_to(rel, i as u32), Some(Field {root:r,field}) if r == root && field != link)
            })
    }

    pub fn validate(
        &self,
        schema: &impl InductiveSchema<T>,
        budget: &mut LogicBudget,
    ) -> Result<ConstructorShape<T>, DefinitionError> {
        self.validate_positions(schema, budget, true)?
            .pop()
            .ok_or(DefinitionError::ChildCount)
    }

    /// Root-only operations on an opaque, unchanged package need no
    /// privileged child. Validate *all* positions and expose only the head.
    pub(crate) fn opaque_root(
        &self,
        schema: &impl InductiveSchema<T>,
        budget: &mut LogicBudget,
    ) -> Result<(u32, T), DefinitionError> {
        let shapes = self.validate_positions(schema, budget, false)?;
        let first = shapes.first().ok_or(DefinitionError::ChildCount)?;
        Ok((first.root, first.pointee))
    }

    /// Preserve declaration order. A segment consumer must still call validate:
    /// no projection of a branching definition is a single-child certificate.
    pub(crate) fn validate_positions(
        &self,
        schema: &impl InductiveSchema<T>,
        budget: &mut LogicBudget,
        single: bool,
    ) -> Result<Vec<ConstructorShape<T>>, DefinitionError> {
        use DefinitionError as E;
        if self.parameters.is_empty()
            || self.parameters.len() > MAX_PARAMETERS
            || self.base.witnesses.len() + self.step.witnesses.len() > MAX_EXISTENTIALS
            || [&self.base, &self.step]
                .iter()
                .map(|b| {
                    b.relations.len()
                        + b.constraints.len()
                        + b.owns.len()
                        + b.initialized.len()
                        + b.children.len()
                })
                .sum::<usize>()
                > MAX_CLAUSES
        {
            return Err(E::Budget);
        }
        budget.charge(self.parameters.len())?;
        let mut names = BTreeSet::new();
        for parameter in &self.parameters {
            if parameter.name.is_empty() || !names.insert(&parameter.name) {
                return Err(E::DuplicateBinder);
            }
            if !valid_binder_type(parameter.ty, schema) {
                return Err(E::AddressType);
            }
        }
        if !self.base.owns.is_empty()
            || !self.base.initialized.is_empty()
            || !self.base.children.is_empty()
        {
            return Err(E::BaseResources);
        }
        let [InductiveTerm::Parameter(root)] = self.step.owns.as_slice() else {
            return Err(E::HeadOwnership);
        };
        let root = *root;
        let Some(LogicType::Address(pointee)) = self.parameters.get(root as usize).map(|p| p.ty)
        else {
            return Err(E::AddressType);
        };
        if !schema.node_supported(pointee) {
            return Err(E::NodeShape);
        }
        let root_term = InductiveTerm::Parameter(root);
        if self.step.initialized.as_slice() != [root_term.clone()] {
            return Err(E::Initialization);
        }
        if !self.guard.equal {
            return Err(E::Guard);
        }
        let endpoint = if self.guard.left == root_term {
            &self.guard.right
        } else if self.guard.right == root_term {
            &self.guard.left
        } else {
            return Err(E::Guard);
        };
        if *endpoint == root_term
            || !matches!(
                endpoint,
                InductiveTerm::Parameter(_) | InductiveTerm::Null(_)
            )
        {
            return Err(E::Guard);
        }
        if self.term_type(endpoint, BranchId::Base, 0, None, schema, budget)?
            != LogicType::Address(pointee)
        {
            return Err(E::AddressType);
        }
        for (id, branch) in [(BranchId::Base, &self.base), (BranchId::Step, &self.step)] {
            let allowed_root = (id == BranchId::Step).then_some(root);
            let mut local_names = names.clone();
            for (index, witness) in branch.witnesses.iter().enumerate() {
                budget.charge(1)?;
                if witness.binder.name.is_empty() || !local_names.insert(&witness.binder.name) {
                    return Err(E::DuplicateBinder);
                }
                let ty = witness.binder.ty;
                if !valid_binder_type(ty, schema) {
                    return Err(E::AddressType);
                }
                if let Some(default) = &witness.default
                    && self.term_type(default, id, index, allowed_root, schema, budget)? != ty
                {
                    return Err(E::AddressType);
                }
            }
            for constraint in &branch.constraints {
                if self.term_type(
                    constraint,
                    id,
                    branch.witnesses.len(),
                    allowed_root,
                    schema,
                    budget,
                )? != LogicType::Bool
                {
                    return Err(E::ScalarExpression);
                }
            }
            for relation in &branch.relations {
                let left = self.term_type(
                    &relation.left,
                    id,
                    branch.witnesses.len(),
                    allowed_root,
                    schema,
                    budget,
                )?;
                let right = self.term_type(
                    &relation.right,
                    id,
                    branch.witnesses.len(),
                    allowed_root,
                    schema,
                    budget,
                )?;
                if !matches!(left, LogicType::Address(_)) || left != right {
                    return Err(E::AddressType);
                }
            }
        }
        if self.step.children.is_empty() || (single && self.step.children.len() != 1) {
            return Err(E::ChildCount);
        }
        let mut fields = BTreeSet::new();
        self.step
            .children
            .iter()
            .map(|arguments| {
                if arguments.len() != self.parameters.len() {
                    return Err(E::ChildArity);
                }
                for (argument, parameter) in arguments.iter().zip(&self.parameters) {
                    if self.term_type(
                        argument,
                        BranchId::Step,
                        self.step.witnesses.len(),
                        Some(root),
                        schema,
                        budget,
                    )? != parameter.ty
                    {
                        return Err(E::AddressType);
                    }
                }
                let child = self.resolve_default(&arguments[root as usize], budget)?;
                let InductiveTerm::Field {
                    root: child_root,
                    field,
                } = child
                else {
                    return Err(E::Descent);
                };
                if *child_root != root || !fields.insert(*field) {
                    return Err(E::Descent);
                }
                if let InductiveTerm::Parameter(end) = endpoint
                    && arguments[*end as usize] != *endpoint
                {
                    return Err(E::Endpoint);
                }
                // A declared back-link parameter is updated to the current root in the
                // child. Infer it from terms, not conventional parameter/field names.
                for relation in &self.step.relations {
                    if !relation.equal {
                        continue;
                    }
                    let pair = match (
                        self.resolve_default(&relation.left, budget)?,
                        self.resolve_default(&relation.right, budget)?,
                    ) {
                        (
                            InductiveTerm::Field { root: r, field: f },
                            InductiveTerm::Parameter(p),
                        )
                        | (
                            InductiveTerm::Parameter(p),
                            InductiveTerm::Field { root: r, field: f },
                        ) if *r == root && f != field => Some(*p),
                        _ => None,
                    };
                    if let Some(previous) = pair
                        && arguments[previous as usize] != root_term
                    {
                        return Err(E::Predecessor);
                    }
                }
                Ok(ConstructorShape {
                    root,
                    pointee,
                    endpoint: endpoint.clone(),
                    child_field: *field,
                })
            })
            .collect()
    }

    fn term_type(
        &self,
        term: &InductiveTerm<T>,
        branch: BranchId,
        visible: usize,
        root: Option<u32>,
        schema: &impl InductiveSchema<T>,
        budget: &mut LogicBudget,
    ) -> Result<LogicType<T>, DefinitionError> {
        use DefinitionError as E;
        budget.charge(1)?;
        let ty = match term {
            InductiveTerm::Scalar {
                branch: owner,
                expression,
            } => {
                if *owner != branch {
                    return Err(E::BranchScope);
                }
                let body = if branch == BranchId::Base {
                    &self.base
                } else {
                    &self.step
                };
                let parameters = self.parameters.iter().map(|p| p.ty).collect::<Vec<_>>();
                let witnesses = body
                    .witnesses
                    .iter()
                    .take(visible)
                    .map(|w| w.binder.ty)
                    .collect::<Vec<_>>();
                // Scalar DAGs share the existing type/depth/work checks. No
                // resource position is admitted here. Observations refer to a
                // direct scalar field of the explicitly initialized step head.
                if expression
                    .nodes
                    .iter()
                    .any(|n| !matches!(n.ty, LogicType::U64 | LogicType::Usize | LogicType::Bool))
                {
                    return Err(E::ScalarExpression);
                }
                return expression
                    .validate(
                        &parameters,
                        &witnesses,
                        &|base, offset, access, time| {
                            if root != Some(base) || time != ObservationTime::Current {
                                return None;
                            }
                            let LogicType::Address(pointee) =
                                self.parameters.get(base as usize)?.ty
                            else {
                                return None;
                            };
                            schema.scalar_field(pointee, offset, access).filter(|ty| {
                                matches!(ty, LogicType::U64 | LogicType::Usize | LogicType::Bool)
                            })
                        },
                        &|_, _| None,
                        budget,
                    )
                    .map_err(Into::into);
            }
            InductiveTerm::Null(ty) => {
                return schema
                    .address_type_valid(*ty)
                    .then_some(LogicType::Address(*ty))
                    .ok_or(E::AddressType);
            }
            InductiveTerm::Parameter(id) => self
                .parameters
                .get(*id as usize)
                .map(|p| p.ty)
                .ok_or(E::Unbound)?,
            InductiveTerm::Witness {
                branch: owner,
                index,
            } => {
                if *owner != branch {
                    return Err(E::BranchScope);
                }
                if *index as usize >= visible {
                    return Err(E::Unbound);
                }
                let body = if branch == BranchId::Base {
                    &self.base
                } else {
                    &self.step
                };
                body.witnesses
                    .get(*index as usize)
                    .map(|w| w.binder.ty)
                    .ok_or(E::Unbound)?
            }
            InductiveTerm::Field { root: base, field } => {
                if root != Some(*base) {
                    return Err(E::Field);
                }
                let Some(LogicType::Address(ty)) =
                    self.parameters.get(*base as usize).map(|p| p.ty)
                else {
                    return Err(E::AddressType);
                };
                return schema
                    .raw_field(ty, *field)
                    .map(LogicType::Address)
                    .ok_or(E::Field);
            }
        };
        Ok(ty)
    }

    fn resolve_default<'a>(
        &'a self,
        mut term: &'a InductiveTerm<T>,
        budget: &mut LogicBudget,
    ) -> Result<&'a InductiveTerm<T>, DefinitionError> {
        // Defaults were checked in declaration order. Still bound this walk so
        // a corrupted graph can never become an unbounded search.
        for _ in 0..=MAX_EXISTENTIALS {
            budget.charge(1)?;
            let InductiveTerm::Witness {
                branch: BranchId::Step,
                index,
            } = term
            else {
                return Ok(term);
            };
            let Some(default) = self
                .step
                .witnesses
                .get(*index as usize)
                .and_then(|w| w.default.as_ref())
            else {
                return Ok(term);
            };
            term = default;
        }
        Err(DefinitionError::Budget)
    }
}

fn valid_binder_type<T: Copy>(ty: LogicType<T>, schema: &impl InductiveSchema<T>) -> bool {
    match ty {
        LogicType::U64 | LogicType::Usize | LogicType::Bool => true,
        LogicType::Address(t) => schema.address_type_valid(t),
        LogicType::Resource(_) => false,
    }
}

impl<T: Copy + Eq> InductiveDefinition<T> {
    /// Map every nominal type, including nulls and scalar observation accesses.
    /// This performs no validation and carries no success certificate to the
    /// destination IR: its own schema must check the resulting definition.
    pub fn try_map_types<U: Copy, E>(
        &self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<InductiveDefinition<U>, E> {
        fn ty<T: Copy, U, E>(
            value: LogicType<T>,
            map: &mut impl FnMut(T) -> Result<U, E>,
        ) -> Result<LogicType<U>, E> {
            Ok(match value {
                LogicType::U64 => LogicType::U64,
                LogicType::Usize => LogicType::Usize,
                LogicType::Bool => LogicType::Bool,
                LogicType::Address(t) => LogicType::Address(map(t)?),
                LogicType::Resource(t) => LogicType::Resource(map(t)?),
            })
        }
        fn term<T: Copy + Eq, U: Copy, E>(
            value: &InductiveTerm<T>,
            map: &mut impl FnMut(T) -> Result<U, E>,
        ) -> Result<InductiveTerm<U>, E> {
            Ok(match value {
                InductiveTerm::Parameter(p) => InductiveTerm::Parameter(*p),
                InductiveTerm::Witness { branch, index } => InductiveTerm::Witness {
                    branch: *branch,
                    index: *index,
                },
                InductiveTerm::Field { root, field } => InductiveTerm::Field {
                    root: *root,
                    field: *field,
                },
                InductiveTerm::Null(t) => InductiveTerm::Null(map(*t)?),
                InductiveTerm::Scalar { branch, expression } => InductiveTerm::Scalar {
                    branch: *branch,
                    expression: expression.try_map_types(map)?,
                },
            })
        }
        fn relation<T: Copy + Eq, U: Copy, E>(
            value: &AddressRelation<T>,
            map: &mut impl FnMut(T) -> Result<U, E>,
        ) -> Result<AddressRelation<U>, E> {
            Ok(AddressRelation {
                left: term(&value.left, map)?,
                right: term(&value.right, map)?,
                equal: value.equal,
            })
        }
        fn branch<T: Copy + Eq, U: Copy, E>(
            value: &InductiveBranch<T>,
            map: &mut impl FnMut(T) -> Result<U, E>,
        ) -> Result<InductiveBranch<U>, E> {
            Ok(InductiveBranch {
                witnesses: value
                    .witnesses
                    .iter()
                    .map(|w| {
                        Ok(InductiveWitness {
                            binder: InductiveBinder {
                                name: w.binder.name.clone(),
                                ty: ty(w.binder.ty, map)?,
                            },
                            default: w.default.as_ref().map(|d| term(d, map)).transpose()?,
                        })
                    })
                    .collect::<Result<_, E>>()?,
                relations: value
                    .relations
                    .iter()
                    .map(|r| relation(r, map))
                    .collect::<Result<_, _>>()?,
                constraints: value
                    .constraints
                    .iter()
                    .map(|t| term(t, map))
                    .collect::<Result<_, _>>()?,
                owns: value
                    .owns
                    .iter()
                    .map(|t| term(t, map))
                    .collect::<Result<_, _>>()?,
                initialized: value
                    .initialized
                    .iter()
                    .map(|t| term(t, map))
                    .collect::<Result<_, _>>()?,
                children: value
                    .children
                    .iter()
                    .map(|args| args.iter().map(|t| term(t, map)).collect())
                    .collect::<Result<_, _>>()?,
            })
        }
        Ok(InductiveDefinition {
            parameters: self
                .parameters
                .iter()
                .map(|p| {
                    Ok(InductiveBinder {
                        name: p.name.clone(),
                        ty: ty(p.ty, map)?,
                    })
                })
                .collect::<Result<_, E>>()?,
            guard: relation(&self.guard, map)?,
            base: branch(&self.base, map)?,
            step: branch(&self.step, map)?,
        })
    }
}

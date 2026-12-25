//! Source/type-table adapter for the pure inductive definition checker.
//! The typed definition is retained for action binding; public HIR publication
//! still stops at the recursive resource gate.
use super::*;
use crate::frontend::{
    AstExpression as A, AstExpressionKind as E, AstLogicalExpression as L,
    AstLogicalExpressionKind as K, AstPlaceProjection, AstPredicate, AstPredicateBody,
    AstPredicateBranch,
};
use crate::predicate_logic::inductive::*;
use crate::predicate_logic::{
    Existential, LogicBudget, LogicNodeKind, LogicParameter, LogicType, PredicateLogic,
};

fn unsupported(span: ByteSpan, detail: &'static str) -> FrontendFailure {
    FrontendFailure::unsupported(span, detail)
}

fn definition_error(error: DefinitionError) -> &'static str {
    match error {
        DefinitionError::Budget => "inductive definition: validation budget exceeded",
        DefinitionError::DuplicateBinder => "inductive definition: duplicate or empty binder",
        DefinitionError::AddressType => {
            "inductive definition: mismatched or unsupported address type"
        }
        DefinitionError::ScalarExpression => {
            "inductive definition: invalid scalar expression or type"
        }
        DefinitionError::Unbound => "inductive definition: unbound address binder",
        DefinitionError::BranchScope => "inductive definition: witness belongs to another branch",
        DefinitionError::Field => {
            "inductive definition: field must be a direct raw field of the owned root"
        }
        DefinitionError::Guard => {
            "inductive definition: base guard must compare root and endpoint for equality"
        }
        DefinitionError::BaseResources => {
            "inductive definition: base case must have no resources or recursive calls"
        }
        DefinitionError::HeadOwnership => {
            "inductive definition: step requires exactly one owned root parameter"
        }
        DefinitionError::Initialization => {
            "inductive definition: step requires explicit whole-root initialization"
        }
        DefinitionError::ChildCount => {
            "inductive definition: step requires exactly one positive recursive child"
        }
        DefinitionError::ChildArity => "inductive definition: recursive child arity mismatch",
        DefinitionError::Descent => {
            "inductive definition: child root must come from a direct raw field of the owned root"
        }
        DefinitionError::Endpoint => {
            "inductive definition: recursive child must preserve the endpoint"
        }
        DefinitionError::Predecessor => {
            "inductive definition: child predecessor must become the current root"
        }
        DefinitionError::NodeShape => {
            "inductive definition: node shape must be bounded and contain no variants, owners or references"
        }
    }
}

impl Elaborator {
    pub(super) fn elaborate_inductive_definition(
        &mut self,
        declaration: &AstPredicate,
        local_positions: bool,
    ) -> Result<InductiveDefinition<HirTypeId>, FrontendFailure> {
        let AstPredicateBody::Inductive(cases) = &declaration.body else {
            unreachable!()
        };
        if declaration.parameters.is_empty() || declaration.parameters.len() > MAX_PARAMETERS {
            return Err(unsupported(declaration.span, "parameter budget exceeded"));
        }
        let mut parameters = Vec::new();
        for parameter in &declaration.parameters {
            let ty = self.resolve_ast_type(&parameter.ty, parameter.span)?;
            let logical = self.inductive_binder_type(ty, parameter.span)?;
            parameters.push(InductiveBinder {
                name: parameter.name.clone(),
                ty: logical,
            });
        }
        let guard = self.inductive_relation(&cases.guard, &parameters, &[], BranchId::Base)?;
        let base =
            self.inductive_branch(&declaration.name, &cases.base, &parameters, BranchId::Base)?;
        let step =
            self.inductive_branch(&declaration.name, &cases.step, &parameters, BranchId::Step)?;
        let definition = InductiveDefinition {
            parameters,
            guard,
            base,
            step,
        };
        definition
            .validate_positions(
                &SourceSchema(self),
                &mut LogicBudget::default(),
                !local_positions,
            )
            .map_err(|error| unsupported(declaration.span, definition_error(error)))?;
        Ok(definition)
    }

    fn inductive_branch(
        &mut self,
        name: &str,
        source: &AstPredicateBranch,
        parameters: &[InductiveBinder<HirTypeId>],
        branch: BranchId,
    ) -> Result<InductiveBranch<HirTypeId>, FrontendFailure> {
        let mut body = InductiveBranch::default();
        for witness in &source.witnesses {
            let ty = self.resolve_ast_type(&witness.ty, witness.span)?;
            let binder = InductiveBinder {
                name: witness.name.clone(),
                ty: self.inductive_binder_type(ty, witness.span)?,
            };
            let default = witness
                .value
                .as_ref()
                .map(|v| {
                    self.inductive_argument(v, parameters, &body.witnesses, branch, Some(binder.ty))
                })
                .transpose()?;
            body.witnesses.push(InductiveWitness { binder, default });
        }
        for clause in &source.clauses {
            match &clause.kind {
                K::Value(A {
                    kind: E::Call { callee, arguments },
                    ..
                }) => {
                    let terms = arguments
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            self.inductive_argument(
                                &L {
                                    kind: K::Value(a.clone()),
                                    span: a.span,
                                },
                                parameters,
                                &body.witnesses,
                                branch,
                                if callee == name {
                                    parameters.get(i).map(|p| p.ty)
                                } else {
                                    None
                                },
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    if callee == "owns" && terms.len() == 1 {
                        body.owns.extend(terms);
                    } else if callee == name {
                        body.children.push(terms);
                    } else {
                        return Err(unsupported(
                            clause.span,
                            "only owns and direct positive self applications are allowed",
                        ));
                    }
                }
                K::Call { callee, arguments } if callee == name => {
                    let terms = arguments
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            self.inductive_argument(
                                a,
                                parameters,
                                &body.witnesses,
                                branch,
                                parameters.get(i).map(|p| p.ty),
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    body.children.push(terms);
                }
                K::InitializedRange {
                    pointer,
                    start,
                    end,
                } => {
                    if predicate_number(start) != Some(0) || predicate_number(end) != Some(1) {
                        return Err(unsupported(
                            clause.span,
                            "explicit whole-node initialization requires 0..1",
                        ));
                    }
                    body.initialized.push(self.inductive_value(
                        pointer,
                        parameters,
                        &body.witnesses,
                        branch,
                    )?);
                }
                _ if self.inductive_has_address(clause, parameters, &body.witnesses) => body
                    .relations
                    .push(self.inductive_relation(clause, parameters, &body.witnesses, branch)?),
                _ => body.constraints.push(self.inductive_scalar(
                    clause,
                    parameters,
                    &body.witnesses,
                    branch,
                    Some(LogicType::Bool),
                )?),
            }
        }
        Ok(body)
    }

    fn inductive_binder_type(
        &mut self,
        ty: HirTypeId,
        span: ByteSpan,
    ) -> Result<LogicType<HirTypeId>, FrontendFailure> {
        match self.predicate_logic_type(ty) {
            Some(LogicType::Resource(pointee)) => {
                self.ensure_layout(pointee, &mut Vec::new(), span)?;
                Ok(LogicType::Address(pointee))
            }
            Some(ty @ (LogicType::Bool | LogicType::U64 | LogicType::Usize)) => Ok(ty),
            _ => Err(unsupported(
                span,
                "inductive binder requires ptr, u64, usize or bool",
            )),
        }
    }

    fn inductive_has_address(
        &self,
        source: &L,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
    ) -> bool {
        match &source.kind {
            K::Value(value) => match &value.kind {
                E::NullPointer { .. } => true,
                E::Name(name) => parameters
                    .iter()
                    .find(|p| p.name == *name)
                    .map(|p| p.ty)
                    .or_else(|| {
                        witnesses
                            .iter()
                            .find(|w| w.binder.name == *name)
                            .map(|w| w.binder.ty)
                    })
                    .is_none_or(|ty| matches!(ty, LogicType::Address(_))),
                E::Place(place) if place.projections.is_empty() => self.inductive_has_address(
                    &L {
                        kind: K::Value(A {
                            kind: E::Name(place.base.clone()),
                            span: value.span,
                        }),
                        span: source.span,
                    },
                    parameters,
                    witnesses,
                ),
                E::Place(place) => {
                    let [AstPlaceProjection::Field { name, .. }] = place.projections.as_slice()
                    else {
                        return true;
                    };
                    let Some(LogicType::Address(pointee)) = parameters
                        .iter()
                        .find(|p| p.name == place.base)
                        .map(|p| p.ty)
                    else {
                        return true;
                    };
                    let Some(HirTypeKind::Struct { fields }) =
                        self.type_definition(pointee).map(|t| &t.kind)
                    else {
                        return true;
                    };
                    fields
                        .iter()
                        .filter_map(|id| self.fields.get(id.index()))
                        .find(|f| f.name == *name)
                        .and_then(|f| self.predicate_logic_type(f.ty))
                        .is_none_or(|ty| {
                            !matches!(ty, LogicType::Bool | LogicType::U64 | LogicType::Usize)
                        })
                }
                _ => false,
            },
            K::Binary { left, right, .. } => {
                self.inductive_has_address(left, parameters, witnesses)
                    || self.inductive_has_address(right, parameters, witnesses)
            }
            K::Not(inner) => self.inductive_has_address(inner, parameters, witnesses),
            _ => false,
        }
    }

    fn inductive_argument(
        &mut self,
        source: &L,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
        branch: BranchId,
        expected: Option<LogicType<HirTypeId>>,
    ) -> Result<InductiveTerm<HirTypeId>, FrontendFailure> {
        if matches!(expected, Some(LogicType::Address(_)))
            || self.inductive_has_address(source, parameters, witnesses)
        {
            self.inductive_term(source, parameters, witnesses, branch)
        } else {
            self.inductive_scalar(source, parameters, witnesses, branch, expected)
        }
    }

    fn inductive_scalar(
        &mut self,
        source: &L,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
        branch: BranchId,
        expected: Option<LogicType<HirTypeId>>,
    ) -> Result<InductiveTerm<HirTypeId>, FrontendFailure> {
        // Keep declaration indices including address slots. Address nodes are
        // rejected by the independent checker, never converted to resources.
        let logic = PredicateLogic {
            parameters: parameters
                .iter()
                .enumerate()
                .map(|(position, p)| LogicParameter {
                    position,
                    name: p.name.clone(),
                    ty: p.ty,
                })
                .collect(),
            existentials: witnesses
                .iter()
                .map(|w| Existential {
                    name: w.binder.name.clone(),
                    ty: w.binder.ty,
                    default: None,
                })
                .collect(),
            constraints: vec![],
        };
        let resources = parameters
            .iter()
            .enumerate()
            .filter_map(|(index, p)| {
                let LogicType::Address(pointee) = p.ty else {
                    return None;
                };
                Some((
                    index as u32,
                    crate::PredicateStorage {
                        name: p.name.clone(),
                        pointee,
                        initialized: vec![],
                    },
                ))
            })
            .collect::<Vec<_>>();
        let slots = resources
            .iter()
            .map(|(index, _)| *index)
            .collect::<Vec<_>>();
        let resources = resources
            .into_iter()
            .map(|(_, storage)| storage)
            .collect::<Vec<_>>();
        let source = super::logic::contract_logical_expression(source, 0, false)?;
        let mut expression =
            self.predicate_logic_expression(&source, &resources, &logic, expected)?;
        for node in &mut expression.nodes {
            if let LogicNodeKind::Observe { resource, .. } = &mut node.kind {
                *resource = *slots
                    .get(*resource as usize)
                    .ok_or_else(|| unsupported(source.span, "invalid scalar observation slot"))?;
            }
        }
        Ok(InductiveTerm::Scalar { branch, expression })
    }

    fn inductive_relation(
        &mut self,
        source: &L,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
        branch: BranchId,
    ) -> Result<AddressRelation<HirTypeId>, FrontendFailure> {
        let K::Binary {
            operator,
            left,
            right,
        } = &source.kind
        else {
            return Err(unsupported(
                source.span,
                "expected an address equality or inequality",
            ));
        };
        let equal = match operator {
            crate::Punctuation::EqualEqual => true,
            crate::Punctuation::NotEqual => false,
            _ => {
                return Err(unsupported(
                    source.span,
                    "only address equality and inequality are supported",
                ));
            }
        };
        Ok(AddressRelation {
            left: self.inductive_term(left, parameters, witnesses, branch)?,
            right: self.inductive_term(right, parameters, witnesses, branch)?,
            equal,
        })
    }

    fn inductive_term(
        &mut self,
        source: &L,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
        branch: BranchId,
    ) -> Result<InductiveTerm<HirTypeId>, FrontendFailure> {
        let K::Value(value) = &source.kind else {
            return Err(unsupported(source.span, "expected a typed address term"));
        };
        self.inductive_value(value, parameters, witnesses, branch)
    }

    fn inductive_value(
        &mut self,
        source: &A,
        parameters: &[InductiveBinder<HirTypeId>],
        witnesses: &[InductiveWitness<HirTypeId>],
        branch: BranchId,
    ) -> Result<InductiveTerm<HirTypeId>, FrontendFailure> {
        let (name, projections) = match &source.kind {
            E::NullPointer { pointee } => {
                return Ok(InductiveTerm::Null(
                    self.resolve_ast_type(pointee, source.span)?,
                ));
            }
            E::Name(name) => (name.as_str(), &[][..]),
            E::Place(place) => (place.base.as_str(), place.projections.as_slice()),
            _ => {
                return Err(unsupported(
                    source.span,
                    "expected an address binder, typed null, or direct raw field",
                ));
            }
        };
        if projections.is_empty() {
            if let Some(index) = parameters.iter().position(|p| p.name == name) {
                return Ok(InductiveTerm::Parameter(index as u32));
            }
            if let Some(index) = witnesses.iter().position(|w| w.binder.name == name) {
                return Ok(InductiveTerm::Witness {
                    branch,
                    index: index as u32,
                });
            }
            return Err(unsupported(
                source.span,
                "unbound address or witness outside its branch scope",
            ));
        }
        let [
            AstPlaceProjection::Field {
                name: field_name, ..
            },
        ] = projections
        else {
            return Err(unsupported(
                source.span,
                "address observations require a direct node field",
            ));
        };
        let root = parameters
            .iter()
            .position(|p| p.name == name)
            .ok_or_else(|| unsupported(source.span, "field root must be an address parameter"))?;
        let LogicType::Address(pointee) = parameters[root].ty else {
            return Err(unsupported(
                source.span,
                "field root must be an address parameter",
            ));
        };
        self.require_representation_access(pointee, source.span)?;
        let Some(HirTypeKind::Struct { fields }) = self.type_definition(pointee).map(|t| &t.kind)
        else {
            return Err(unsupported(
                source.span,
                "address observation requires a struct node",
            ));
        };
        let field = fields
            .iter()
            .position(|id| {
                self.fields
                    .get(id.index())
                    .is_some_and(|f| f.name == *field_name)
            })
            .ok_or_else(|| unsupported(source.span, "unknown node field"))?;
        Ok(InductiveTerm::Field {
            root: root as u32,
            field: field as u32,
        })
    }
}

pub(in crate::frontend::hir) struct SourceSchema<'a>(pub(in crate::frontend::hir) &'a Elaborator);
impl InductiveSchema<HirTypeId> for SourceSchema<'_> {
    fn address_type_valid(&self, pointee: HirTypeId) -> bool {
        self.0
            .type_definition(pointee)
            .is_some_and(|t| t.generic_parameters.is_empty())
    }
    fn node_supported(&self, root: HirTypeId) -> bool {
        let e = self.0;
        if e.resolved_layout(root)
            .is_none_or(|l| l.size_bytes == 0 || l.size_bytes > 4096)
        {
            return false;
        }
        let mut pending = vec![(root, 0usize)];
        let mut steps = 0usize;
        while let Some((ty, depth)) = pending.pop() {
            steps += 1;
            if steps > 4096 || depth > 16 {
                return false;
            }
            let Some(definition) = e.type_definition(ty) else {
                return false;
            };
            if definition
                .opaque
                .is_some_and(|m| m.index() != e.current_module)
            {
                return false;
            }
            match &definition.kind {
                HirTypeKind::Unit
                | HirTypeKind::Bool
                | HirTypeKind::Integer(_)
                | HirTypeKind::RawPointer { .. } => {}
                HirTypeKind::Struct { fields } => {
                    for id in fields {
                        let Some(field) = e.fields.get(id.index()) else {
                            return false;
                        };
                        pending.push((field.ty, depth + 1));
                    }
                }
                HirTypeKind::Tuple(elements) => {
                    pending.extend(elements.iter().map(|t| (*t, depth + 1)))
                }
                HirTypeKind::Array { element, .. } => pending.push((*element, depth + 1)),
                _ => return false,
            }
        }
        true
    }
    fn scalar_field(
        &self,
        pointee: HirTypeId,
        offset: u64,
        access: HirTypeId,
    ) -> Option<LogicType<HirTypeId>> {
        let e = self.0;
        let HirTypeKind::Struct { fields } = &e.type_definition(pointee)?.kind else {
            return None;
        };
        let layout = e.resolved_layout(pointee)?;
        fields
            .iter()
            .filter_map(|id| e.fields.get(id.index()))
            .find(|field| {
                field.ty == access
                    && layout
                        .fields
                        .iter()
                        .any(|f| f.field == field.id && f.offset_bytes == offset)
            })?;
        e.predicate_logic_type(access)
            .filter(|ty| matches!(ty, LogicType::Bool | LogicType::U64 | LogicType::Usize))
    }
    fn raw_field(&self, pointee: HirTypeId, index: u32) -> Option<HirTypeId> {
        let e = self.0;
        let HirTypeKind::Struct { fields } = &e.type_definition(pointee)?.kind else {
            return None;
        };
        let field = e.fields.get(fields.get(index as usize)?.index())?;
        let HirTypeKind::RawPointer { pointee, .. } = e.type_definition(field.ty)?.kind else {
            return None;
        };
        Some(pointee)
    }
}

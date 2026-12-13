//! Source binding and independent HIR validation for checked auxiliary specs.
mod induction;
use super::*;
use crate::frontend::{AstHelperUse, AstLogicalExpression as L, AstLogicalExpressionKind as K};
use crate::predicate_logic::{LogicType, auxiliary::*};

struct SourceDefinitions<'a>(&'a [HirPredicate]);
impl Definitions<HirTypeId> for SourceDefinitions<'_> {
    fn predicate(&self, id: u32) -> Option<(u32, &crate::PredicateBody<HirTypeId>)> {
        let p = self.0.get(id as usize)?;
        Some((p.module.get(), p.representation.as_ref()?))
    }
}

impl Elaborator {
    pub(super) fn declare_helpers(&mut self, files: &[&AstFile]) -> Result<(), FrontendFailure> {
        let declarations: Vec<_> = files
            .iter()
            .enumerate()
            .flat_map(|(m, f)| f.helpers.iter().map(move |h| (m, h)))
            .collect();
        if declarations.len() > MAX_HELPERS {
            return Err(FrontendFailure::unsupported(
                files[0].span,
                "auxiliary declaration budget exceeded",
            ));
        }
        let helper_names: Vec<_> = declarations
            .iter()
            .map(|(m, h)| self.graph.declared_key(*m, &h.name))
            .collect();
        for (module, h) in &declarations {
            self.current_module = *module;
            let bad = || {
                FrontendFailure::unsupported(h.span, "invalid or unproved auxiliary specification")
            };
            let mut parameters = Vec::new();
            let mut binders = BTreeSet::new();
            for p in &h.parameters {
                if !binders.insert(&p.name) {
                    return Err(bad());
                }
                let ty = self.resolve_ast_type(&p.ty, p.span)?;
                let ty = self.predicate_logic_type(ty).ok_or_else(bad)?;
                parameters.push(match ty {
                    LogicType::Resource(t) if h.induction.is_some() => LogicType::Address(t),
                    t => t,
                });
            }
            let names = h
                .parameters
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>();
            let claim = |e| {
                if h.induction.is_some() {
                    self.induction_claim(&names, e)
                } else {
                    self.helper_claim(&names, e)
                }
            };
            let definition = Definition {
                name: self.declaration_key(&h.name),
                module: *module as u32,
                parameters,
                premise: claim(&h.premise)?,
                conclusion: claim(&h.conclusion)?,
                induction: h
                    .induction
                    .as_ref()
                    .map(|p| {
                        names
                            .iter()
                            .position(|n| *n == p)
                            .map(|i| i as u32)
                            .ok_or_else(bad)
                    })
                    .transpose()?,
                dependencies: h
                    .dependencies
                    .iter()
                    .map(|n| {
                        helper_names
                            .iter()
                            .position(|x| *x == self.key(n))
                            .map(|x| x as u32)
                            .ok_or_else(bad)
                    })
                    .collect::<Result<_, _>>()?,
            };
            let proof = if let Some(&dependency) = definition.dependencies.first() {
                Proof::Dependency(dependency)
            } else {
                candidate(&definition, &SourceDefinitions(&self.predicates)).ok_or_else(bad)?
            };
            self.specs
                .helpers
                .push(CheckedDeclaration { definition, proof });
        }
        if !replay(&self.specs.helpers, &SourceDefinitions(&self.predicates)) {
            return Err(FrontendFailure::unsupported(
                declarations.first().map_or(files[0].span, |(_, h)| h.span),
                "auxiliary proof failed: invalid implication, dependency or cycle",
            ));
        }
        Ok(())
    }
    fn helper_claim(&self, names: &[&str], e: &L) -> Result<Claim, FrontendFailure> {
        let bad = || {
            FrontendFailure::unsupported(
                e.span,
                "auxiliary helper claims require true, same-typed parameter equality or a finite single-node predicate",
            )
        };
        let parameter = |e: &crate::frontend::AstExpression| match &e.kind {
            AstExpressionKind::Name(n) => names.iter().position(|p| *p == n).map(|x| x as u32),
            _ => None,
        };
        match &e.kind {
            K::Value(v) => match &v.kind {
                AstExpressionKind::Bool(true) => Ok(Claim::True),
                AstExpressionKind::Call { callee, arguments } if arguments.len() == 2 => {
                    Ok(Claim::EmptySegment {
                        predicate: self
                            .predicate_names
                            .get(&self.key(callee))
                            .ok_or_else(bad)?
                            .get(),
                        root: parameter(&arguments[0]).ok_or_else(bad)?,
                        end: parameter(&arguments[1]).ok_or_else(bad)?,
                    })
                }
                AstExpressionKind::Call { callee, arguments } if arguments.len() == 1 => {
                    Ok(Claim::Predicate {
                        predicate: self
                            .predicate_names
                            .get(&self.key(callee))
                            .ok_or_else(bad)?
                            .get(),
                        argument: parameter(&arguments[0]).ok_or_else(bad)?,
                    })
                }
                _ => Err(bad()),
            },
            K::Binary {
                operator: crate::Punctuation::EqualEqual,
                left,
                right,
            } => {
                let (K::Value(left), K::Value(right)) = (&left.kind, &right.kind) else {
                    return Err(bad());
                };
                Ok(Claim::Equal(
                    parameter(left).ok_or_else(bad)?,
                    parameter(right).ok_or_else(bad)?,
                ))
            }
            _ => Err(bad()),
        }
    }
    /// Candidate generation is source-only. Emit the same concrete evidence
    /// as an explicit use; neither HIR nor VIR replay searches for a proof.
    pub(super) fn select_helper<R>(
        &self,
        use_: &AstHelperUse,
        mut check: impl FnMut(usize) -> Result<R, FrontendFailure>,
    ) -> Result<R, FrontendFailure> {
        let error = || {
            FrontendFailure::unsupported(
                use_.span,
                "auxiliary helper candidate is missing, private, ambiguous or does not match this obligation",
            )
        };
        if applications(&self.specs) >= MAX_APPLICATIONS {
            return Err(FrontendFailure::unsupported(
                use_.span,
                "auxiliary application budget exceeded",
            ));
        }
        if !use_.name.is_empty() {
            let key = self.key(&use_.name);
            let id = self
                .specs
                .helpers
                .iter()
                .position(|h| h.definition.name == key)
                .ok_or_else(error)?;
            return check(id);
        }
        let mut selected = None;
        let candidates = self.specs.helpers.iter().enumerate().filter(|(_, h)| {
            h.definition.module == self.current_module as u32
                && h.definition.parameters.len() == use_.arguments.len()
        });
        for (work, (id, _)) in candidates.enumerate() {
            if work >= MAX_MATCHES {
                return Err(FrontendFailure::unsupported(
                    use_.span,
                    "auxiliary candidate budget exceeded",
                ));
            }
            if let Ok(candidate) = check(id)
                && selected.replace(candidate).is_some()
            {
                return Err(error());
            }
        }
        selected.ok_or_else(error)
    }

    pub(super) fn bind_helper(
        &mut self,
        use_: &AstHelperUse,
        target: Target,
        goal: &L,
    ) -> Result<(), FrontendFailure> {
        let application =
            self.select_helper(use_, |id| self.helper_application(id, use_, target, goal))?;
        self.specs.helper_applications.push(application);
        Ok(())
    }

    fn helper_application(
        &self,
        id: usize,
        use_: &AstHelperUse,
        target: Target,
        goal: &L,
    ) -> Result<Application, FrontendFailure> {
        let bad = || {
            FrontendFailure::unsupported(
                use_.span,
                "auxiliary helper candidate is missing, private, ill-typed or does not match this requires clause",
            )
        };
        let helper = &self.specs.helpers[id];
        let h = &helper.definition;
        if h.module != self.current_module as u32 || use_.arguments.len() != h.parameters.len() {
            return Err(bad());
        }
        let function = self.current_function.ok_or_else(bad)?;
        let is_loop = matches!(target, Target::Loop(_));
        if is_loop
            && h.parameters
                .iter()
                .any(|t| !matches!(t, LogicType::U64 | LogicType::Bool))
        {
            return Err(bad());
        }
        let count = if is_loop {
            self.locals.len()
        } else {
            self.function_declarations[function.index()]
                .signature
                .parameters
                .len()
        };
        let parameters = use_
            .arguments
            .iter()
            .map(|name| {
                let binding = self
                    .scopes
                    .iter()
                    .rev()
                    .find_map(|s| s.bindings.get(name))
                    .ok_or_else(bad)?;
                (binding.local.index() < count)
                    .then_some(binding.local.get())
                    .ok_or_else(bad)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let names = self
            .locals
            .iter()
            .take(count)
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>();
        let claim = if h.induction.is_some() {
            if !matches!(target, Target::Interface(_))
                || !h.dependencies.is_empty()
                || !matches!(&helper.proof, Proof::Induction(p) if p.rule == crate::predicate_logic::auxiliary::induction::InductionRule::Concatenate)
            {
                return Err(bad());
            }
            self.induction_claim(&names, goal)?
        } else {
            self.helper_claim(&names, goal)?
        };
        if substitute(&h.conclusion, &parameters) != Some(claim) {
            return Err(bad());
        }
        for (index, expected) in parameters.iter().zip(&h.parameters) {
            let ty = self.locals.get(*index as usize).ok_or_else(bad)?.ty;
            let actual = match self.type_definition(ty).map(|t| &t.kind) {
                Some(HirTypeKind::Own { pointee }) => Some(LogicType::Resource(*pointee)),
                _ => self.predicate_logic_type(ty),
            };
            let actual = match actual {
                Some(LogicType::Resource(t)) if h.induction.is_some() => {
                    Some(LogicType::Address(t))
                }
                other => other,
            };
            if actual != Some(*expected) {
                return Err(bad());
            }
        }
        Ok(Application {
            helper: id as u32,
            function: function.get(),
            parameters,
            target,
        })
    }
}

fn applications(specs: &HirSpecEnvironment) -> usize {
    specs.helper_applications.len()
        + specs
            .predicate_actions
            .iter()
            .filter(|a| matches!(&a.kind, HirPredicateActionKind::Inductive(r) if r.uses_helper()))
            .count()
}

pub(super) fn validate(program: &HirProgram) -> bool {
    let specs = program.specs();
    if !replay(&specs.helpers, &SourceDefinitions(program.predicates()))
        || applications(specs) > MAX_APPLICATIONS
    {
        return false;
    }
    if specs.helpers.iter().any(|h| {
        program
            .modules()
            .get(h.definition.module as usize)
            .is_none()
            || h.definition.parameters.iter().any(|t| match t {
                LogicType::Resource(t) | LogicType::Address(t) => {
                    program.type_definition(*t).is_none()
                }
                _ => false,
            })
    }) {
        return false;
    }
    let mut targets = BTreeSet::new();
    for app in &specs.helper_applications {
        let Some(helper) = specs.helpers.get(app.helper as usize) else {
            return false;
        };
        let Some(f) = program.function_by_id(HirFunctionId::new(app.function)) else {
            return false;
        };
        if helper.definition.module != f.module.get()
            || app.parameters.len() != helper.definition.parameters.len()
            || !targets.insert(app.target)
        {
            return false;
        }
        let is_loop = matches!(app.target, Target::Loop(_));
        for (p, expected) in app.parameters.iter().zip(&helper.definition.parameters) {
            let ty = if is_loop {
                if !matches!(expected, LogicType::U64 | LogicType::Bool) {
                    return false;
                }
                f.body()
                    .and_then(|b| b.locals.get(*p as usize))
                    .map(|l| l.ty)
            } else {
                f.signature.parameters.get(*p as usize).copied()
            };
            let Some(ty) = ty.and_then(|t| program.type_kind(t)) else {
                return false;
            };
            let actual = match ty {
                HirTypeKind::Bool => LogicType::Bool,
                HirTypeKind::Integer(HirIntegerType::U64) => LogicType::U64,
                HirTypeKind::Integer(HirIntegerType::Usize) => LogicType::Usize,
                HirTypeKind::Own { pointee } | HirTypeKind::RawPointer { pointee, .. } => {
                    if helper.definition.induction.is_some() {
                        LogicType::Address(*pointee)
                    } else {
                        LogicType::Resource(*pointee)
                    }
                }
                _ => return false,
            };
            if actual != *expected {
                return false;
            }
        }
        let actual = match app.target {
            Target::Interface(i) => {
                let Some(i) = specs.predicate_interfaces.get(i as usize) else {
                    return false;
                };
                if i.function != f.id
                    || i.ensures
                    || i.in_place
                    || i.parameters.len() != 1
                    || i.fields.iter().any(|p| !p.is_empty())
                {
                    return false;
                }
                if helper.definition.induction.is_some() {
                    let Some(args) = i
                        .arguments
                        .inputs
                        .iter()
                        .map(|(_, input)| match input {
                            crate::predicate_logic::WitnessInput::Scalar(p) => Some(p.get()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    else {
                        return false;
                    };
                    let Some(goal) = concatenation_goal(helper, i.predicate.get(), args) else {
                        return false;
                    };
                    goal
                } else if matches!(
                    program
                        .predicate(i.predicate)
                        .and_then(|p| p.representation.as_ref()),
                    Some(crate::PredicateBody::Inductive(_))
                ) {
                    let [
                        (_, crate::predicate_logic::WitnessInput::Scalar(root)),
                        (_, crate::predicate_logic::WitnessInput::Scalar(end)),
                    ] = i.arguments.inputs.as_slice()
                    else {
                        return false;
                    };
                    Claim::EmptySegment {
                        predicate: i.predicate.get(),
                        root: root.get(),
                        end: end.get(),
                    }
                } else {
                    Claim::Predicate {
                        predicate: i.predicate.get(),
                        argument: i.parameters[0],
                    }
                }
            }
            Target::Clause(i) | Target::Loop(i) => {
                let Some(c) = specs.clauses.get(i as usize) else {
                    return false;
                };
                if is_loop {
                    let HirSpecClauseOwner::LoopInvariant(id) = c.owner else {
                        return false;
                    };
                    if specs
                        .loop_invariants
                        .get(id.index())
                        .is_none_or(|inv| inv.function != f.id || inv.clause != c.id)
                    {
                        return false;
                    }
                } else if c.owner
                    != (HirSpecClauseOwner::Contract {
                        contract: f.contract,
                        position: HirSpecContractPosition::Requires,
                    })
                {
                    return false;
                }
                let HirSpecRoot::Pure(root) = c.root else {
                    return false;
                };
                let Some(term) = specs.terms.get(root.index()) else {
                    return false;
                };
                let param = |id: HirSpecTermId| match specs.terms.get(id.index())?.kind {
                    HirSpecTermKind::Snapshot(HirSpecSnapshot::Local { function, local })
                        if function == f.id =>
                    {
                        if is_loop {
                            return Some(local.get());
                        }
                        f.body()?
                            .parameters
                            .iter()
                            .position(|p| *p == local)
                            .map(|x| x as u32)
                    }
                    _ => None,
                };
                match term.kind {
                    HirSpecTermKind::Bool(true) => Claim::True,
                    HirSpecTermKind::Equal { left, right } => {
                        let (Some(a), Some(b)) = (param(left), param(right)) else {
                            return false;
                        };
                        Claim::Equal(a, b)
                    }
                    _ => return false,
                }
            }
        };
        if substitute(&helper.definition.conclusion, &app.parameters) != Some(actual) {
            return false;
        }
    }
    true
}

pub(super) fn declaration_only(program: &HirProgram, predicate: HirPredicateId) -> bool {
    !program
        .specs()
        .predicate_actions
        .iter()
        .any(|a| a.predicate == predicate)
        && !program
            .specs()
            .predicate_interfaces
            .iter()
            .any(|i| i.predicate == predicate)
        && program.specs().helpers.iter().any(|h| {
            matches!(&h.definition.conclusion, Claim::Spatial(c)
                if c.segments.iter().any(|s| s.predicate == predicate.get()))
        })
}

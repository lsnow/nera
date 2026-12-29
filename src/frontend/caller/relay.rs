//! Exact tail delegation. Check the whole body, signature, order of actuals
//! and source obligations. Only explicitly repeated guarantees are forwarded.
use super::*;
use crate::{InterfaceModule, PublicModuleSummary, Punctuation};

pub(super) fn verify(
    ast: &AstFile,
    path: &str,
    imports: &Imports,
    authorized: &BTreeMap<String, ImportAssumption>,
    calls: &mut Vec<ImportedCall>,
    d: &mut ModuleDiagnostic,
) -> Result<ImportAssumption> {
    let identity = InterfaceModuleIdentity {
        path: path.split("::").map(String::from).collect(),
    };
    let mut module = InterfaceModule {
        identity: identity.clone(),
        functions: vec![],
        types: vec![],
    };
    let mut contracts = ModuleContracts::default();
    let mut effects = BTreeMap::new();
    let mut exits = BTreeMap::new();
    let mut opaque = BTreeSet::new();
    if ast.functions.is_empty() {
        return Err(reject("empty relay"));
    }
    for f in &ast.functions {
        if !ast.is_public(&f.name)
            || f.parameters
                .iter()
                .map(|p| &p.name)
                .collect::<BTreeSet<_>>()
                .len()
                != f.parameters.len()
            || f.parameters.iter().any(|p| p.name == "result")
        {
            return Err(reject("expected public direct delegation"));
        }
        let (expr, unit) = match f.body.statements.as_slice() {
            [
                AstStatement {
                    kind: S::Return { value: Some(expr) },
                    ..
                },
            ] => (expr, false),
            [
                AstStatement {
                    kind: S::Evaluate { expression },
                    ..
                },
                AstStatement {
                    kind: S::Return { value: None },
                    ..
                },
            ] => (expression, true),
            _ => return Err(reject("relay must delegate exactly once")),
        };
        let X::Call { callee, arguments } = &expr.kind else {
            return Err(reject("expected direct call"));
        };
        // Delegation only repeats explicit public predicate contracts.
        // A by-value product or sealed recursive transfer has no such
        // contract here. Never manufacture a relay from the callee's exit.
        let structured = imports
            .bindings
            .get(callee)
            .map(|(key, _)| key)
            .or_else(|| {
                let (key, index, _) = imports.actions.get(callee)?;
                imports.protocols[*index].predicate.is_none().then_some(key)
            });
        if let Some(key) = structured {
            d.reason = ModuleReason::DelegateMismatch;
            d.primary = Some(expr.span);
            d.target(key);
            d.site(SiteRole::Contract, f.span, None);
            return Err(reject("structured delivery requires a direct application"));
        }
        let (key, protocol, action) = imports
            .actions
            .get(callee)
            .ok_or_else(|| Error::Import(callee.clone()))?;
        if unit != matches!(action, Action::Consume | Action::Restore)
            || !arguments
                .iter()
                .map(name)
                .eq(f.parameters.iter().map(|p| Some(p.name.as_str())))
            || !matches_contract(f, *protocol, *action, imports)
        {
            d.reason = ModuleReason::DelegateMismatch;
            d.primary = Some(expr.span);
            d.target(key);
            d.site(SiteRole::Contract, f.span, None);
            return Err(reject("delegate signature, arguments or contract mismatch"));
        }
        let Key::Named { module: origin, .. } = key else {
            return Err(reject("generic relay"));
        };
        let source = &authorized[&origin.path.join("::")];
        let mut signature = source
            .summary
            .module()
            .functions
            .iter()
            .find(|g| &g.identity == key)
            .unwrap()
            .clone();
        let dest = Key::Named {
            module: identity.clone(),
            name: f.name.clone(),
        };
        signature.identity = dest.clone();
        module.functions.push(signature);
        let mut contract = source.summary.contracts().functions[key].clone();
        contract.reads = None;
        contract.writes = None;
        contract.ensures = if matches!(action, Action::View(_)) {
            vec![
                contract
                    .ensures
                    .into_iter()
                    .find(protocol::upper_bound)
                    .unwrap(),
            ]
        } else {
            vec![]
        };
        for usage in &contract.predicates {
            let resources = &source.summary.contracts().predicates[&usage.predicate];
            for ty in resources {
                if let Ty::Nominal(id) = ty {
                    opaque.insert(id.clone());
                }
            }
            contracts
                .predicates
                .insert(usage.predicate.clone(), resources.clone());
        }
        if contracts.functions.insert(dest.clone(), contract).is_some() {
            return Err(reject("duplicate relay"));
        }
        effects.insert(dest.clone(), source.effects[key].clone());
        exits.insert(dest, source.exits[key]);
        calls.push(ImportedCall {
            target: key.clone(),
            span: expr.span,
        });
    }
    module.functions.sort_by(|a, b| a.identity.cmp(&b.identity));
    let profile = authorized
        .values()
        .next()
        .unwrap()
        .summary
        .profile()
        .clone();
    Ok(ImportAssumption {
        relations: BTreeMap::new(),
        computations: BTreeMap::new(),
        summary: PublicModuleSummary::sealed_relay(profile, module, contracts, opaque),
        effects,
        exits,
    })
}

fn matches_contract(f: &AstFunction, protocol: usize, action: Action, imports: &Imports) -> bool {
    let source = &imports.protocols[protocol];
    let ty = T::Named(source.ty.clone());
    let owner = T::OwnPointer {
        pointee: Box::new(ty.clone()),
    };
    let borrow = |t| T::Reference {
        pointee: Box::new(t),
        mutable: true,
    };
    let (params, result) = match action {
        Action::Create => (vec![], owner),
        Action::Consume => (vec![owner], T::Unit),
        Action::Replace(dest) => (
            vec![owner],
            T::OwnPointer {
                pointee: Box::new(T::Named(imports.protocols[dest].ty.clone())),
            },
        ),
        Action::Restore => (vec![borrow(ty)], T::Unit),
        Action::View(_) => (
            vec![borrow(ty), T::Usize],
            borrow(T::Slice {
                element: Box::new(T::U64),
            }),
        ),
        _ => return false,
    };
    if !f.parameters.iter().map(|p| &p.ty).eq(params.iter()) || result != f.return_type {
        return false;
    }
    let mut pre = action == Action::Create;
    let mut post = action == Action::Consume;
    let mut bound = !matches!(action, Action::View(_));
    let mut length = bound;
    for clause in &f.clauses {
        if clause.effect.is_some() || clause.helper.is_some() {
            return false;
        }
        let predicate = match action {
            Action::Replace(dest) if clause.ensures => &imports.protocols[dest].predicate,
            _ => &source.predicate,
        };
        let Some(predicate) = predicate else {
            return false;
        };
        if let Some(actual) = predicate_argument(clause, predicate) {
            let expected = if action == Action::Create
                || (matches!(action, Action::Replace(_)) && clause.ensures)
            {
                "result"
            } else {
                &f.parameters[0].name
            };
            let seen = if clause.ensures { &mut post } else { &mut pre };
            if *seen || actual != expected {
                return false;
            }
            *seen = true;
        } else {
            let Action::View(limit) = action else {
                return false;
            };
            let L::Binary {
                operator: Punctuation::LessEqual,
                left,
                right,
            } = &clause.expression.kind
            else {
                return false;
            };
            let count = Some(f.parameters[1].name.as_str());
            if clause.ensures && !length && logical_name(right) == count && predicate_len(left) {
                length = true;
            } else if !clause.ensures
                && !bound
                && logical_name(left) == count
                && matches!(right.kind,L::Value(AstExpression{kind:X::Integer{value,explicit_usize:true,..},..}) if value==limit)
            {
                bound = true;
            } else {
                return false;
            }
        }
    }
    pre && post && bound && length
}
fn predicate_len(e: &AstLogicalExpression) -> bool {
    match &e.kind {
        L::Call { callee, arguments } => {
            callee == "len" && arguments.len() == 1 && logical_name(&arguments[0]) == Some("result")
        }
        L::Value(AstExpression {
            kind: X::Call { callee, arguments },
            ..
        }) => callee == "len" && arguments.len() == 1 && name(&arguments[0]) == Some("result"),
        _ => false,
    }
}

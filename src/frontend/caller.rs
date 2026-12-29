//! Verification-only import elaboration. Resolve public declarations before
//! lowering the caller. Never add a callee body or relax VIR resolution.
use super::*;
use crate::session::diagnostics::{ModuleDiagnostic, ModuleReason, SiteRole};
use crate::{
    HirSpecContractPosition as Side,
    InterfaceBinder::{Parameter, Result as Output},
    InterfaceDeclarationIdentity as Key, InterfaceModuleIdentity, InterfaceType as Ty,
    interface_contract::*,
    session::{CallerError as Error, CompilationInput, ImportAssumption, ImportedCall},
};
use AstExpressionKind as X;
use AstLogicalExpressionKind as L;
use AstStatementKind as S;
use AstType as T;
use Error::Unsupported as reject;
use std::collections::{BTreeMap, BTreeSet};
type CallerProof = (Vec<ImportedCall>, Proof, Vec<(String, ByteSpan)>);
mod lower;
pub(crate) mod products;
mod protocol;
pub(crate) use protocol::migration::replay;
mod relay;
use protocol::{Action, Imports};
type Result<V> = std::result::Result<V, Error>;

fn frontend(e: FrontendFailure) -> Error {
    Error::Frontend(e.span, e.message)
}

pub(crate) enum Proof {
    Delegate(Box<ImportAssumption>),
    Application(Box<crate::ProgramVerification>),
    Products,
}

pub(crate) fn verify(
    input: &CompilationInput,
    path: &str,
    authorized: &BTreeMap<String, ImportAssumption>,
    d: &mut ModuleDiagnostic,
) -> Result<(CallerProof, Option<crate::session::protocol::Report>)> {
    use crate::{predicate_logic::LogicBudget, session::protocol::Report};
    if authorized.values().any(|a| !a.relations.is_empty()) {
        return products::verify(input, path, authorized, &mut LogicBudget::default())
            .map(|(p, r)| (p, Some(r)));
    }
    let mut plan = None;
    let proof = verify_using(input, path, authorized, d, |imports| {
        if input.entry().is_some() || !imports.pending.is_empty() {
            let mut budget = LogicBudget::default();
            let start = budget.remaining();
            budget.charge(1).map_err(|_| reject("protocol budget"))?;
            let operations = imports.migrate(authorized, &mut budget).map_err(|_| {
                reject("public resource protocol disagrees with the admitted import")
            })?;
            if input.entry().is_none() {
                // A relay may import a structured signature, but cannot
                // reissue a private delivery or publish an application.
                return Ok(());
            }
            plan = Some(Report {
                relations: BTreeMap::new(),
                applications: vec![],
                operations,
                calls: 0,
                logic_steps: start - budget.remaining(),
            });
        }
        Ok(())
    })?;
    if let Some(report) = &mut plan {
        report.calls = proof.0.len();
    }
    Ok((proof, plan))
}

// Both issuance and replay elaborate the current source against the
// authorized imports. No alternate structured classifier on replay.
fn verify_using(
    input: &CompilationInput,
    path: &str,
    authorized: &BTreeMap<String, ImportAssumption>,
    d: &mut ModuleDiagnostic,
    prepare: impl FnOnce(&mut Imports) -> Result<()>,
) -> Result<CallerProof> {
    let source = input.source();
    let tokens = lex(source);
    if !tokens.issues().is_empty()
        || tokens
            .tokens()
            .iter()
            .any(|t| t.kind() == TokenKind::Identifier && !t.raw(source).is_ascii())
    {
        return Err(reject("invalid caller tokens"));
    }
    let mut ast = parser::parse(source, tokens.tokens(), true)
        .map_err(frontend)?
        .ast;
    if ast.module_name() != Some(path)
        || !ast.enums.is_empty()
        || !ast.predicates.is_empty()
        || ast.protocol.is_some()
        || !ast.deliveries.is_empty()
        || !ast.helpers.is_empty()
        || ast.functions.iter().any(|f| !f.generics.is_empty())
    {
        return Err(reject("expected a concrete sealed-interface caller"));
    }
    let declarations = ast.imports.clone();
    let mut imports =
        Imports::resolve(&ast, authorized, d).inspect_err(|_| d.import_sites(&declarations))?;
    prepare(&mut imports)?;
    // A local grouping of imported coordinates is itself Copy. In particular,
    // never admit a local declaration that could hold an owner or view.
    if ast.structs.iter().any(|s| {
        s.opaque
            || !s.generics.is_empty()
            || s.fields.is_empty()
            || !s.fields.iter().all(|f| imports.data.parameter(&f.ty))
    }) {
        return Err(reject("expected a local group of imported coordinates"));
    }
    let mut calls = vec![];
    if input.entry().is_none() {
        if !imports.data.records.is_empty() || !ast.structs.is_empty() {
            return Err(reject("transparent data requires an application"));
        }
        let module = relay::verify(&ast, path, &imports, authorized, &mut calls, d)
            .inspect_err(|_| d.import_sites(&declarations))?;
        return Ok((calls, Proof::Delegate(Box::new(module)), declarations));
    }
    let entry = input.entry().unwrap();
    if !ast.public.is_empty()
        || !ast.functions.iter().any(|f| {
            format!("{path}::{}", f.name) == entry
                && f.parameters.is_empty()
                && f.clauses.is_empty()
                && matches!(f.return_type, T::U64 | T::Unit)
        })
    {
        return Err(reject("expected parameterless application entry"));
    }
    let mut identifiers = BTreeMap::<_, Vec<_>>::new();
    for t in tokens
        .tokens()
        .iter()
        .filter(|t| t.kind() == TokenKind::Identifier)
    {
        identifiers
            .entry(t.raw(source))
            .or_default()
            .push(t.span().start());
    }
    lower::application(&mut ast, entry, &imports, &mut calls, &identifiers, d)
        .inspect_err(|_| d.import_sites(&declarations))?;
    // Only actual caller functions enter HIR/VIR. The proof unit is local
    // to this invocation; it has universally quantified inputs, not an ABI.
    let graph = modules::ModuleGraph::build(&[(path.into(), &ast)], entry).map_err(frontend)?;
    let hir = hir::elaborate_modules(&[&ast], graph).map_err(frontend)?;
    let vir = super::lower::lower_modules(&hir, &[source]).map_err(frontend)?;
    let resolved = vir
        .resolve()
        .map_err(|_| reject("unresolved caller"))?
        .for_provider();
    if crate::verifier::summary::components(&resolved)
        .iter()
        .any(|c| c.recursive)
        || !vir.as_unit().specs.trust_entries().is_empty()
    {
        return Err(reject("recursive or trusted caller"));
    }
    let report = crate::verify_program(&resolved, input.effective().analysis())
        .map_err(Error::Verification)?;
    if !report.is_memory_checked_core0() {
        if let Some(first) = report.diagnostics().first() {
            let site = first.source_span();
            for call in &calls {
                if call.span.start() < site.end() && site.start() < call.span.end() {
                    d.site(SiteRole::Call, call.span, Some(call.target.clone()));
                }
            }
            if let [related] = d.related.as_slice()
                && let Some(key) = related.target.clone()
            {
                d.target(&key);
                d.import_sites(&declarations);
            }
        }
        return Err(Error::Unproved(report.diagnostics().to_vec()));
    }
    Ok((calls, Proof::Application(Box::new(report)), declarations))
}

fn name(expr: &AstExpression) -> Option<&str> {
    match &expr.kind {
        X::Name(n) => Some(n),
        _ => None,
    }
}
fn logical_name(expr: &AstLogicalExpression) -> Option<&str> {
    match &expr.kind {
        L::Value(v) => name(v),
        _ => None,
    }
}
fn predicate_argument<'a>(clause: &'a AstFunctionClause, predicate: &str) -> Option<&'a str> {
    if clause.helper.is_some() || clause.effect.is_some() {
        return None;
    }
    match &clause.expression.kind {
        L::Call { callee, arguments } if callee == predicate && arguments.len() == 1 => {
            logical_name(&arguments[0])
        }
        L::Value(AstExpression {
            kind: X::Call { callee, arguments },
            ..
        }) if callee == predicate && arguments.len() == 1 => name(&arguments[0]),
        _ => None,
    }
}

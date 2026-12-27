use super::*;
use crate::{
    HirProgramTables, HirSpecClause, HirSpecClauseId, HirSpecClauseOwner, HirSpecTerm,
    HirSpecTermId, HirSpecTermKind, HirTrustEntry, HirTrustEntryId, HirTrustScope, SourceFile,
    session::CompilerSession,
};

// Trust has a validated HIR table but no general source `assume`. Exercise
// only the projector with a validated fixture, never a verification result.
#[test]
fn trust_is_a_separate_entry_clause_not_a_proved_fact() {
    let analysis = CompilerSession::single(
        SourceFile::from_text("input.nera", "pub fn main()->u64{return 42;}"),
        Default::default(),
    )
    .analyze("input.nera")
    .unwrap();
    let mut projector =
        Projector::new(&analysis, InterfaceArtifactVersion::PUBLIC_SUMMARY).unwrap();
    let base = projector.hir;
    let mut tables = HirProgramTables {
        data_layout: base.data_layout(),
        entry_module: base.entry_module_id(),
        entry_function: base.entry_function_id(),
        modules: base.modules().to_vec(),
        types: base.types().to_vec(),
        type_capabilities: base.type_capability_table().to_vec(),
        layouts: base.layouts().to_vec(),
        fields: base.fields().to_vec(),
        variants: base.variants().to_vec(),
        generic_parameters: base.generic_parameters().to_vec(),
        regions: base.regions().to_vec(),
        region_constraints: base.region_constraints().to_vec(),
        functions: base.functions().to_vec(),
        contracts: base.contracts().to_vec(),
        predicates: base.predicates().to_vec(),
        specs: base.specs().clone(),
    };
    let function = base.entry_function();
    let span = function.span;
    let id = HirTrustEntryId::new(0);
    let clause = HirSpecClauseId::new(0);
    let term = HirSpecTermId::new(0);
    let scope = HirTrustScope::FunctionEntry {
        function: function.id,
    };
    let ty = base
        .types()
        .iter()
        .find(|t| matches!(t.kind, HirTypeKind::Bool))
        .unwrap()
        .id;
    tables.specs.terms.push(HirSpecTerm {
        id: term,
        clause,
        ty,
        kind: HirSpecTermKind::Bool(false),
        span,
    });
    tables.specs.clauses.push(HirSpecClause {
        id: clause,
        owner: HirSpecClauseOwner::TrustEntry(id),
        location: scope.location(),
        root: term.into(),
        span,
    });
    tables.specs.trust_entries.push(HirTrustEntry {
        id,
        scope,
        policy: HirTrustPolicyKind::EntryPointAssumption,
        clause,
        span,
    });
    let trusted = HirProgram::from_tables(tables).unwrap();
    projector.hir = &trusted;
    let root = trusted.entry_module();
    let mut module = projector.module(root).unwrap();
    let projected = projector.contracts(root, &mut module).unwrap();
    let f = &projected.functions[&module.functions[0].identity];
    assert!(f.requires.is_empty() && f.ensures.is_empty());
    let [(policy, assumption)] = f.entry_trust.as_slice() else {
        panic!()
    };
    assert_eq!(*policy, HirTrustPolicyKind::EntryPointAssumption);
    assert_eq!(assumption.terms, [(InterfaceType::Bool, Term::Bool(false))]);
}

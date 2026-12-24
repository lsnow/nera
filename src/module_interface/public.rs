//! Detached, descriptive module shapes. Never copy the V1 input identity:
//! it includes every source file, including private implementation bytes.
use super::*;
use crate::CompilerVersions;
use crate::frontend::{AstConstExpression, AstType};

/// Semantic context of a public projection. Work budgets, paths, source
/// snapshots and evidence belong to the implementation side, not this value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicSummaryProfile {
    pub version: InterfaceArtifactVersion,
    pub capability_profile: &'static str,
    pub language: &'static str,
    pub target: &'static str,
    pub runtime: &'static str,
    pub verifier: &'static str,
    pub hir_schema: u32,
    pub vir_schema: u32,
    pub summary_schema: u32,
    pub summary_profile: &'static str,
    pub relation_kernel: u32,
    pub relation_theory: &'static str,
}

impl PublicSummaryProfile {
    pub(crate) fn from_input(input: &CompilationInput) -> Self {
        let p = input.effective().profile();
        let versions = CompilerVersions::CURRENT;
        Self {
            version: versions.public_summary,
            capability_profile: p.profile(),
            language: p.language(),
            target: p.target(),
            runtime: p.runtime(),
            verifier: p.verifier(),
            hir_schema: p.hir_schema(),
            vir_schema: p.vir_schema(),
            summary_schema: versions.summary_schema,
            summary_profile: versions.summary_profile,
            relation_kernel: versions.relation_kernel,
            relation_theory: versions.relation_theory,
        }
    }
}

/// Scoped by the containing function's semantic declaration identity. A
/// tuple result is one logical value, regardless of its physical ABI slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum InterfaceBinder {
    Parameter(u32),
    Result,
}

impl InterfaceFunction {
    pub fn binder_type(&self, binder: InterfaceBinder) -> Option<&InterfaceType> {
        match binder {
            InterfaceBinder::Parameter(index) => self.parameters.get(index as usize),
            InterfaceBinder::Result => Some(&self.result),
        }
    }
}

/// Public V2 shape for one module and the external transparent types required
/// by its declarations. Equality is structural, not implementation identity,
/// verification success, compatibility by implication, or link authorization.
///
/// ```compile_fail
/// # fn inspect(summary: &nera::PublicModuleSummary) {
/// let sources = summary.input();
/// # }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicModuleSummary {
    profile: PublicSummaryProfile,
    module: InterfaceModule,
    required_types: Vec<InterfaceTypeDeclaration>,
    opaque_types: Names,
    contracts: contract::ModuleContracts,
}

impl PublicModuleSummary {
    pub(crate) fn sealed_relay(
        profile: PublicSummaryProfile,
        module: InterfaceModule,
        contracts: contract::ModuleContracts,
        opaque_types: Names,
    ) -> Self {
        Self {
            profile,
            module,
            contracts,
            opaque_types,
            required_types: vec![],
        }
    }
    pub const fn profile(&self) -> &PublicSummaryProfile {
        &self.profile
    }
    pub const fn module(&self) -> &InterfaceModule {
        &self.module
    }
    /// Local and referenced sealed nominal identities, never their layouts.
    pub fn opaque_types(&self) -> &BTreeSet<InterfaceDeclarationIdentity> {
        &self.opaque_types
    }
    pub const fn contracts(&self) -> &contract::ModuleContracts {
        &self.contracts
    }
    /// Transitive external layout dependencies, not re-exports.
    pub fn required_types(&self) -> &[InterfaceTypeDeclaration] {
        &self.required_types
    }
}

impl SourceAnalysis {
    /// Project the public concrete declarations of a `::`-qualified module.
    /// This requires a complete, accepted source analysis, not a successful
    /// verification. No implementation or proof is retained in the result.
    pub fn public_module_summary(
        &self,
        path: &str,
    ) -> Result<PublicModuleSummary, InterfaceArtifactError> {
        let profile = PublicSummaryProfile::from_input(self.input());
        let mut projector = Projector::new(self, profile.version)?;
        let root = projector
            .hir
            .modules()
            .iter()
            .find(|m| m.path.segments().join("::") == path)
            .ok_or(InterfaceArtifactError::Inconsistent(
                "unknown public module path",
            ))?;
        let mut module = projector.module(root)?;
        let contracts = projector.contracts(root, &mut module)?;
        // Do not silently erase unsupported transparent declarations. Products
        // may omit their ABI layout only when bound to an audited result.
        for declaration in &root.declarations {
            if let crate::HirDeclaration::Type(id) = declaration
                && projector.product_fields(root, *id).is_some()
            {
                let name = projector
                    .hir
                    .type_definition(*id)
                    .and_then(|d| d.name.as_deref())
                    .ok_or(InterfaceArtifactError::Inconsistent("unnamed product"))?;
                if projector.is_public_name(root, name)?
                    && !contracts
                        .products
                        .contains_key(&projector.declaration_identity(root, name))
                {
                    return Err(InterfaceArtifactError::Inconsistent(
                        "unbound public package product",
                    ));
                }
            }
        }
        let required_types = projector.required_types(&module, &contracts)?;
        Ok(PublicModuleSummary {
            profile,
            module,
            required_types,
            opaque_types: projector.opaque,
            contracts,
        })
    }
}

type Names = BTreeSet<InterfaceDeclarationIdentity>;

impl Projector<'_> {
    // Index nominal definitions by semantic name, not by dense type ID. Only
    // project reachable layouts: unused/private helper modules must not leak
    // into the public shape or block projection of an unrelated module.
    fn required_types(
        &mut self,
        root: &InterfaceModule,
        contracts: &contract::ModuleContracts,
    ) -> Result<Vec<InterfaceTypeDeclaration>, InterfaceArtifactError> {
        let mut pending = Names::new();
        for predicate in contracts.predicates.values() {
            for resource in predicate {
                collect_type(resource, &mut pending);
            }
        }
        let mut seen = self.opaque.clone();
        seen.extend(contracts.products.keys().cloned());
        for key in &seen {
            collect_arguments(key, &mut pending)?;
        }
        for ty in &root.types {
            seen.insert(ty.identity.clone());
            collect_declaration(ty, &mut pending)?;
        }
        for function in &root.functions {
            collect_arguments(&function.identity, &mut pending)?;
            for ty in function.parameters.iter().chain([&function.result]) {
                collect_type(ty, &mut pending);
            }
        }
        if pending.is_subset(&seen) {
            return Ok(Vec::new());
        }
        let mut index = BTreeMap::new();
        for (&id, &owner) in &self.type_owners {
            let module = self
                .hir
                .module(owner)
                .ok_or(InterfaceArtifactError::Inconsistent("missing type owner"))?;
            let ty = self
                .hir
                .type_definition(id)
                .ok_or(InterfaceArtifactError::Inconsistent("missing nominal type"))?;
            if let Some(name) = &ty.name {
                let key = self.declaration_identity(module, name);
                if index.insert(key, (module, ty)).is_some() {
                    return Err(InterfaceArtifactError::Inconsistent(
                        "duplicate nominal identity",
                    ));
                }
            }
        }
        let mut external = Vec::new();
        while let Some(key) = pending.pop_first() {
            if !seen.insert(key.clone()) {
                continue;
            }
            let &(module, ty) = index.get(&key).ok_or(InterfaceArtifactError::Inconsistent(
                "unresolved public type dependency",
            ))?;
            if !self.is_public_type(module, ty)? {
                return Err(InterfaceArtifactError::Inconsistent(
                    "private type in public summary",
                ));
            }
            if let Some(declaration) = self.type_declaration(module, ty)? {
                collect_declaration(&declaration, &mut pending)?;
                external.push(declaration);
            } else {
                collect_arguments(&key, &mut pending)?;
            }
        }
        external.sort_by(|a, b| a.identity.cmp(&b.identity));
        Ok(external)
    }
}

fn collect_declaration(
    ty: &InterfaceTypeDeclaration,
    names: &mut Names,
) -> Result<(), InterfaceArtifactError> {
    collect_arguments(&ty.identity, names)?;
    let mut visit = |fields: &[InterfaceField]| {
        for field in fields {
            collect_type(&field.ty, names);
        }
    };
    match &ty.kind {
        InterfaceNominalKind::Struct { fields } => visit(fields),
        InterfaceNominalKind::Enum { variants } => {
            for variant in variants {
                visit(&variant.fields);
            }
        }
    }
    Ok(())
}

fn collect_type(ty: &InterfaceType, names: &mut Names) {
    use InterfaceType::*;
    match ty {
        Nominal(id) => {
            names.insert(id.clone());
        }
        Own(t)
        | RawPointer { pointee: t, .. }
        | Reference { pointee: t, .. }
        | Array { element: t, .. }
        | Slice { element: t, .. } => collect_type(t, names),
        Tuple(types) => {
            for t in types {
                collect_type(t, names);
            }
        }
        Function {
            parameters, result, ..
        } => {
            for t in parameters.iter().chain([result.as_ref()]) {
                collect_type(t, names);
            }
        }
        Unit | Bool | Integer(_) | Never => {}
    }
}

// Even a phantom argument is part of a public concrete instance. The
// instantiator has already folded constants and qualified semantic names.
// Reject private or unresolved arguments instead of exposing them in Debug.
fn collect_arguments(
    id: &InterfaceDeclarationIdentity,
    names: &mut Names,
) -> Result<(), InterfaceArtifactError> {
    let InterfaceDeclarationIdentity::ConcreteInstance(instance) = id else {
        return Ok(());
    };
    for argument in &instance.arguments {
        match argument {
            AstGenericArgument::Const(AstConstExpression::Literal(_)) => {}
            AstGenericArgument::Const(_) => return Err(InterfaceArtifactError::UnsupportedType),
            AstGenericArgument::Type(ty) => collect_argument_type(ty, names)?,
        }
    }
    Ok(())
}

fn collect_argument_type(ty: &AstType, names: &mut Names) -> Result<(), InterfaceArtifactError> {
    use AstType::*;
    match ty {
        Named(name) => {
            let (module, name) = name
                .strip_prefix('@')
                .and_then(|s| s.rsplit_once("::"))
                .ok_or(InterfaceArtifactError::UnsupportedType)?;
            names.insert(InterfaceDeclarationIdentity::Named {
                module: InterfaceModuleIdentity {
                    path: module.split("::").map(str::to_owned).collect(),
                },
                name: name.to_owned(),
            });
        }
        Applied { name, arguments } => {
            names.insert(InterfaceDeclarationIdentity::ConcreteInstance(
                InterfaceInstanceIdentity {
                    definition: name
                        .strip_prefix('@')
                        .ok_or(InterfaceArtifactError::UnsupportedType)?
                        .to_owned(),
                    arguments: arguments.clone(),
                },
            ));
        }
        Tuple(types) => {
            for t in types {
                collect_argument_type(t, names)?;
            }
        }
        OwnPointer { pointee: t }
        | RawPointer { pointee: t }
        | Reference { pointee: t, .. }
        | Array { element: t, .. }
        | Slice { element: t } => collect_argument_type(t, names)?,
        ConstArray { .. } => return Err(InterfaceArtifactError::UnsupportedType),
        Unit | Bool | U64 | Usize | OwnU64 | RawU64 => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{SourceFile, session::CompilerSession};

    #[test]
    fn target_and_rule_changes_are_not_the_same_public_summary() {
        let analysis = CompilerSession::single(
            SourceFile::from_text("private.nera", "pub fn main()->u64{return 0;}"),
            Default::default(),
        )
        .analyze("input.nera")
        .unwrap();
        let current = analysis.public_module_summary("crate").unwrap();
        for change in 0..6 {
            let mut stale = current.clone();
            match change {
                0 => stale.profile.target = "another-target",
                1 => stale.profile.summary_schema += 1,
                2 => stale.profile.relation_kernel += 1,
                3 => stale.profile.relation_theory = "other-theory",
                4 => stale.profile.runtime = "other-runtime",
                _ => stale.profile.version = crate::InterfaceArtifactVersion::V1,
            }
            assert_eq!(current.module(), stale.module());
            assert_ne!(current, stale);
        }
    }
}

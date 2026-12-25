//! A private, optional source-level check. No implementation fields or
//! sequence evidence enter AuthorizedModule or the caller's assumptions.
use super::{CompilerSession, VerifiedProvider, provider_program};
use crate::verifier::inductive::extraction::sequence::{
    self, Selector, SequenceError, SequenceReport, SequenceSpec,
};
use crate::{HirFunctionId, HirTypeKind, VirMemoryTypeKind, VirType, predicate_logic::LogicBudget};

// The two tables agree in declaration order, not necessarily numeric IDs
// (unreachable types can disappear) or physical layout order.
fn source_field(
    hir: &crate::HirProgram,
    declaration: &crate::HirFunction,
    memory: &crate::VirMemorySchema,
    f: &crate::VirFunction,
    name: &str,
) -> Option<crate::VirFieldId> {
    let input = *declaration.signature.parameters.first()?;
    let HirTypeKind::Own { pointee } = hir.type_kind(input)? else {
        return None;
    };
    let HirTypeKind::Struct { fields } = hir.type_kind(*pointee)? else {
        return None;
    };
    let VirType::Pointer { access } = f.signature.parameters.first()? else {
        return None;
    };
    let VirMemoryTypeKind::Struct { fields: lowered } = memory.kind(access.ty)? else {
        return None;
    };
    if fields.len() != lowered.len() {
        return None;
    }
    fields.iter().zip(lowered).find_map(|(&id, &slot)| {
        let field = hir.field(id)?;
        (field.owner == *pointee && field.name == name).then_some(slot)
    })
}

impl CompilerSession {
    /// Check an unqualified operation of this exact provider's root module.
    /// Field selectors are source names on the first owner parameter. This
    /// works without an application entry, and does not amend the issuance.
    pub fn verify_provider_sequence(
        &self,
        provider: &VerifiedProvider,
        operation: &str,
        spec: SequenceSpec<&str>,
        budget: &mut LogicBudget,
    ) -> Result<SequenceReport, SequenceError> {
        use SequenceError::{Input, Unchecked, Unsupported};
        if !provider.matches_session(self, provider.root_path()) {
            return Err(Input);
        }
        let frontend = provider.analysis.frontend();
        let unit = provider_program(frontend.vir().ok_or(Unchecked)?).map_err(|_| Unchecked)?;
        let symbol = format!("{}::{operation}", provider.root_path());
        let f = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == symbol)
            .ok_or(Unsupported)?;
        let hir = frontend.hir().ok_or(Unchecked)?;
        let declaration = hir
            .function_by_id(HirFunctionId::new(f.id.get()))
            .ok_or(Unchecked)?;
        if declaration.name != operation {
            return Err(Unsupported);
        }
        let spec = match spec {
            SequenceSpec::Insert { output } => SequenceSpec::Insert { output },
            SequenceSpec::Extract {
                by,
                miss,
                hit,
                detached,
            } => {
                let by = match by {
                    Selector::Address => Selector::Address,
                    Selector::Field(name) => Selector::Field(
                        source_field(hir, declaration, unit.runtime().memory, f, name)
                            .ok_or(Unsupported)?,
                    ),
                };
                SequenceSpec::Extract {
                    by,
                    miss,
                    hit,
                    detached,
                }
            }
        };
        sequence::check(&unit, &provider.report, f.id, &spec, budget)
    }
}

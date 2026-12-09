//! VIR adapter for the pure constructor checker. All accesses are matched
//! against this unit's canonical memory schema, independently of HIR.
use crate::predicate_logic::{LogicBudget, inductive::*};
use crate::{VirMemoryAccess, VirMemorySchema};

pub(super) fn validate(
    memory: &VirMemorySchema,
    body: &InductiveDefinition<VirMemoryAccess>,
) -> Result<ConstructorShape<VirMemoryAccess>, DefinitionError> {
    body.validate(
        &crate::vir::inductive_schema::Schema(memory),
        &mut LogicBudget::default(),
    )
}

//! Source origin and ABI lookup around the shared typed boundary checker.
use crate::predicate_logic::inductive::InductiveDefinition;
use crate::{VirMemoryAccess, VirPredicateInterface, VirUnit};

pub(super) fn valid(
    unit: &VirUnit,
    interface: &VirPredicateInterface,
    definition: &InductiveDefinition<VirMemoryAccess>,
) -> bool {
    super::origin_belongs_to_function(unit, interface.function, interface.origin)
        && unit
            .runtime
            .abis
            .function(interface.function)
            .is_some_and(|abi| {
                crate::vir::inductive_interface::valid_bindings(
                    &unit.memory,
                    &abi.signature,
                    interface,
                    definition,
                )
            })
}

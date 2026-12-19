//! Resource context at the checked instruction, not a reconstructed path.
use super::*;
use crate::{AbstractProvenance, ResourceObligationKind as K, VerifierFindingSite, VirInstruction};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceRelation {
    PredicateDefinition,
    PredicateInterface {
        ensures: bool,
    },
    Permission {
        case: usize,
        availability: PermissionAvailability,
        authority: PermissionAuthority,
    },
    /// May be disjoint or even the permission's own loan. Not a conflict proof.
    SameAllocationLoan {
        case: usize,
        loan: VirLoanId,
        activity: LoanActivity,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResourceSite {
    pub relation: ResourceRelation,
    pub position: Option<VirSourceSpan>,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceContext {
    pub sites: Vec<ResourceSite>,
    pub truncated: bool,
}
impl ResourceContext {
    fn add(&mut self, relation: ResourceRelation, position: Option<VirSourceSpan>) {
        if self.sites.len() == 16 {
            self.truncated = true;
            return;
        }
        self.sites.push(ResourceSite { relation, position });
    }
}
impl VerificationPreview {
    /// Index in this preview's diagnostics, not an ID from another unit.
    pub fn resource_context(&self, index: usize) -> Option<ResourceContext> {
        use ResourceRelation as R;
        let d = self.diagnostics()?.get(index)?;
        let DiagnosticCheck::Resource(o) = d.check() else {
            return None;
        };
        let unit = self.validated_unit()?.as_unit();
        let function = d.function();
        let mut context = ResourceContext::default();
        let instruction = match d.finding().site() {
            VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. }) => {
                Some((block, usize::try_from(ordinal).ok()?))
            }
            _ => None,
        };
        let kind = o.kind();
        if let K::PredicateActionValid { .. } | K::PredicateInterfaceValid { .. } = kind {
            let predicate = match kind {
                K::PredicateActionValid { action } => {
                    unit.specs
                        .predicate_actions()
                        .iter()
                        .find(|a| a.id == action)?
                        .predicate
                }
                K::PredicateInterfaceValid { predicate, .. } => predicate,
                _ => unreachable!(),
            };
            let p = unit.specs.predicates().iter().find(|p| p.id == predicate)?;
            context.add(
                R::PredicateDefinition,
                unit.source_map.source_span_for_origin(p.origin),
            );
            if let K::PredicateInterfaceValid { ensures, .. } = kind {
                let owner = if let Some((block, n)) = instruction {
                    let body = unit.runtime.functions.iter().find(|f| f.id == function)?;
                    let i = body
                        .blocks
                        .iter()
                        .find(|b| b.id == block)?
                        .instructions
                        .get(n)?;
                    let VirInstruction::Call { target, .. } = &i.instruction else {
                        return Some(context);
                    };
                    unit.runtime
                        .functions
                        .iter()
                        .find(|f| f.name == target.symbol && f.contract == target.contract)?
                        .id
                } else {
                    function
                };
                for interface in unit.specs.predicate_interfaces().iter().filter(|i| {
                    i.function == owner && i.predicate == predicate && i.ensures == ensures
                }) {
                    context.add(
                        R::PredicateInterface { ensures },
                        unit.source_map.source_span_for_origin(interface.origin),
                    );
                }
            }
            return Some(context);
        }
        let FactKey::Value(id) = d.fact_key()? else {
            return None;
        };
        let (block, n) = instruction?;
        let states = self
            .verification()?
            .functions()
            .get(&function)?
            .cfg()
            .block(block)?;
        let before = if n == 0 {
            states.entry_conditional_state()
        } else {
            states.instruction_conditional_states().get(n - 1)?
        };
        for (case, state) in before.cases().iter().enumerate() {
            let Some(AbstractValue::Permission(p)) = state.value(id) else {
                continue;
            };
            context.add(
                R::Permission {
                    case,
                    availability: p.availability(),
                    authority: p.authority(),
                },
                None,
            );
            let AbstractProvenance::Known(allocation) = p.provenance() else {
                continue;
            };
            for (&loan, l) in state.loans() {
                if l.activity() != LoanActivity::Ended
                    && l.provenance() == AbstractProvenance::Known(allocation)
                {
                    context.add(
                        R::SameAllocationLoan {
                            case,
                            loan,
                            activity: l.activity(),
                        },
                        None,
                    );
                    if context.truncated {
                        return Some(context);
                    }
                }
            }
        }
        (!context.sites.is_empty()).then_some(context)
    }
}

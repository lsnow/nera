//! Opt-in comparison: infer finite predicate actions from actual VIR demands.
//! No inferred fact is installed in a ResourceState. Only the ordinary validator,
//! resolver and verifier can judge the proposed unit, including every fold.
use super::{VerificationPreview, verify_unit};
use crate::{
    ResolvedVirUnit, VirBasicBlock, VirBlockId as Block, VirBlockTarget, VirFunction,
    VirFunctionId, VirInstruction as I, VirInterfaceTransfer, VirLocation as Site,
    VirPredicateAction, VirPredicateActionKind as Action, VirPredicateBinding as Binding,
    VirPredicateId, VirTerminator as T, VirType, VirUnit, VirValueId, predicate_logic::LogicBudget,
};
use std::collections::{BTreeMap, BTreeSet};
mod demands;
mod placement;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Input,
    Explicit,
    Interface,
    Ambiguous,
    Foreign,
    Unsupported(Site),
    Binding(Site),
    Loan(Site),
    Call(Site),
    ControlFlow,
    Budget,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Access,
    Call,
    Move,
    Return,
    Join,
    LoopEntry,
    BackEdge,
}

/// The demand and insertion point differ: an unfold must precede its access,
/// and a sealed call needs the representation before setting up its reborrow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Insertion {
    pub action: u32,
    pub location: Site,
    pub consumer: Site,
    pub reason: Reason,
}

/// A proposal may still be **unproved**. Inspect `preview.is_checked()` and
/// the ordinary diagnostics. This is a raw-unit trial, not a source signature.
#[derive(Debug)]
#[must_use]
pub struct Trial {
    pub preview: VerificationPreview,
    pub insertions: Vec<Insertion>,
    /// Proposal work only. The fresh verification uses the original configuration.
    pub logic_steps: usize,
}

type Result<T> = std::result::Result<T, Error>;
fn charge(b: &mut LogicBudget, n: usize) -> Result<()> {
    b.charge(n).map_err(|_| Error::Budget)
}

/// Try one function with an explicit finite entry and corresponding exit.
/// The input need not be checked (missing actions normally prevent that), but
/// must have validated and resolved. Never fill in a partial explicit protocol.
/// Even on success the original preview and source authorization are unchanged.
pub fn verify(
    input: &VerificationPreview,
    function: VirFunctionId,
    budget: &mut LogicBudget,
) -> Result<Trial> {
    let start = budget.remaining();
    charge(budget, 1)?;
    let validated = input.validated_unit().ok_or(Error::Input)?;
    let unit = validated.as_unit();
    if !input.is_resolved() || !unit.specs.trust_entries().is_empty() {
        return Err(Error::Input);
    }
    if unit
        .specs
        .predicate_actions()
        .iter()
        .any(|a| a.location.function() == function)
    {
        return Err(Error::Explicit);
    }
    let resolved = validated.resolve().map_err(|_| Error::Input)?;
    let f = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Error::Input)?;
    let protocol = Protocol::resolve(unit, function)?;
    let declaration = &unit.specs.predicates()[protocol.predicate.get() as usize];
    let source = unit
        .source_map
        .source_span_for_origin(declaration.origin)
        .ok_or(Error::Input)?
        .source;
    if unit
        .source_map
        .source_span(Site::FunctionEntry { function })
        .is_none_or(|s| s.source != source)
    {
        return Err(Error::Foreign);
    }
    let needs = placement::plan(&resolved, f, protocol, budget)?;
    let mut actions = vec![];
    let mut insertions = vec![];
    for n in needs {
        charge(budget, 1)?;
        let id = u32::try_from(unit.specs.predicate_actions().len() + actions.len())
            .map_err(|_| Error::Budget)?;
        let origin = unit
            .source_map
            .origin_at(n.consumer)
            .ok_or(Error::Input)?
            .id;
        let holder = protocol.holder;
        let bindings = vec![n.binding];
        let kind = if n.open {
            Action::Unfold { holder, bindings }
        } else {
            Action::Fold { holder, bindings }
        };
        actions.push(VirPredicateAction {
            id,
            predicate: protocol.predicate,
            location: n.location,
            origin,
            kind,
            witnesses: Default::default(),
        });
        insertions.push(Insertion {
            action: id,
            location: n.location,
            consumer: n.consumer,
            reason: n.reason,
        });
    }
    charge(budget, 1)?;
    let mut proposed = unit.clone();
    proposed.specs.predicate_actions_mut().extend(actions);
    Ok(Trial {
        preview: verify_unit(proposed, input.config()),
        insertions,
        logic_steps: start - budget.remaining(),
    })
}

#[derive(Clone, Copy)]
struct Protocol {
    predicate: VirPredicateId,
    holder: u32,
    pointer: usize,
    permission: usize,
    returned: usize,
    owner_pointer: Option<usize>,
}
impl Protocol {
    fn resolve(unit: &VirUnit, function: VirFunctionId) -> Result<Self> {
        let mut pre = None;
        let mut post = None;
        for interface in unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == function)
        {
            let slot = if interface.ensures {
                &mut post
            } else {
                &mut pre
            };
            if slot.replace(interface).is_some() {
                return Err(Error::Ambiguous);
            }
        }
        let (Some(pre), Some(post)) = (pre, post) else {
            return Err(Error::Interface);
        };
        let ([(ptr, token)], [(out, restored)]) =
            (pre.bindings.as_slice(), post.bindings.as_slice())
        else {
            return Err(Error::Ambiguous);
        };
        let body = unit.specs.predicates()[pre.predicate.get() as usize]
            .representation
            .as_ref()
            .and_then(|b| b.as_finite())
            .ok_or(Error::Interface)?;
        if pre.predicate != post.predicate
            || pre.holder != post.holder
            || [pre, post].iter().any(|i| {
                i.fields.iter().any(|p| !p.is_empty()) || i.arguments != Default::default()
            })
            || !body.logic.parameters.is_empty()
            || body.logic.existentials.iter().any(|x| x.default.is_none())
        {
            return Err(Error::Interface);
        }
        let abi = &unit
            .runtime
            .abis
            .function(function)
            .ok_or(Error::Interface)?
            .signature;
        let input = abi
            .parameters()
            .iter()
            .find(|p| p.parameter_slots() == [*ptr, *token])
            .ok_or(Error::Interface)?;
        let scalar = |ty: &VirType| matches!(ty, VirType::U64 | VirType::Bool);
        if abi
            .physical()
            .parameters
            .iter()
            .filter(|ty| !scalar(ty))
            .count()
            != 2
        {
            return Err(Error::Ambiguous);
        }
        let owner_pointer = match input.interface().transfer {
            VirInterfaceTransfer::BorrowMutable
                if post.in_place
                    && ptr == out
                    && input.result_slots() == [*restored]
                    && abi.borrow_result_parameters().is_empty() =>
            {
                None
            }
            VirInterfaceTransfer::Move if !post.in_place => Some(*out as usize),
            _ => return Err(Error::Interface),
        };
        if abi
            .physical()
            .results
            .iter()
            .filter(|ty| !scalar(ty))
            .count()
            != 1 + usize::from(owner_pointer.is_some())
        {
            return Err(Error::Interface);
        }
        Ok(Self {
            predicate: pre.predicate,
            holder: pre.holder,
            pointer: *ptr as usize,
            permission: *token as usize,
            returned: *restored as usize,
            owner_pointer,
        })
    }
}

#[derive(Clone, Copy)]
struct Need {
    location: Site,
    consumer: Site,
    binding: Binding,
    open: bool,
    reason: Reason,
}
impl Need {
    fn before(
        function: VirFunctionId,
        block: Block,
        index: usize,
        binding: Binding,
        consumer: Site,
        reason: Reason,
    ) -> Self {
        let location = match index.checked_sub(1) {
            Some(i) => Site::Instruction {
                function,
                block,
                ordinal: i as u64,
            },
            None => Site::BlockEntry { function, block },
        };
        Self {
            location,
            consumer,
            binding,
            open: reason == Reason::Access,
            reason,
        }
    }
}

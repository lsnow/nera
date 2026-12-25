//! Branching constructors use local actions and closed factories. They are
//! not admissible in consumers that treat a package as a single path.
use super::*;
use crate::VirInstruction as I;
use crate::predicate_logic::LogicType;

pub(super) fn requested(unit: &VirUnit) -> bool {
    // A program with only standalone Base actions has no Compose or slots.
    let branching=unit.specs.predicates().iter().any(|p| {
        matches!(&p.representation, Some(crate::PredicateBody::Inductive(b)) if b.step.children.len() > 1)
    });
    branching
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| matches!(a.kind, Action::Compose { .. }))
        || unit
            .runtime
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.instructions)
            .any(|i| {
                matches!(
                    i.instruction,
                    I::PermissionAttachAt { .. } | I::PermissionDetachAt { .. }
                )
            })
}

pub(super) fn validate(unit: &VirUnit) -> Result<(), VirValidationError> {
    let invalid = || {
        program_error(VirValidationErrorKind::InvalidPredicate(
            crate::VirPredicateId::new(0),
        ))
    };
    let [predicate] = unit.specs.predicates() else {
        return Err(invalid());
    };
    let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
        return Err(invalid());
    };
    // A provider has a real factory as its anchor, not a synthetic caller.
    // Its exports below are individually checked and only a consumer may
    // call itself. Linked programs still need the complete rooted graph.
    let standalone = unit.runtime.functions.iter().any(|f| {
        f.id == unit.runtime.entry
            && (f.signature.results.len() == 2 || f.signature.results == [VirType::Permission])
            && crate::vir::inductive_interface::segment_factory(unit, f) == Some(predicate.id)
    });
    if !standalone && !super::super::inductive_local::rooted_calls(unit) {
        return Err(invalid());
    }
    if predicate.body.is_some()
        || !predicate.binders.is_empty()
        || unit.specs.predicate_interfaces().len() > 256
        || unit.specs.predicate_interfaces().iter().any(|i| {
            i.predicate != predicate.id
                || i.in_place
                || !super::inductive_interface::valid(unit, i, body)
        })
        || unit.specs.predicate_actions().is_empty()
        || !unit.specs.helpers.is_empty()
        || unit.specs.predicate_actions().len() > 4096
        || !body
            .parameters
            .iter()
            .all(|p| matches!(p.ty, LogicType::Address(_)))
    {
        return Err(invalid());
    }
    let positions = body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(&unit.memory),
            &mut Default::default(),
            false,
        )
        .map_err(|_| invalid())?;
    let root = positions[0].root as usize;
    let paired = unit.runtime.functions.iter().any(|f| {
        crate::vir::inductive_interface::pair_factory(unit, f) == Some(predicate.id)
            || crate::vir::inductive_interface::position_transfer(unit, f) == Some(predicate.id)
    });
    for function in &unit.runtime.functions {
        let interfaces = unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == function.id)
            .collect::<Vec<_>>();
        if !interfaces.is_empty() {
            if positions.len() < 2
                || function.id == unit.runtime.entry
                || !reader(unit, function, &interfaces)
            {
                return Err(invalid());
            }
            continue;
        }
        if crate::vir::inductive_interface::position_drain(unit, function).is_some()
            || crate::vir::inductive_interface::position_transfer(unit, function).is_some()
        {
            if !super::super::inductive_local::acyclic_between_invariants(unit, function) {
                return Err(invalid());
            }
            continue;
        }
        let [block] = function.blocks.as_slice() else {
            return Err(invalid());
        };
        let entry = !standalone && function.id == unit.runtime.entry;
        let pair = paired
            && crate::vir::inductive_interface::pair_factory(unit, function) == Some(predicate.id);
        if (!pair && !function.signature.parameters.is_empty())
            || !matches!(
                block.terminator.terminator,
                crate::VirTerminator::Return { .. }
            )
            || if entry {
                function.signature.results != [VirType::U64]
            } else {
                positions.len() < 2
                    || crate::vir::inductive_interface::segment_factory(unit, function)
                        != Some(predicate.id)
            }
        {
            return Err(invalid());
        }
        if !block.instructions.iter().all(|op| match op.instruction {
            I::Call { .. } => entry,
            I::LocalStorage { .. }
            | I::ObjectTransfer {
                source_mode: crate::VirObjectSourceMode::Move,
                ..
            } => pair || entry && paired,
            I::ResourceInitialize { .. } => pair,
            I::ResourceTake { .. } => entry && paired,
            I::PermissionAttachAt { field, .. } | I::PermissionDetachAt { field, .. } => {
                positions.iter().any(|p| p.child_field == field)
            }
            I::Allocate { .. }
            | I::PermissionMove { .. }
            | I::Constant { .. }
            | I::FieldAddress { .. }
            | I::Initialize { .. }
            | I::Write { .. }
            | I::Load { .. }
            | I::Store { .. }
            | I::RawAddress { .. }
            | I::Check { .. }
            | I::PointerCompare { .. }
            | I::Compare { .. }
            | I::WordAdd { .. }
            | I::ObjectDrop { .. }
            | I::Free { .. }
            | I::LoanBegin { .. }
            | I::LoanBeginChecked { .. }
            | I::LoanEnd { .. }
            | I::LoanEndAuthority { .. } => true,
            _ => false,
        }) {
            return Err(invalid());
        }
    }
    let owner = unit
        .source_map
        .source_span_for_origin(predicate.origin)
        .ok_or_else(invalid)?;
    for (index, a) in unit.specs.predicate_actions().iter().enumerate() {
        let bad = || program_error(VirValidationErrorKind::InvalidPredicateAction(a.id));
        if let Action::Inductive(r) = &a.kind {
            if positions.len() < 2
                || root != 0
                || a.id as usize != index
                || a.predicate != predicate.id
                || !r.position_base()
                || r.parameters.first().is_none_or(|v| v.get() != r.holder)
                || !super::inductive_action::valid(unit, a)
            {
                return Err(bad());
            }
            continue;
        }
        let Action::Compose {
            head,
            arguments,
            children,
            ..
        } = &a.kind
        else {
            return Err(bad());
        };
        let function = unit
            .runtime
            .functions
            .iter()
            .find(|f| f.id == a.location.function())
            .ok_or_else(bad)?;
        let block = &function.blocks[0];
        let boundary = match a.location {
            VirLocation::Instruction { ordinal, .. }
                if ordinal < block.instructions.len() as u64 =>
            {
                ordinal as usize + 1
            }
            _ => return Err(bad()),
        };
        let typed = arguments.iter().zip(&body.parameters).all(|(id, p)| {
            let LogicType::Address(access) = p.ty else {
                return false;
            };
            value_type(block, boundary, *id) == Some(VirType::Pointer { access })
        });
        if !typed
            || index != a.id as usize
            || a.location.function() != function.id
            || a.location.block() != Some(block.id)
            || a.predicate != predicate.id
            || a.witnesses != Default::default()
            || !origin_belongs_to_function(unit, function.id, a.origin)
            || unit
                .source_map
                .source_span_for_origin(a.origin)
                .is_none_or(|s| s.source != owner.source)
            || arguments.len() != body.parameters.len()
            || arguments[root] != head.pointer
            || children.len() != positions.len()
            || value_type(block, boundary, head.permission) != Some(VirType::Permission)
        {
            return Err(bad());
        }
    }
    Ok(())
}

// A body may observe a shared cursor, but may neither expose a child
// owner nor write, call, or transport a permission into another object.
fn reader(
    unit: &VirUnit,
    f: &crate::VirFunction,
    interfaces: &[&crate::VirPredicateInterface],
) -> bool {
    use super::super::inductive_local::{acyclic_between_invariants, unchanged_interface};
    if !unchanged_interface(unit, f, interfaces)
        || !acyclic_between_invariants(unit, f)
        || !matches!(f.signature.parameters.as_slice(),[VirType::Pointer{..},VirType::Permission,VirType::Pointer{..},VirType::Pointer{..},rest @ ..] if rest.iter().all(|t|*t==VirType::U64))
        || unit
            .specs
            .predicate_actions()
            .iter()
            .any(|a| a.location.function() == f.id)
        || !unit
            .specs
            .loop_invariants()
            .iter()
            .any(|i| i.function == f.id)
    {
        return false;
    }
    let mut loans = 0;
    for op in f.blocks.iter().flat_map(|b| &b.instructions) {
        match op.instruction {
            I::LoanBeginChecked { effect, .. }
                if effect.kind == crate::VirLoanKind::Shared && effect.parent.is_none() =>
            {
                loans += 1
            }
            I::RawAddress { .. }
            | I::PermissionMove { .. }
            | I::Constant { .. }
            | I::PointerCompare { .. }
            | I::Compare { .. }
            | I::WordAdd { .. }
            | I::Check { .. }
            | I::FieldAddress { .. }
            | I::Load { .. }
            | I::LoanEnd { .. } => {}
            _ => return false,
        }
    }
    loans == 1
}

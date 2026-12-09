//! Executable-profile admission, separate from constructor proof rules.
use crate::predicate_logic::inductive::InductiveSchema;

/// Local actions and explicit induction cuts, plus leaf calls returning one
/// unchanged owner package or its borrowed parameter. Admission never proves resources.
pub(super) fn admitted(unit: &crate::VirUnit) -> bool {
    use crate::{PredicateBody, VirInstruction as I, VirPredicateActionKind as A};
    let Some(entry) = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == unit.runtime.entry)
    else {
        return false;
    };
    if !entry.signature.parameters.is_empty()
        || entry.signature.results != [crate::VirType::U64]
        || unit.specs.predicate_actions().is_empty()
    {
        return false;
    }
    for function in &unit.runtime.functions {
        let Some(block) = function.blocks.iter().find(|b| b.id == function.entry) else {
            return false;
        };
        if !acyclic_between_invariants(unit, function) {
            return false;
        }
        let interfaces: Vec<_> = unit
            .specs
            .predicate_interfaces()
            .iter()
            .filter(|i| i.function == function.id)
            .collect();
        if function.id == entry.id {
            if !interfaces.is_empty() || !block.parameters.is_empty() {
                return false;
            }
        } else {
            if !unchanged_interface(unit, function, &interfaces) {
                return false;
            }
            // Only leaf callees actually used by the entry are admitted. This
            // excludes SCCs and unrelated declarations from the bounded profile.
            if !entry.blocks.iter().flat_map(|b| &b.instructions).any(|i|
                matches!(&i.instruction, I::Call { target, .. } if target.symbol == function.name)) {
                return false;
            }
        }
        // Active borrowed interfaces still have a straight-line body.
        if interfaces.iter().any(|i| i.in_place) && function.blocks.len() != 1 {
            return false;
        }
        if !function
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .all(|i| {
                match &i.instruction {
                    I::LoanBeginChecked { effect, .. } => {
                        return effect.parent.is_none();
                    }
                    I::LoanBegin { effect, .. } => {
                        return effect.kind == crate::VirLoanKind::Mutable
                            && effect.parent.is_none();
                    }
                    // Runtime assertions may check the observed next/prev values.
                    // Equality uses the existing pointer consumer; this admission
                    // grants neither field authority nor a static link relation.
                    I::PointerCompare { predicate, .. } => {
                        return matches!(
                            predicate,
                            crate::VirIntegerPredicate::Equal
                                | crate::VirIntegerPredicate::NotEqual
                        );
                    }
                    I::Call { target, .. } => {
                        return function.id == entry.id
                            && unit.runtime.functions.iter().any(|callee| {
                                callee.id != entry.id
                                    && callee.name == target.symbol
                                    && callee.signature == target.signature
                                    && callee.contract == target.contract
                            });
                    }
                    I::ObjectDrop { access, .. }
                    | I::ObjectTransfer { access, .. }
                    | I::ResourceStorageReset { access, .. } => {
                        return carrier_supported(&unit.memory, *access);
                    }
                    I::ResourceInitialize { access, .. } | I::ResourceTake { access, .. } => {
                        return owner_supported(&unit.memory, *access);
                    }
                    _ => {}
                }
                matches!(
                    i.instruction,
                    I::Constant { .. }
                        | I::WordAdd { .. }
                        | I::Compare { .. }
                        | I::Allocate { .. }
                        | I::LocalStorage { .. }
                        | I::Initialize { .. }
                        | I::Write { .. }
                        | I::Load { .. }
                        | I::Store { .. }
                        | I::FieldAddress { .. }
                        | I::RawAddress { .. }
                        | I::Free { .. }
                        | I::DropOwn { .. }
                        | I::PermissionMove { .. }
                        | I::Check { .. }
                        | I::LoanEnd { .. }
                        | I::LoanEndAuthority { .. }
                )
            })
        {
            return false;
        }
    }
    if !unit.specs.predicate_actions().iter().all(|a| {
        matches!(a.kind, A::Inductive(_))
            && unit.runtime.functions.iter().any(|f| {
                a.location.function() == f.id
                    && f.blocks.iter().any(|b| a.location.block() == Some(b.id))
            })
    }) {
        return false;
    }
    unit.specs.predicates().iter().all(|p| {
        !matches!(p.representation, Some(PredicateBody::Inductive(_)))
            || unit
                .specs
                .predicate_actions()
                .iter()
                .any(|a| a.predicate == p.id)
    })
}

/// Only explicit, independently validated invariant cuts may break cycles.
fn acyclic_between_invariants(unit: &crate::VirUnit, function: &crate::VirFunction) -> bool {
    use crate::VirTerminator;
    use std::collections::BTreeMap;
    let cuts: std::collections::BTreeSet<_> = unit
        .specs
        .loop_invariants()
        .iter()
        .filter(|i| {
            i.function == function.id
                && !matches!(
                    unit.specs.clause(i.clause).map(|c| &c.origin),
                    Some(crate::VirSpecClauseOrigin::InferredLoop { .. })
                )
        })
        .filter_map(|i| i.boundary.as_ref())
        .flat_map(|b| {
            b.back_edges
                .iter()
                .filter_map(|e| e.target.map(|t| (e.source, t)))
        })
        .collect();
    let mut incoming: BTreeMap<_, usize> = function.blocks.iter().map(|b| (b.id, 0)).collect();
    let mut edges = BTreeMap::new();
    for block in &function.blocks {
        let targets = match &block.terminator.terminator {
            VirTerminator::Return { .. } => vec![],
            VirTerminator::Jump { target } => vec![target.block],
            VirTerminator::Branch {
                then_target,
                else_target,
                ..
            } => vec![then_target.block, else_target.block],
        };
        let targets: Vec<_> = targets
            .into_iter()
            .filter(|target| !cuts.contains(&(block.id, *target)))
            .collect();
        for target in &targets {
            let Some(count) = incoming.get_mut(target) else {
                return false;
            };
            *count += 1;
        }
        edges.insert(block.id, targets);
    }
    let mut ready: Vec<_> = incoming
        .iter()
        .filter_map(|(id, n)| (*n == 0).then_some(*id))
        .collect();
    let mut visited = 0;
    while let Some(id) = ready.pop() {
        visited += 1;
        for target in &edges[&id] {
            let n = incoming.get_mut(target).unwrap();
            *n -= 1;
            if *n == 0 {
                ready.push(*target);
            }
        }
    }
    visited == function.blocks.len()
}

fn unchanged_interface(
    unit: &crate::VirUnit,
    function: &crate::VirFunction,
    interfaces: &[&crate::VirPredicateInterface],
) -> bool {
    use crate::predicate_logic::WitnessInput;
    use crate::{PredicateBody, VirType};
    if interfaces.len() != 2
        || function
            .signature
            .parameters
            .iter()
            .filter(|t| **t == VirType::Permission)
            .count()
            != 1
    {
        return false;
    }
    let Some(pre) = interfaces.iter().find(|i| !i.ensures) else {
        return false;
    };
    let Some(post) = interfaces.iter().find(|i| i.ensures) else {
        return false;
    };
    let Some(PredicateBody::Inductive(body)) = unit
        .specs
        .predicates()
        .get(pre.predicate.get() as usize)
        .and_then(|p| p.representation.as_ref())
    else {
        return false;
    };
    let Some(abi) = unit.runtime.abis.function(function.id) else {
        return false;
    };
    let result_shape = if post.in_place {
        matches!(
            function.signature.results.as_slice(),
            [VirType::U64, VirType::Permission]
        ) && pre
            .bindings
            .first()
            .is_some_and(|(pointer, _)| post.bindings == [(*pointer, 1)])
            && post.arguments == pre.arguments
    } else {
        matches!(
            function.signature.results.as_slice(),
            [VirType::Pointer { .. }, VirType::Permission]
        )
    };
    result_shape && pre.predicate == post.predicate
        && crate::vir::inductive_interface::valid_bindings(&unit.memory, &abi.signature, pre, body)
        && crate::vir::inductive_interface::valid_bindings(&unit.memory, &abi.signature, post, body)
        && pre.arguments.inputs.iter().zip(&post.arguments.inputs).all(|((ty, before), (other, after))|
            ty == other && (*before == *after || matches!((before, after),
                (WitnessInput::Scalar(slot), WitnessInput::Result(0)) if *slot == pre.bindings[0].0)))
}

// Admission describes physical carriers only. Package identity, whole-tree
// responsibility and actual payload availability are rechecked by resources.
fn owner_supported(memory: &crate::VirMemorySchema, access: crate::VirMemoryAccess) -> bool {
    use crate::{VirMemoryTypeKind as K, VirPointerKind};
    let Some(ty) = memory
        .types
        .get(access.ty.index())
        .filter(|ty| ty.layout == access.layout)
    else {
        return false;
    };
    let K::Pointer {
        kind: VirPointerKind::Own,
        pointee,
        ..
    } = ty.kind
    else {
        return false;
    };
    memory.types.get(pointee.index()).is_some_and(|node| {
        crate::vir::inductive_schema::Schema(memory)
            .node_supported(crate::VirMemoryAccess::new(node.id, node.layout))
    })
}

fn carrier_supported(memory: &crate::VirMemorySchema, access: crate::VirMemoryAccess) -> bool {
    if crate::vir::inductive_schema::Schema(memory).node_supported(access) {
        return true;
    }
    memory.object_shape(access).is_ok_and(|shape| {
        shape.variants().is_empty()
            && shape
                .resource_leaves()
                .iter()
                .any(|leaf| leaf.kind() == crate::VirPointerKind::Own)
            && shape.resource_leaves().iter().all(|leaf| {
                leaf.kind() == crate::VirPointerKind::Raw || owner_supported(memory, leaf.access())
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn carrier_admission_rechecks_nominal_owner_kind_and_nonrecursive_pointee() {
        let output = crate::analyze(&crate::SourceFile::from_text(
            "carrier.nera",
            include_str!("../../../../spec/cases/verify/inductive-owner-carrier.nera"),
        ));
        let unit = output.vir().unwrap().as_unit();
        assert!(admitted(unit));
        let owner = unit.runtime.functions[0].blocks[0]
            .instructions
            .iter()
            .find_map(|i| {
                if let crate::VirInstruction::ResourceInitialize { access, .. } = i.instruction {
                    Some(access)
                } else {
                    None
                }
            })
            .unwrap();
        let carrier = unit
            .memory
            .types
            .iter()
            .find(|t| {
                matches!(&t.kind,
            crate::VirMemoryTypeKind::Struct { fields } if fields.len() == 1
                && unit.memory.field(fields[0]).is_some_and(|f| f.ty == owner.ty))
            })
            .unwrap()
            .id;
        for kind in [crate::VirPointerKind::Raw, crate::VirPointerKind::Reference] {
            let mut changed = unit.clone();
            let crate::VirMemoryTypeKind::Pointer { kind: old, .. } =
                &mut changed.memory.types[owner.ty.index()].kind
            else {
                panic!()
            };
            *old = kind;
            assert!(!owner_supported(&changed.memory, owner));
            assert!(!admitted(&changed));
        }
        let mut changed = unit.clone();
        let crate::VirMemoryTypeKind::Pointer { pointee, .. } =
            &mut changed.memory.types[owner.ty.index()].kind
        else {
            panic!()
        };
        *pointee = carrier;
        assert!(!owner_supported(&changed.memory, owner));
        assert!(!admitted(&changed));
        assert!(!owner_supported(
            &unit.memory,
            crate::VirMemoryAccess::new(owner.ty, crate::VirLayoutId::new(u32::MAX))
        ));
    }
}

//! A private self-induction is not an exported owner protocol. A keyed
//! extraction has its own package boundary. Graph tests precede verification;
//! the frozen SCC audit and the concrete cleanup check must follow it.
use crate::verifier::summary::{FunctionSummary, Knowledge};
use crate::vir::inductive_interface::{
    consumes_segment, extraction_candidate, segment_computation,
};
use crate::{
    AbstractAllocationId, FunctionVerification, HirFunctionId, HirProgram, HirVisibility,
    LivenessState, OwnershipState, ResolvedVirUnit, VirFunction, VirFunctionId, VirInstruction,
};
use std::collections::BTreeSet;

pub(super) fn private_component(
    program: &ResolvedVirUnit<'_>,
    hir: Option<&HirProgram>,
    members: &[VirFunctionId],
) -> bool {
    let (Some(hir), [id]) = (hir, members) else {
        return false;
    };
    let unit = program.as_unit();
    let runtime = program.runtime();
    let Some(root) = runtime.functions.iter().find(|f| f.id == runtime.entry) else {
        return false;
    };
    let get = |id: VirFunctionId| hir.function_by_id(HirFunctionId::new(id.get()));
    let Some(host) = get(root.id) else {
        return false;
    };
    let word = |ty| {
        matches!(
            hir.type_kind(ty),
            Some(crate::HirTypeKind::Integer(crate::HirIntegerType::U64))
        )
    };
    if host.visibility != HirVisibility::Public
        || !segment_computation(unit, root)
        || !matches!(host.signature.parameters.as_slice(),[arg] if word(*arg))
        || !word(host.signature.return_type)
    {
        return false;
    }
    // Restrict the exception to a single implementation module. No public
    // recursion, cross-module owner relay or second recursive SCC.
    runtime.functions.iter().all(|f| {
        if f.id == root.id {
            return true;
        }
        get(f.id).is_some_and(|h| h.visibility == HirVisibility::Private && h.module == host.module)
            && if f.id == *id {
                extraction_candidate(unit, f)
            } else {
                consumes_segment(unit, f.id)
            }
    })
}

/// The only additional SCC is one self-recursive public extraction over
/// the same opaque type as the constructor and consuming tail loop. Never
/// admit an arbitrary public function on the strength of its signature.
pub(super) fn keyed_component(
    program: &ResolvedVirUnit<'_>,
    hir: Option<&HirProgram>,
    members: &[VirFunctionId],
) -> bool {
    use crate::vir::inductive_interface::{keyed_predicate, segment_factory};
    let (Some(hir), [id]) = (hir, members) else {
        return false;
    };
    let unit = program.as_unit();
    let Some(take) = unit.runtime.functions.iter().find(|f| f.id == *id) else {
        return false;
    };
    let Some(predicate) = keyed_predicate(unit, take) else {
        return false;
    };
    let get = |id: VirFunctionId| hir.function_by_id(HirFunctionId::new(id.get()));
    let Some(host) = get(*id) else { return false };
    extraction_candidate(unit, take)
        && unit.runtime.functions.iter().all(|f| {
            get(f.id)
                .is_some_and(|h| h.module == host.module && h.visibility == HirVisibility::Public)
                && (f.id == *id
                    || segment_factory(unit, f) == Some(predicate)
                    || crate::vir::inductive_interface::insertion_predicate(unit, f)
                        == Some(predicate)
                    || crate::vir::inductive_interface::segment_reader(unit, f.id, predicate)
                    || consumes_segment(unit, f.id))
        })
}

// Accept only one recursive consumer with independently checked factories
// and readers of the same definition. This is not an SCC authorization.
pub(super) fn branching_component(
    program: &ResolvedVirUnit<'_>,
    hir: Option<&HirProgram>,
    members: &[VirFunctionId],
) -> bool {
    use crate::vir::inductive_interface::{position_drain, segment_factory, segment_reader};
    let (Some(hir), [id]) = (hir, members) else {
        return false;
    };
    let unit = program.as_unit();
    let functions = program.runtime().functions;
    let Some(drain) = functions.iter().find(|f| f.id == *id) else {
        return false;
    };
    let Some(predicate) = position_drain(unit, drain) else {
        return false;
    };
    let Some(decl) = hir.predicate(crate::HirPredicateId::new(predicate.get())) else {
        return false;
    };
    functions.iter().all(|f| {
        hir.function_by_id(HirFunctionId::new(f.id.get()))
            .is_some_and(|h| h.visibility == HirVisibility::Public && h.module == decl.module)
            && (f.id == *id
                || segment_factory(unit, f) == Some(predicate)
                || crate::vir::inductive_interface::position_transfer(unit, f) == Some(predicate)
                || segment_reader(unit, f.id, predicate))
    })
}

pub(super) fn discharged(f: &VirFunction, verified: &FunctionVerification) -> bool {
    audit(
        f,
        verified.summary(),
        verified.cfg().returns().iter().map(|r| r.state()),
    )
}

fn audit<'a>(
    f: &VirFunction,
    s: &FunctionSummary,
    mut returns: impl ExactSizeIterator<Item = &'a crate::ResourceState>,
) -> bool {
    if !s.input_resources.is_empty()
        || returns.len() == 0
        || !matches!(&s.effects.may_read,Knowledge::Known(v) if v.is_empty())
        || !matches!(&s.effects.may_write,Knowledge::Known(v) if v.is_empty())
        || !matches!(&s.effects.may_free,Knowledge::Known(v) if v.is_empty())
    {
        return false;
    }
    // External effects are empty only after all local effects and resources
    // have been accounted for. Do not accept a missing or duplicate world.
    let Knowledge::Known(alts) = &s.normal_returns else {
        return false;
    };
    let mut evidence = BTreeSet::new();
    for alt in alts {
        if alt.worlds.is_empty() {
            return false;
        }
        for w in &alt.worlds {
            if w.effects != s.effects
                || !w.resources.is_empty()
                || !evidence.insert(w.return_evidence)
            {
                return false;
            }
        }
    }
    if evidence.into_iter().ne(0..returns.len()) {
        return false;
    }
    // Reconstruct the exact set of private heap identities from instructions,
    // not from whatever happens to remain visible in the last exit world.
    let mut expected = BTreeSet::new();
    for block in &f.blocks {
        for op in &block.instructions {
            if let VirInstruction::Allocate { pointer_result, .. } = &op.instruction
                && (block.id != f.entry
                    || !expected
                        .insert(AbstractAllocationId::vir_allocation_site(pointer_result.id)))
            {
                return false;
            }
        }
    }
    !expected.is_empty()
        && returns.all(|state| {
            state.local_responsibilities_empty()
                && state.allocations().keys().eq(&expected)
                && state.allocations().values().all(|a| {
                    a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
                })
        })
}

#[test]
fn enclosed_scope_requires_every_hidden_allocation_and_a_bijection_of_exits() {
    use crate::{
        SourceFile,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let source = include_str!("../../../spec/cases/modules/intrusive/enclosed.nera");
    let db = SourceDatabase::new(vec![SourceInput::new(
        "enclosed",
        SourceFile::from_text("enclosed.nera", source),
    )])
    .unwrap();
    let p = CompilerSession::new(db, Default::default())
        .unwrap()
        .verify_provider("enclosed")
        .unwrap();
    let unit = p.analysis.frontend().vir().unwrap().as_unit();
    let host = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == unit.runtime.entry)
        .unwrap();
    let body = &p.report.functions()[&host.id];
    let summary = body.summary();
    let [first, second] = body.cfg().returns() else {
        panic!()
    };
    let check = |s: &FunctionSummary, state: &crate::ResourceState| {
        audit(host, s, [first.state(), state].into_iter())
    };
    let good = second.state();
    assert!(check(summary, good));
    assert!(!check(summary, &crate::ResourceState::new()));
    for id in good.allocations().keys() {
        let mut live = good.clone();
        live.allocation_mut(*id)
            .unwrap()
            .set_liveness(LivenessState::Live);
        assert!(!check(summary, &live));
        let mut owned = good.clone();
        owned
            .allocation_mut(*id)
            .unwrap()
            .set_ownership(OwnershipState::Owned);
        assert!(!check(summary, &owned));
    }
    for case in 0..3 {
        let mut bad = summary.clone();
        let Knowledge::Known(alts) = &mut bad.normal_returns else {
            panic!()
        };
        let mut worlds = alts.iter_mut().flat_map(|a| &mut a.worlds);
        let first = worlds.next().unwrap().return_evidence;
        let last = worlds.next().unwrap();
        match case {
            0 => last.return_evidence = first,
            1 => last.return_evidence = 2,
            _ => last.effects.may_free = Knowledge::Unknown,
        }
        assert!(!check(&bad, good));
    }
}

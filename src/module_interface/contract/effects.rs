//! Local observations, separate from the declared bounds. These come from
//! one closed verification and cannot authorize an independent call.
use super::*;
use crate::verifier::summary::{
    Knowledge, ResourceName, SummaryEffects, SummaryFootprint, SummaryRange, SummaryState,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum EffectTarget {
    /// Conservatively covers the entire logical input, not a private offset.
    Parameter(u32),
    /// Caller-provided storage for an indirect aggregate result, indexed by
    /// logical result. Not a source argument or a fresh allocation.
    ResultBuffer(u32),
    /// Some fresh storage. Not an allocation identity or a freshness proof.
    Fresh,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedEffects {
    pub may_read: BTreeSet<EffectTarget>,
    pub may_write: BTreeSet<EffectTarget>,
    pub may_free: BTreeSet<EffectTarget>,
}

impl crate::verification::VerificationPreview {
    /// Project the verifier's externally visible effects for every export.
    /// No source `frees` declaration exists: absence of a writes clause or
    /// a moved owner never establishes a no-free guarantee. Reject incomplete
    /// information instead of returning a partial module or empty effects.
    pub fn observed_module_effects(
        &self,
        analysis: &SourceAnalysis,
        path: &str,
    ) -> Result<BTreeMap<Key, ObservedEffects>> {
        self.checked_evidence_identity(analysis)
            .ok_or(invalid("missing matching local evidence"))?;
        let summary = analysis.public_module_summary(path)?;
        Ok(module_effects(analysis, &summary, self.verification().unwrap().functions())?.0)
    }
}

/// Universal normal-exit facts, not inferred from the may-effect union.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealedExit {
    FreshOwner,
    /// Every normal world releases input zero and returns a distinct whole owner.
    ReplacedInput,
    ReleasedInput,
    LiveInput,
    InputView,
}
type Effects = (BTreeMap<Key, ObservedEffects>, BTreeMap<Key, SealedExit>);

fn sealed_exit(body: &crate::verifier::summary::FunctionSummary) -> Option<SealedExit> {
    use crate::LivenessState::{Dead, Live};
    use crate::verifier::summary::{SummaryAuthority as A, SummaryValue as V};
    let Knowledge::Known(alternatives) = &body.normal_returns else {
        return None;
    };
    let input = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let mut exit = None;
    for w in alternatives.iter().flat_map(|a| &a.worlds) {
        let state = |id: &ResourceName| {
            w.resources
                .iter()
                .find(|r| &r.name == id)
                .map(|r| r.liveness)
        };
        let fact = match w.values.first().map(|v| &v.value) {
            Some(V::Pointer(p)) => {
                let Knowledge::Known(id) = &p.resource else {
                    return None;
                };
                if state(id) != Some(Live) {
                    return None;
                }
                let permission = w.values.iter().find_map(|v| match &v.value {
                    V::Permission(q) if q.resource == p.resource => Some(q),
                    _ => None,
                })?;
                match (&permission.authority, id) {
                    (A::Owner, ResourceName::Fresh(_)) if state(&input) == Some(Dead) => {
                        use crate::verifier::summary::SummaryRange;
                        use crate::{
                            AccessPermission, FreeCapability, OwnershipState,
                            PermissionAvailability,
                        };
                        let old = w.resources.iter().find(|r| r.name == input)?;
                        let fresh = w.resources.iter().find(|r| &r.name == id)?;
                        if w.effects.may_free != Knowledge::Known(vec![input.clone()])
                            || old.ownership != OwnershipState::Unowned
                            || fresh.ownership != OwnershipState::Owned
                            || p.offset.upper() != 0
                            || permission.availability != PermissionAvailability::Available
                            || permission.access != AccessPermission::Write
                            || permission.free != FreeCapability::Yes
                            || !matches!(permission.range, SummaryRange::Exact(r) if r.start()==0 && r.end()==fresh.size)
                        {
                            return None;
                        }
                        SealedExit::ReplacedInput
                    }
                    (A::Owner, ResourceName::Fresh(_)) => SealedExit::FreshOwner,
                    (A::InputLoan(_), i) if i == &input => SealedExit::InputView,
                    _ => return None,
                }
            }
            _ if state(&input) == Some(Dead)
                && w.effects.may_free == Knowledge::Known(vec![input.clone()]) =>
            {
                SealedExit::ReleasedInput
            }
            _ if state(&input) == Some(Live) => SealedExit::LiveInput,
            _ => return None,
        };
        if exit.replace(fact).is_some_and(|prior| prior != fact) {
            return None;
        }
    }
    exit
}

pub(crate) fn module_effects(
    analysis: &SourceAnalysis,
    summary: &PublicModuleSummary,
    functions: &BTreeMap<crate::VirFunctionId, crate::FunctionVerification>,
) -> Result<Effects> {
    let mut exits = BTreeMap::new();
    let projector = Projector::new(analysis, summary.profile().version)?;
    let runtime = &analysis.frontend().vir().unwrap().as_unit().runtime;
    let mut result = BTreeMap::new();
    for f in projector.hir.functions() {
        let owner = projector.hir.module(f.module).unwrap();
        if module_identity(owner) != summary.module().identity
            || !projector.is_public_function(owner, f)?
        {
            continue;
        }
        let key = projector.declaration_identity(owner, &f.name);
        let id = crate::VirFunctionId::new(f.id.get());
        let abi = &runtime
            .abis
            .function(id)
            .ok_or(invalid("missing effect ABI"))?
            .signature;
        let body = functions
            .get(&id)
            .ok_or(invalid("missing effect summary"))?
            .summary();
        if body.state != SummaryState::Closed
            || !body.audit_complete
            || !body.link_requirements.is_empty()
        {
            return Err(invalid("effects require a complete unspecialized summary"));
        }
        // The physical ABI names only the head. Publishing that footprint
        // alone would silently omit the recursive release obligation.
        if body.inductive.as_ref().is_some_and(|p| p.consumes_segment) {
            return Err(invalid(
                "recursive segment effects require a package interface",
            ));
        }
        if let Some(fact) = sealed_exit(body) {
            exits.insert(key.clone(), fact);
        }
        result.insert(
            key,
            project(&body.effects, abi.parameters(), abi.results())?,
        );
    }
    if result.keys().ne(summary.contracts().functions.keys()) {
        return Err(invalid("incomplete effect projection"));
    }
    Ok((result, exits))
}

fn project(
    effects: &SummaryEffects,
    parameters: &[crate::VirAbiBinding],
    results: &[crate::VirAbiBinding],
) -> Result<ObservedEffects> {
    let target = |resource: &ResourceName| match resource {
        ResourceName::Fresh(_) => Ok(EffectTarget::Fresh),
        ResourceName::Input {
            parameter,
            payload_offsets,
        } if payload_offsets.is_empty() => {
            let slot =
                u32::try_from(*parameter).map_err(|_| invalid("invalid effect parameter"))?;
            if let Some(i) = parameters
                .iter()
                .position(|p| p.parameter_slots().contains(&slot))
            {
                return Ok(EffectTarget::Parameter(i as u32));
            }
            // The validated ABI appends (pointer, permission) input pairs
            // for indirect returns. Only the pointer names the buffer.
            let i = results
                .iter()
                .position(|r| {
                    matches!(r.value(), crate::VirAbiValue::IndirectAggregate { .. })
                        && matches!(r.parameter_slots(), [ptr, _] if *ptr == slot)
                })
                .ok_or(invalid("unbound effect parameter"))?;
            Ok(EffectTarget::ResultBuffer(i as u32))
        }
        _ => Err(invalid("unsupported nested effect")),
    };
    let footprints = |list: &Knowledge<Vec<SummaryFootprint>>| {
        let Knowledge::Known(items) = list else {
            return Err(invalid("unknown footprint"));
        };
        items
            .iter()
            .map(|item| {
                if item.range == SummaryRange::Unknown {
                    return Err(invalid("unknown footprint range"));
                }
                target(&item.resource)
            })
            .collect::<Result<_>>()
    };
    let Knowledge::Known(frees) = &effects.may_free else {
        return Err(invalid("unknown release effect"));
    };
    Ok(ObservedEffects {
        may_read: footprints(&effects.may_read)?,
        may_write: footprints(&effects.may_write)?,
        may_free: frees
            .iter()
            .map(|r| match target(r)? {
                EffectTarget::ResultBuffer(_) => {
                    Err(invalid("cannot release an indirect result buffer"))
                }
                t => Ok(t),
            })
            .collect::<Result<_>>()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn replacement_needs_the_release_and_the_whole_fresh_permission_in_every_world() {
        use crate::verifier::summary::{ReturnWorld, SummaryRange, SummaryValue};
        use crate::{
            SourceFile,
            session::CompilerSession,
            source::{SourceDatabase, SourceInput},
        };
        let input = |name: &str, s: &str| {
            SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), s))
        };
        let db = SourceDatabase::new(vec![
            input(
                "bump",
                include_str!("../../../spec/cases/modules/bump/bump.nera"),
            ),
            input(
                "app",
                include_str!("../../../spec/cases/modules/bump/app.nera"),
            ),
        ])
        .unwrap();
        let v = CompilerSession::modules(db, Default::default(), "app::main")
            .unwrap()
            .verify("app")
            .unwrap();
        let id = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.name == "bump::grow")
            .unwrap()
            .id;
        let summary = v.verification().unwrap().functions()[&id].summary();
        assert_eq!(sealed_exit(summary), Some(SealedExit::ReplacedInput));
        let reject = |change: fn(&mut ReturnWorld)| {
            let mut changed = summary.clone();
            let Knowledge::Known(alts) = &mut changed.normal_returns else {
                panic!()
            };
            let worlds = &mut alts[0].worlds;
            let mut other = worlds[0].clone();
            change(&mut other);
            worlds.push(other);
            assert_eq!(sealed_exit(&changed), None);
        };
        reject(|w| w.effects.may_free = Knowledge::Unknown);
        reject(|w| {
            w.resources
                .iter_mut()
                .find(|r| matches!(r.name, ResourceName::Input { .. }))
                .unwrap()
                .liveness = crate::LivenessState::Live
        });
        reject(|w| {
            let q = w
                .values
                .iter_mut()
                .find_map(|v| match &mut v.value {
                    SummaryValue::Permission(q) => Some(q),
                    _ => None,
                })
                .unwrap();
            q.range = SummaryRange::Exact(crate::ByteRange::new(0, 8).unwrap());
        });
    }
    #[test]
    fn indirect_result_effects_require_the_exact_abi_pointer_slot() {
        let source = crate::SourceFile::from_text(
            "out.nera",
            "fn main()->u64 {let t=triple(1);return t.x;} struct Triple {x:u64,y:u64,z:u64,} fn triple(n:u64)->Triple {return Triple{x:n,y:n,z:n};}",
        );
        let v = crate::verification::verify_source(&source, Default::default());
        assert!(v.is_checked());
        let runtime = &v.validated_unit().unwrap().as_unit().runtime;
        let f = &runtime.functions[1];
        let abi = &runtime.abis.function(f.id).unwrap().signature;
        let [pointer, permission] = abi.results()[0].parameter_slots() else {
            panic!()
        };
        let effects = &v.verification().unwrap().functions()[&f.id]
            .summary()
            .effects;
        let observed = project(effects, abi.parameters(), abi.results()).unwrap();
        assert_eq!(observed.may_write, [EffectTarget::ResultBuffer(0)].into());
        assert!(project(effects, abi.parameters(), &[]).is_err());
        let input = |slot: u32| ResourceName::Input {
            parameter: slot as usize,
            payload_offsets: vec![],
        };
        let mut bad = effects.clone();
        bad.may_free = Knowledge::Known(vec![input(*pointer)]);
        assert_eq!(
            project(&bad, abi.parameters(), abi.results()),
            Err(invalid("cannot release an indirect result buffer"))
        );
        let mut bad = effects.clone();
        let Knowledge::Known(writes) = &mut bad.may_write else {
            panic!()
        };
        writes[0].resource = input(*permission);
        assert_eq!(
            project(&bad, abi.parameters(), abi.results()),
            Err(invalid("unbound effect parameter"))
        );
    }

    #[test]
    fn absent_or_unbound_effects_are_not_empty() {
        let empty = SummaryEffects {
            may_read: Knowledge::Known(vec![]),
            may_write: Knowledge::Known(vec![]),
            may_free: Knowledge::Known(vec![]),
        };
        assert!(project(&empty, &[], &[]).unwrap().may_free.is_empty());
        for effects in [
            SummaryEffects {
                may_free: Knowledge::Unknown,
                ..empty.clone()
            },
            SummaryEffects {
                may_read: Knowledge::Unknown,
                ..empty.clone()
            },
            SummaryEffects {
                may_write: Knowledge::Unknown,
                ..empty.clone()
            },
            SummaryEffects {
                may_free: Knowledge::Known(vec![ResourceName::Input {
                    parameter: 0,
                    payload_offsets: vec![],
                }]),
                ..empty.clone()
            },
            SummaryEffects {
                may_free: Knowledge::Known(vec![ResourceName::Input {
                    parameter: 0,
                    payload_offsets: vec![8],
                }]),
                ..empty
            },
        ] {
            assert!(project(&effects, &[], &[]).is_err());
        }
    }
}

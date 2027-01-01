//! Local observations, separate from the declared bounds. These come from
//! one closed verification and cannot authorize an independent call.
use super::*;
mod data;
mod package;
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
        Ok(module_effects(
            analysis,
            &summary,
            self.verification().unwrap().functions(),
            &mut Default::default(),
        )?
        .0)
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
    /// Input zero returns its whole initialized transparent Copy storage.
    InitializedInput,
    /// Live receiver plus an initialized, separately returned Copy buffer.
    InitializedResult,
    InputView,
    /// Complete by-value package transitions; never a claim about just the ABI buffer.
    PackageCreated,
    PackageReturned,
    PackageSplit,
    PackageMerged,
    PackageReleased,
    SegmentCreated,
    /// Conditional linear result: Miss(original) or Hit(remainder, member).
    /// Physically, equality with the input address restores the input;
    /// otherwise the selected member carries the remainder until unpacked.
    SegmentExtracted,
    /// The second input is an independent member, not another segment.
    SegmentInserted,
    SegmentReturned,
    SegmentReleased,
    /// One nonempty opaque root with its complete branching package.
    TreeCreated,
    /// Two disjoint complete roots in distinct owner fields of one result.
    TreePairCreated,
    /// The same two input roots, with a checked conditional transfer between them.
    TreeTransferred,
    TreeReturned,
    TreeReleased,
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
    budget: &mut crate::predicate_logic::LogicBudget,
) -> Result<Effects> {
    let mut exits = BTreeMap::new();
    let projector = Projector::new(analysis, summary.profile().version)?;
    let unit = analysis.frontend().vir().unwrap();
    let runtime = &unit.as_unit().runtime;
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
        let verified = functions
            .get(&id)
            .ok_or(invalid("missing effect summary"))?;
        let body = verified.summary();
        if body.state != SummaryState::Closed
            || !body.audit_complete
            || !body.link_requirements.is_empty()
        {
            return Err(invalid("effects require a complete unspecialized summary"));
        }
        let equation = projector.hir.specs().deliveries.get(&f.id);
        if equation.is_some()
            && (!summary.contracts().trees.is_empty() || !summary.contracts().segments.is_empty())
        {
            return Err(invalid("unexpected delivery on a recursive interface"));
        }
        if !summary.contracts().trees.is_empty() {
            use crate::verifier::summary::TreeExit;
            let (exit, members) = match body.tree_exit() {
                Some(TreeExit::Created) => (SealedExit::TreeCreated, BTreeMap::new()),
                Some(TreeExit::PairCreated) => (SealedExit::TreePairCreated, BTreeMap::new()),
                Some(TreeExit::Transferred) => {
                    let function = runtime
                        .functions
                        .iter()
                        .find(|g| g.id == id)
                        .ok_or(invalid("missing position transfer"))?;
                    let checked = crate::verifier::summary::transition::positions_abi(
                        verified, function, abi, budget,
                    )
                    .ok_or(invalid("incomplete position delivery"))?;
                    // Preserve V4's single directed handoff, but only *after*
                    // checking every private substitution and the result ABI.
                    let [movement] = checked.movements.as_slice() else {
                        return Err(invalid("incompatible position delivery"));
                    };
                    if (movement.from, movement.to) != (0, 1)
                        || checked
                            .roots
                            .iter()
                            .any(|order| order.changes().next().is_some())
                    {
                        return Err(invalid("incompatible position delivery"));
                    }
                    let parameter = abi.parameters()[movement.from].parameter_slots()[0] as usize;
                    (
                        SealedExit::TreeTransferred,
                        BTreeMap::from([(
                            ResourceName::InductiveChild { parameter },
                            movement.from as u32,
                        )]),
                    )
                }
                Some(role) => (
                    if role == TreeExit::Returned {
                        SealedExit::TreeReturned
                    } else {
                        SealedExit::TreeReleased
                    },
                    BTreeMap::from([(ResourceName::InductiveChild { parameter: 0 }, 0)]),
                ),
                None => return Err(invalid("incomplete branching exit or effects")),
            };
            let effects =
                project_with_members(&body.effects, abi.parameters(), abi.results(), &members)?;
            exits.insert(key.clone(), exit);
            result.insert(key, effects);
            continue;
        }
        if !summary.contracts().segments.is_empty() {
            // Only the sealed, all-descendants disposition permits folding
            // child effects into the owner's logical footprint.
            use crate::verifier::summary::SegmentExit;
            let (exit, members) = match body.segment_exit() {
                Some(SegmentExit::Created) => (SealedExit::SegmentCreated, BTreeMap::new()),
                Some(SegmentExit::Inserted) => (
                    SealedExit::SegmentInserted,
                    BTreeMap::from([(ResourceName::InductiveChild { parameter: 0 }, 0)]),
                ),
                Some(role @ (SegmentExit::Released | SegmentExit::Returned)) => (
                    if role == SegmentExit::Released {
                        SealedExit::SegmentReleased
                    } else {
                        SealedExit::SegmentReturned
                    },
                    BTreeMap::from([(ResourceName::InductiveChild { parameter: 0 }, 0)]),
                ),
                None if crate::verifier::summary::authorized_extraction(body)
                    && body.extraction.as_ref().is_some_and(|proof| {
                        let unit = analysis.frontend().vir().unwrap().as_unit();
                        runtime
                            .functions
                            .iter()
                            .find(|g| g.id == id)
                            .is_some_and(|g| {
                                crate::vir::inductive_interface::keyed_predicate(unit, g)
                                    == Some(proof.predicate)
                            })
                    }) =>
                {
                    (
                        SealedExit::SegmentExtracted,
                        BTreeMap::from([(ResourceName::InductiveChild { parameter: 0 }, 0)]),
                    )
                }
                None => return Err(invalid("incomplete segment exit or effects")),
            };
            if exit == SealedExit::SegmentReleased {
                crate::verifier::summary::retirement_returns(body, unit, id, verified.cfg())
                    .ok_or(invalid("incomplete retirement return coverage"))?;
            }
            if matches!(
                exit,
                SealedExit::SegmentExtracted | SealedExit::SegmentInserted
            ) {
                crate::verifier::summary::transition::direct_abi(body, abi, verified.cfg(), budget)
                    .ok_or(invalid("incomplete direct owner delivery"))?;
                // The private induction may compare unsigned words by order.
                // This does not extend V4's equality-based selector.
                if exit == SealedExit::SegmentExtracted
                    && !body
                        .extraction
                        .as_ref()
                        .is_some_and(|p| p.equality_selector())
                {
                    return Err(invalid("incompatible segment selector"));
                }
                if exit == SealedExit::SegmentInserted && !body.inserts_after_root() {
                    return Err(invalid("incompatible segment placement"));
                }
            }
            exits.insert(key.clone(), exit);
            result.insert(
                key,
                project_with_members(&body.effects, abi.parameters(), abi.results(), &members)?,
            );
            continue;
        }
        // The physical ABI names only the head. Publishing that footprint
        // alone would silently omit the recursive release obligation.
        if body.extraction.is_some()
            || body.drain.is_some()
            || body.tree_exit().is_some()
            || body.segment_exit().is_some()
            || body.inductive.as_ref().is_some_and(|p| p.consumes_segment)
        {
            return Err(invalid(
                "recursive segment effects require a package interface",
            ));
        }
        let signature = summary
            .module()
            .functions
            .iter()
            .find(|s| s.identity == key)
            .ok_or(invalid("missing public operation"))?;
        let is_package = |ty: &InterfaceType| matches!(ty,InterfaceType::Nominal(n) if summary.contracts().packages.contains(n));
        let takes = signature.parameters.iter().any(is_package);
        let returns = is_package(&signature.result);
        if takes || returns {
            let layout = |ty| {
                projector
                    .hir
                    .layout_of(ty)
                    .ok_or(invalid("missing package layout"))
            };
            let inputs = f
                .signature
                .parameters
                .iter()
                .copied()
                .map(layout)
                .collect::<Result<Vec<_>>>()?;
            let product = projector.product_fields(owner, f.signature.return_type);
            let parts = product
                .into_iter()
                .flatten()
                .map(|id| {
                    layout(
                        projector
                            .hir
                            .field(id)
                            .ok_or(invalid("missing product field"))?
                            .ty,
                    )
                })
                .collect::<Result<Vec<_>>>()?;
            let output = (returns || product.is_some())
                .then(|| layout(f.signature.return_type))
                .transpose()?;
            // Even creation and destruction transfer a real caller-owned
            // buffer. Check every frozen exit before interpreting leaf order.
            let product = crate::verifier::summary::transition::product_abi(
                body,
                unit,
                id,
                verified.cfg(),
                budget,
            )
            .ok_or(invalid("incomplete delivery storage or return coverage"))?;
            let checked = package::prove(
                body,
                (abi, &product),
                &inputs,
                output,
                &parts,
                equation,
                budget,
            )
            .ok_or(invalid("incomplete package exit or effects"))?;
            let (exit, effects) = checked
                .v4()
                .ok_or(invalid("incompatible package delivery"))?;
            exits.insert(key.clone(), exit);
            result.insert(key, effects);
            continue;
        }
        if equation.is_some() {
            return Err(invalid("delivery requires a by-value package"));
        }
        if let Some(fact) = sealed_exit(body) {
            let fact = if fact == SealedExit::LiveInput {
                data::disposition(summary.module(), signature, abi, body).unwrap_or(fact)
            } else {
                fact
            };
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

pub(crate) fn project(
    effects: &SummaryEffects,
    parameters: &[crate::VirAbiBinding],
    results: &[crate::VirAbiBinding],
) -> Result<ObservedEffects> {
    project_with_members(effects, parameters, results, &BTreeMap::new())
}

fn project_with_members(
    effects: &SummaryEffects,
    parameters: &[crate::VirAbiBinding],
    results: &[crate::VirAbiBinding],
    members: &BTreeMap<ResourceName, u32>,
) -> Result<ObservedEffects> {
    let target = |resource: &ResourceName| match resource {
        id if members.contains_key(id) => Ok(EffectTarget::Parameter(members[id])),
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

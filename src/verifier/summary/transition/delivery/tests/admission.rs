use super::*;
use crate::verifier::summary::structural::{self, Goal};
use crate::{VirAbiSignature, VirContractBinderId, VirInstruction, VirSpecClauseKind};

const LIST: &str = include_str!("../../../../../../spec/cases/modules/intrusive/relocate.nera");
const APP: &str = include_str!("../../../../../../spec/cases/modules/intrusive/rehome.nera");
fn clients() -> [VerificationPreview; 2] {
    [
        preview("relocate", LIST, "rehome", APP),
        preview(
            "nursery",
            include_str!("../../../../../../spec/cases/modules/intrusive/nursery.nera"),
            "garden",
            include_str!("../../../../../../spec/cases/modules/intrusive/garden.nera"),
        ),
    ]
}

#[test]
fn structural_obligations_survive_erasing_the_proof_and_all_its_shape_copies() {
    for v in clients() {
        let publish = publisher(&v);
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let mut checked = 0;
        for f in unit.runtime().functions {
            let s = v.verification().unwrap().functions()[&f.id].summary();
            let Some(goal) = Goal::derive(unit.as_unit(), f) else {
                assert!(!s.structural_authorized());
                continue;
            };
            let registry = SummaryRegistry::new(s.binding.clone());
            assert_eq!(registry.structural_goal(f.id), Some(goal));
            assert_eq!(goal.interface.recursive, s.recursion.is_some());
            assert!(s.structural_authorized() && publish(&f.name, s, s));
            assert!(!publish("another::function", s, s));
            let mut stripped = s.clone();
            stripped.extraction = None;
            stripped.extraction_shape = None;
            stripped.insertion = None;
            stripped.insertion_shape = None;
            stripped.graft = None;
            stripped.graft_shape = None;
            stripped.drain = None;
            stripped.drain_shape = None;
            assert!(stripped.delivery_bound()); // presence parity alone says nothing
            let mut renamed = s.clone();
            let wrong = VirPredicateId::new(goal.predicate.unwrap().get() + 1);
            match goal.interface {
                structural::STEP => {
                    renamed.extraction.as_mut().unwrap().predicate = wrong;
                    renamed.extraction_shape.as_mut().unwrap().proof.predicate = wrong;
                }
                structural::PAIR => {
                    renamed.insertion.as_mut().unwrap().predicate = wrong;
                    renamed.insertion_shape.as_mut().unwrap().proof.predicate = wrong;
                }
                structural::PRODUCT => {
                    renamed.graft.as_mut().unwrap().predicate = wrong;
                    renamed.graft_shape.as_mut().unwrap().proof.predicate = wrong;
                }
                structural::CONSUMER => {
                    renamed.drain.as_mut().unwrap().predicate = wrong;
                    renamed.drain_shape.as_mut().unwrap().proof.predicate = wrong;
                }
                _ => panic!(),
            }
            // Even deletion from a second, otherwise identical index does
            // not change the bound unit or the real validator's goal.
            let mut stale = stripped.clone();
            let mut index = SummaryBinding::unit(&unit);
            Arc::get_mut(&mut index)
                .unwrap()
                .structural
                .remove(&f.id)
                .unwrap();
            stale.binding.unit = index;
            assert!(stale.structural_bound());
            assert!(!publish(&f.name, s, &stale));
            assert_eq!(
                stale.validate_structure(&unit, f.id, v.config()),
                Err(SummaryValidationError::Binding)
            );
            for bad in [stripped, renamed] {
                assert!(!bad.structural_bound() && !bad.structural_authorized());
                assert!(!publish(&f.name, s, &bad));
                assert!(bad.validate_structure(&unit, f.id, v.config()).is_err());
                assert!(recursive::seed(&bad).is_none() && !recursive::covers(&bad, &bad));
            }
            checked += 1;
        }
        assert_eq!(checked, 2);
    }
}

#[test]
fn structural_registry_rejects_a_trial_wrong_target_and_other_implementation() {
    let other = preview(
        "relocate",
        &LIST.replace("first.key=11;", "first.key=12;"),
        "rehome",
        APP,
    );
    let other = other.validated_unit().unwrap().resolve().unwrap();
    let v = preview("relocate", LIST, "rehome", APP);
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let rt = unit.runtime();
    let target = rt
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.instructions)
        .find_map(|i| match &i.instruction {
            VirInstruction::Call { target, .. } if target.symbol == "relocate::insert" => {
                Some(target)
            }
            _ => None,
        })
        .unwrap();
    let id = rt.call_target_id(target).unwrap();
    let s = v.verification().unwrap().functions()[&id].summary();
    let mut r = SummaryRegistry::new(s.binding.clone());
    let lookup = |r: &SummaryRegistry| r.structural_body(&unit, v.config(), target, id).is_some();
    assert!(r.structural_goal(id).is_some() && !lookup(&r));
    let trial = r.trial(&BTreeMap::from([(target.symbol.clone(), s.clone())]));
    assert!(trial.get(target).is_some() && !lookup(&trial));
    let mut candidate = s.clone();
    candidate.closed = false;
    candidate.state = SummaryState::Candidate;
    candidate.projected_state = SummaryState::Candidate;
    r.close(
        &target.symbol,
        &mut candidate,
        v.verification().unwrap().functions()[&id].cfg(),
    );
    assert!(lookup(&r));
    let mut changed = target.clone();
    changed.contract = rt
        .functions
        .iter()
        .find(|f| f.id == rt.entry)
        .unwrap()
        .contract;
    assert!(
        r.get(&changed).is_some() && r.structural_body(&unit, v.config(), &changed, id).is_none()
    );
    assert!(
        r.structural_body(&unit, v.config(), target, rt.entry)
            .is_none()
    );
    let mut cfg = v.config();
    cfg.max_guarded_cases_per_block += 1;
    assert!(r.structural_body(&unit, cfg, target, id).is_none());
    assert_eq!(other.runtime().call_target_id(target), Some(id));
    assert!(r.structural_body(&other, v.config(), target, id).is_none());
    assert!(lookup(&r));
}

#[test]
fn failed_structural_body_keeps_diagnostics_without_an_owner_only_candidate() {
    use crate::{
        SourceFile,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let bad = LIST.replace("item.next=b; next.prev=x;", "item.next=b; next.prev=a;");
    let files = [("relocate", bad.as_str()), ("rehome", APP)].map(|(name, text)| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
    });
    let session = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap();
    let v = session.verify("rehome").unwrap();
    assert!(!v.is_checked());
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let rt = unit.runtime();
    let f = rt
        .functions
        .iter()
        .find(|f| f.name == "relocate::insert")
        .unwrap();
    assert_eq!(
        Goal::derive(unit.as_unit(), f).unwrap().interface,
        structural::PAIR
    );
    let functions = v.verification().unwrap().functions();
    let failed = &functions[&f.id];
    let s = failed.summary();
    assert!(!failed.is_verified() && s.insertion.is_none());
    assert!(
        matches!(&s.state,SummaryState::Unknown(losses) if losses.contains(&SummaryLoss::ResourceProjection))
    );
    assert!(!publisher(&v)(&f.name, s, s));
    let call = functions[&rt.entry]
        .summary()
        .call_uses
        .iter()
        .find(|c| c.symbol == f.name)
        .unwrap();
    assert_eq!(call.outcome, CallSummaryOutcome::NotClosed);
    assert!(call.observation.dependency.is_none() && call.observation.worlds.is_empty());
}

#[test]
fn direct_owner_clauses_follow_logical_moves_not_physical_signature_width() {
    let mut clauses = 0;
    for v in clients() {
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let u = unit.as_unit();
        for f in unit.runtime().functions {
            let Some(goal) = Goal::derive(u, f) else {
                continue;
            };
            if goal.interface == structural::PRODUCT {
                continue;
            }
            let mut opaque = u.clone();
            opaque
                .runtime
                .abis
                .functions
                .iter_mut()
                .find(|a| a.function == f.id)
                .unwrap()
                .signature = VirAbiSignature::identity(&f.signature);
            assert_eq!(
                opaque
                    .runtime
                    .abis
                    .function(f.id)
                    .unwrap()
                    .signature
                    .physical(),
                &f.signature
            );
            assert!(Goal::derive(&opaque, f).is_none());
            for (i, id) in u
                .specs
                .contract(f.contract)
                .unwrap()
                .clauses
                .iter()
                .enumerate()
            {
                for fault in 0..6 {
                    let mut bad = u.clone();
                    let VirSpecClauseKind::Resource(r) =
                        &mut bad.specs.clauses_mut()[id.get() as usize].kind
                    else {
                        panic!()
                    };
                    match fault {
                        0 => {
                            r.pointers[0].binder =
                                VirContractBinderId::new(r.pointers[0].binder.get() + 1)
                        }
                        1 => {
                            r.permissions[0].binder =
                                VirContractBinderId::new(r.permissions[0].binder.get() - 1)
                        }
                        2 => r.permissions[0].end_byte -= 1,
                        3 => r.pointers[0].offset_upper = 1,
                        4 => {
                            bad.specs
                                .contract_mut(f.contract)
                                .unwrap()
                                .clauses
                                .remove(i);
                        }
                        _ => bad
                            .specs
                            .contract_mut(f.contract)
                            .unwrap()
                            .clauses
                            .push(*id),
                    }
                    assert!(Goal::derive(&bad, f).is_none());
                }
                clauses += 1;
            }
        }
    }
    assert_eq!(clauses, 6);
}

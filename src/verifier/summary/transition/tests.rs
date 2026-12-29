//! Fault injection stays behind the private projection boundary. Production
//! observations never import a detached summary or an edited world.
use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

pub(super) fn preview(lib: &str, source: &str, client: &str, app: &str) -> VerificationPreview {
    let files = [(lib, source), (client, app)].map(|(name, text)| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
    });
    let session = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        format!("{client}::main"),
    )
    .unwrap();
    let v = session.verify(client).unwrap();
    assert!(v.is_checked());
    v
}

fn mutate(v: &VerificationPreview, name: &str, edit: impl FnOnce(&mut FunctionSummary)) -> Error {
    let u = v.validated_unit().unwrap().runtime();
    let f = u.functions.iter().find(|f| f.name == name).unwrap();
    let abi = &u.abis.function(f.id).unwrap().signature;
    let proof = &v.verification().unwrap().functions()[&f.id];
    let mut body = proof.summary().clone();
    project(&body, abi, proof.cfg().returns()).unwrap();
    edit(&mut body);
    project(&body, abi, proof.cfg().returns()).unwrap_err()
}

fn worlds(body: &mut FunctionSummary) -> &mut Vec<ReturnWorld> {
    let Knowledge::Known(alts) = &mut body.normal_returns else {
        panic!()
    };
    &mut alts[0].worlds
}

#[test]
fn a_good_first_world_cannot_pay_for_another_loan_or_a_missing_branch() {
    let v = preview(
        "bump",
        include_str!("../../../../spec/cases/modules/bump/bump.nera"),
        "app",
        include_str!("../../../../spec/cases/modules/bump/app.nera"),
    );
    let name = "bump::reserve";
    for fault in 0..7 {
        let e = mutate(&v, name, |s| {
            let worlds = worlds(s);
            let w = &mut worlds[2];
            match fault {
                0 => w.values[3].coordinate.coordinate = ValueCoordinate::Result(2),
                1 => w.borrow_restoration[0].activity = LoanActivity::Active,
                2 => w.borrow_restoration[0].input_permission = 0,
                3 => {
                    let SummaryValue::Permission(p) = &mut w.values[2].value else {
                        panic!()
                    };
                    p.authority = SummaryAuthority::InputLoan(0);
                }
                4 => w.effects.may_free = Knowledge::Unknown,
                5 => w.return_evidence = 0,
                _ => {
                    worlds.pop();
                }
            }
        });
        assert_eq!(
            e,
            if fault < 5 {
                Error::Exit(2)
            } else {
                Error::Coverage
            }
        );
    }
    assert_eq!(
        mutate(&v, "bump::grow", |s| worlds(s)[0].resources[0].liveness =
            LivenessState::Live),
        Error::Exit(0)
    );
    assert_eq!(
        mutate(&v, "bump::create", |s| worlds(s)[0].resources[0].storage =
            ResourceStorage::Input),
        Error::Exit(0)
    );
}

#[test]
fn transparent_storage_requires_the_original_guard_and_the_whole_page() {
    let page = preview(
        "regions",
        include_str!("../../../../spec/cases/modules/regions/regions.nera"),
        "app",
        include_str!("../../../../spec/cases/modules/regions/app.nera"),
    );
    let name = "regions::windows";
    assert_eq!(
        mutate(&page, name, |s| {
            let Knowledge::Known(alts) = &mut s.normal_returns else {
                panic!()
            };
            alts[0].guard.clear();
        }),
        Error::Coverage
    );
    assert_eq!(
        mutate(&page, name, |s| worlds(s)[0].resources[0].validity =
            Default::default()),
        Error::Exit(0)
    );
    assert_eq!(
        mutate(&page, name, |s| s.inputs[1].coordinate.epoch =
            ValueEpoch::Post),
        Error::Entry
    );
}

#[test]
fn an_output_buffer_cannot_replace_a_member_or_an_equally_sized_sibling() {
    let v = preview(
        "splice",
        include_str!("../../../../spec/cases/modules/intrusive/splice.nera"),
        "exchange",
        include_str!("../../../../spec/cases/modules/intrusive/exchange.nera"),
    );
    for fault in 0..5 {
        let e = mutate(&v, "splice::insert", |s| {
            let w = &mut worlds(s)[0];
            let fields = &mut w.resources.last_mut().unwrap().payloads;
            assert_eq!(fields.len(), 3);
            match fault {
                0 => fields[1].state = fields[0].state.clone(),
                1 => fields[1].state = SummaryMovePath::Moved,
                2 => {
                    let [a, b, _] = fields.as_mut_slice() else {
                        panic!()
                    };
                    std::mem::swap(&mut a.state, &mut b.state);
                }
                3 => w.values.swap(1, 2),
                _ => {
                    let SummaryValue::Permission(p) = &mut w.values[0].value else {
                        panic!()
                    };
                    p.free = FreeCapability::Yes;
                }
            }
        });
        assert_eq!(e, Error::Exit(0));
    }
}

#[test]
fn coincident_exits_do_not_exchange_position_witnesses_or_share_the_last_charge() {
    use crate::predicate_logic::LogicBudget;
    let v = preview(
        "nursery",
        include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../spec/cases/modules/intrusive/garden.nera"),
    );
    let unit = v.validated_unit().unwrap().runtime();
    let f = unit
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap();
    let verified = &v.verification().unwrap().functions()[&f.id];
    let abi = &unit.abis.function(f.id).unwrap().signature;
    let exits = verified.cfg().returns();
    assert_eq!(exits.len(), 4);
    assert!(exits.iter().all(|e| e.block() == exits[0].block()));
    for i in 0..4 {
        for j in 0..i {
            let mut wrong = exits.to_vec();
            wrong.swap(i, j);
            assert_eq!(
                project(verified.summary(), abi, &wrong),
                Err(Error::Coverage)
            );
            wrong[i] = exits[i].clone();
            assert_eq!(
                project(verified.summary(), abi, &wrong),
                Err(Error::Coverage)
            );
        }
    }
    let run = |b: &mut LogicBudget| positions_abi(verified, f, abi, b);
    let mut measured = LogicBudget::default();
    run(&mut measured).unwrap();
    for short in [0, 1] {
        let mut b = LogicBudget::default();
        b.charge(measured.remaining() + short).unwrap();
        assert_eq!(run(&mut b).is_some(), short == 0);
    }
}

#[test]
fn conditional_results_need_the_original_partition_and_private_proof() {
    let list = preview(
        "relocate",
        include_str!("../../../../spec/cases/modules/intrusive/relocate.nera"),
        "rehome",
        include_str!("../../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    assert_eq!(
        mutate(&list, "relocate::take", |s| s
            .extraction
            .as_mut()
            .unwrap()
            .exits
            .swap(3, 4)),
        Error::Unsupported
    );
    assert_eq!(
        mutate(&list, "relocate::take", |s| {
            let w = worlds(s);
            w[4].values = w[3].values.clone();
        }),
        Error::Unsupported
    );
    for change in 0..5 {
        assert_eq!(
            mutate(&list, "relocate::insert", |s| match change {
                0 => s.insertion.as_mut().unwrap().exits.swap(0, 1),
                1 => worlds(s)[1].resources.swap(0, 1),
                2 => worlds(s)[1].return_evidence = 0,
                3 => {
                    worlds(s)[0].resources.pop();
                }
                _ => s.insertion = None,
            }),
            Error::Unsupported
        );
    }
    let tree = preview(
        "nursery",
        include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../spec/cases/modules/intrusive/garden.nera"),
    );
    let unit = tree.validated_unit().unwrap().as_unit();
    let id = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap()
        .id;
    let low = crate::verification::verify_unit(
        unit.clone(),
        CfgAnalysisConfig {
            max_guarded_cases_per_block: 3,
            ..tree.config()
        },
    );
    assert!(!low.is_checked());
    assert_eq!(observe(&low, id), Err(Error::Unchecked));
    assert_eq!(
        mutate(&tree, "nursery::graft", |s| s.graft = None),
        Error::Unsupported
    );
    assert_eq!(
        mutate(&tree, "nursery::graft", |s| s
            .graft
            .as_mut()
            .unwrap()
            .positions
            .swap(0, 1)),
        Error::Unsupported
    );
    assert_eq!(
        mutate(&tree, "nursery::graft", |s| worlds(s)[3].resources[2]
            .payloads
            .swap(0, 1)),
        Error::Unsupported
    );
}

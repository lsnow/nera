//! Review R2: well-formed links and a conserved set of owners are not a
//! proof of which owner occupies each returned slot.
use super::*;
use nera::session::CompilerSession;
use nera::source::{SourceDatabase, SourceInput};
use nera::verifier::summary::{
    Knowledge, ResourceName, SummaryAuthority, SummaryMovePath, SummaryState,
};
use nera::{AccessPermission, FreeCapability, PermissionAvailability, ValidatedVirUnit};

const PROBE: &str = include_str!("identity_caller.nera");

// Compile a second closed program. Only this private caller inside nodes may
// inspect Pair and Triple; the actual app continues to use the opaque API.
fn private_caller(nodes: &str, caller: &str) -> ValidatedVirUnit {
    let input = SourceInput::new(
        "nodes",
        SourceFile::from_text("nodes.nera", format!("{nodes}\n{caller}")),
    );
    let session = CompilerSession::modules(
        SourceDatabase::new(vec![input]).unwrap(),
        Default::default(),
        "nodes::identity_probe",
    )
    .unwrap();
    let analysis = session.analyze("nodes").unwrap();
    let output = analysis.frontend();
    output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()))
        .clone()
}

fn check_execution(unit: &ValidatedVirUnit, expected: u64) {
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(expected)]
    );
}

#[test]
fn review_r2_private_caller_observes_all_six_roles_with_equal_values() {
    let unit = private_caller(NODES, PROBE);
    check_execution(&unit, 30);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let caller = &report.functions()[&resolved.runtime().entry];
    assert_eq!(
        caller
            .cfg()
            .obligations()
            .iter()
            .filter(|o| matches!(o.obligation().kind(), K::CheckTrue { .. })
                && o.obligation().is_proven())
            .count(),
        6
    );
}

#[test]
fn review_r2_implementation_and_forwarder_bind_actual_return_slots_to_input_owners() {
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    for (symbol, insert) in [
        ("nodes::insert", true),
        ("forward::attach", true),
        ("nodes::remove", false),
        ("forward::detach", false),
    ] {
        let id = resolved
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == symbol)
            .unwrap()
            .id;
        let abi = &resolved.runtime().abis.function(id).unwrap().signature;
        let input =
            |binding: &nera::VirAbiBinding, payload_offsets: Vec<u64>| ResourceName::Input {
                parameter: binding.parameter_slots()[0] as usize,
                payload_offsets,
            };
        let chain = &abi.parameters()[0];
        // Canonical Node owners occupy one pointer each. The result is
        // Triple(A,X,B) or Removed { rest: Pair(A,B), detached: X }.
        let expected = if insert {
            [
                input(chain, vec![0]),
                input(&abi.parameters()[1], vec![]),
                input(chain, vec![8]),
            ]
        } else {
            [
                input(chain, vec![0]),
                input(chain, vec![16]),
                input(chain, vec![8]),
            ]
        };
        let storage = input(&abi.results()[0], vec![]);
        let summary = report.functions()[&id].summary();
        assert_eq!(summary.state, SummaryState::Closed);
        let Knowledge::Known(returns) = &summary.normal_returns else {
            panic!("missing returns: {symbol}")
        };
        assert!(!returns.is_empty());
        for alternative in returns {
            assert!(!alternative.worlds.is_empty());
            for world in &alternative.worlds {
                let result = world.resources.iter().find(|r| r.name == storage).unwrap();
                assert_eq!(result.payloads.len(), 3);
                for (offset, origin) in [0, 8, 16].into_iter().zip(&expected) {
                    let slot = result.payloads.iter().find(|p| p.offset == offset).unwrap();
                    let SummaryMovePath::Available {
                        pointer,
                        permission,
                    } = &slot.state
                    else {
                        panic!("missing owner: {symbol} +{offset}")
                    };
                    assert_eq!(
                        pointer.resource,
                        Knowledge::Known(origin.clone()),
                        "{symbol} +{offset}"
                    );
                    assert_eq!(pointer.offset.exact_value(), Some(0));
                    assert_eq!(permission.resource, pointer.resource);
                    assert_eq!(permission.authority, SummaryAuthority::Owner);
                    assert_eq!(permission.free, FreeCapability::Yes);
                    assert_eq!(permission.access, AccessPermission::Write);
                    assert_eq!(permission.availability, PermissionAvailability::Available);
                }
            }
        }
    }
}

// Change the returned roles *and* re-establish the corresponding links.
// This deliberately leaves all producer and consumer link checks intact.
fn permuted(insert: bool, [a, x, b]: [&str; 3]) -> String {
    let (old, replacement) = if insert {
        (
            "return Triple { left:left, item:item, right:right, };",
            format!(
                r#"{a}.prev=null<Node>(); {a}.next=&raw mut *{x};
    {x}.prev=&raw mut *{a}; {x}.next=&raw mut *{b};
    {b}.prev=&raw mut *{x}; {b}.next=null<Node>();
    return Triple {{ left:{a}, item:{x}, right:{b}, }};"#
            ),
        )
    } else {
        (
            "let rest=Pair { left:left, right:right, };\n    return Removed { rest:rest, detached:item, };",
            format!(
                r#"{a}.prev=null<Node>(); {a}.next=&raw mut *{b};
    {b}.prev=&raw mut *{a}; {b}.next=null<Node>();
    {x}.prev=null<Node>(); {x}.next=null<Node>();
    let rest=Pair {{ left:{a}, right:{b}, }};
    return Removed {{ rest:rest, detached:{x}, }};"#
            ),
        )
    };
    let bad = NODES.replace(old, &replacement);
    assert_ne!(bad, NODES);
    bad
}

fn rejects_identity(unit: &ValidatedVirUnit, site: usize) {
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    let caller = &report.functions()[&resolved.runtime().entry];
    assert!(
        caller.cfg().obligations().iter().any(|o| {
            matches!(o.obligation().kind(), K::CheckTrue { .. })
                && o.finding().source_span().start() == site
                && !o.obligation().is_proven()
        }),
        "expected an identity failure at {site}"
    );
    let error = nera::interpret(resolved.runtime()).unwrap_err();
    assert_eq!(error.kind(), &nera::VirExecutionErrorKind::CheckFailed);
    assert_eq!(error.source_span().start(), site);
}

#[test]
fn review_r2_consistent_links_do_not_authorize_swapping_any_two_owners() {
    for insert in [true, false] {
        for (roles, original) in [
            (["right", "item", "left"], "original_left"),
            (["item", "left", "right"], "original_left"),
            (
                ["left", "right", "item"],
                if insert {
                    "original_item"
                } else {
                    "original_right"
                },
            ),
        ] {
            let bad = permuted(insert, roles);
            let claim = format!("assert {original} ==");
            let offset = if insert {
                PROBE.find(&claim)
            } else {
                PROBE.rfind(&claim)
            }
            .unwrap();
            rejects_identity(&private_caller(&bad, PROBE), bad.len() + 1 + offset);
            // Erase only the caller's identity checks, not link or ownership checks.
            check_execution(&private_caller(&bad, &without_assertions(PROBE)), 30);
        }
    }
}

#[test]
fn review_r2_opaque_client_rejects_a_different_detached_owner_even_when_sum_matches() {
    let site = APP.find("assert inserted == &raw mut *detached;").unwrap();
    for insert in [true, false] {
        let bad = permuted(insert, ["left", "right", "item"]);
        rejects_identity(&fixture::modules(&bad), site);
        let session = fixture::session(&bad, &without_assertions(APP));
        let analysis = session.analyze("app").unwrap();
        check_execution(analysis.frontend().vir().unwrap(), 42);
    }
}

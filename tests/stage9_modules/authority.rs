//! III.1: read-only observations of the actual executable links, not an import API.
use super::*;
use nera::session::{LinkedApplication, protocol::LinkedReport};
use std::collections::BTreeMap;

#[path = "authority/claim.rs"]
mod claim;
#[path = "authority/inventory.rs"]
mod inventory;

const ROUTES: &str = include_str!("authority/routes.txt");

#[derive(Default)]
struct Counts {
    sites: usize,
    dead: usize,
    observations: usize,
    worlds: usize,
}

// Join the original instruction and *each* pre-call case to the summary.
// Do not count private returns as cases or a missing observation as dead code.
pub(super) fn routes(lib: &str, client: &str, link: &LinkedApplication<'_>, replay: &LinkedReport) {
    let actual = link.checked_protocols();
    if let Some(r) = actual {
        assert!(r.logic_steps > 0);
        assert_eq!(r.caller, replay.caller);
    }
    let functions = link.preview().verification().unwrap().functions();
    let mut paths = BTreeMap::<&str, Counts>::new();
    let caller = format!("{client}::");
    for f in link.validated_unit().runtime().functions {
        if !f.name.starts_with(&caller) {
            continue;
        }
        let body = &functions[&f.id];
        let mut observations = BTreeMap::new();
        for call in &body.summary().call_uses {
            if !call.symbol.starts_with(&caller) {
                assert_eq!(call.outcome, CallSummaryOutcome::Applied);
                let o = &call.observation;
                assert!(!o.worlds.is_empty());
                let site = o.finding.as_ref().unwrap().site();
                assert!(observations.insert((site, o.case_ordinal), call).is_none());
            }
        }
        for block in &f.blocks {
            let cfg = body.cfg().block(block.id).unwrap();
            for (ordinal, inst) in block.instructions.iter().enumerate() {
                let VirInstruction::Call {
                    target, arguments, ..
                } = &inst.instruction
                else {
                    continue;
                };
                if target.symbol.starts_with(&caller) {
                    continue;
                }
                let before = if ordinal == 0 || !cfg.entry_conditional_state().is_reachable() {
                    cfg.entry_conditional_state()
                } else {
                    &cfg.instruction_conditional_states()[ordinal - 1]
                };
                let site = VerifierFindingSite::Runtime(VirLocation::Instruction {
                    function: f.id,
                    block: block.id,
                    ordinal: ordinal as u64,
                });
                let counts = paths.entry(&target.symbol).or_default();
                counts.sites += 1;
                if !before.is_reachable() {
                    assert!(before.is_precise());
                    counts.dead += 1;
                }
                for case in 0..before.cases().len() {
                    let call = observations.remove(&(site, case)).unwrap();
                    assert_eq!(call.symbol, target.symbol);
                    assert_eq!(
                        call.observation
                            .arguments
                            .iter()
                            .map(|(id, _)| *id)
                            .collect::<Vec<_>>(),
                        *arguments
                    );
                    counts.observations += 1;
                    counts.worlds += call.observation.worlds.len();
                }
            }
        }
        assert!(observations.is_empty());
    }
    let prefix = format!("{lib}::");
    let expected: Vec<_> = ROUTES
        .lines()
        .skip(1)
        .filter(|l| l.starts_with(&prefix))
        .map(|row| {
            // Keep the III.1 inventory immutable. III.9 makes the previously
            // optional routes mandatory and charges the physical products.
            if lib == "splice" {
                let stem = row.strip_suffix(" 25 871 74").unwrap();
                let mapped = if let Some(site) = stem.strip_suffix(" -") {
                    let cost = match site.split_once(' ').unwrap().0 {
                        "splice::create" => "2:52",
                        "splice::destroy" => "1:35",
                        "splice::discard" => "1:36",
                        "splice::release" => "1:22",
                        op => panic!("unaccounted lifetime operation {op}"),
                    };
                    format!("{site} {cost}")
                } else {
                    stem.to_owned()
                };
                return format!("{mapped} 25 1016 74");
            }
            if lib == "chain" {
                let stem = row.strip_suffix(" - 20 0 64").unwrap();
                let work = match stem.split_once(' ').unwrap().0 {
                    "chain::take_front" => "1:238",
                    "chain::append" => "1:254",
                    "chain::rotate" => "2:564",
                    "chain::create" => "2:52",
                    "chain::destroy" => "2:82",
                    op => panic!("unaccounted package operation {op}"),
                };
                return format!("{stem} {work} 20 1233 64");
            }
            if lib == "nursery" {
                let stem = row.strip_suffix(" 21 195 63").unwrap();
                let stem = stem
                    .strip_suffix(" 1:154")
                    .map_or_else(|| stem.to_owned(), |s| format!("{s} 1:172"));
                return format!("{stem} 21 213 63");
            }
            if lib != "relocate" {
                return row.to_owned();
            }
            let stem = row.strip_suffix(" - 25 0 79").unwrap();
            let work = match stem.split_once(' ').unwrap().0 {
                "relocate::take" => "3:111",
                "relocate::insert" => "1:37",
                _ => "-",
            };
            format!("{stem} {work} 25 201 79")
        })
        .collect();
    let mut rows = vec![];
    for key in replay.caller.operations.keys() {
        let InterfaceDeclarationIdentity::Named { module, name } = key else {
            panic!()
        };
        assert_eq!(module.path, [lib]);
        let symbol = format!("{lib}::{name}");
        let Counts {
            sites,
            dead,
            observations,
            worlds,
        } = paths.remove(symbol.as_str()).unwrap();
        let ledger = actual
            .and_then(|r| r.conservation.get(key))
            .map_or_else(|| "-".to_string(), |(n, c)| format!("{n}:{c}"));
        let required = actual.map_or(0, |r| r.logic_steps);
        rows.push(format!(
            "{symbol} {sites} {dead} {observations} {worlds} {ledger} {} {required} {}",
            replay.caller.logic_steps, replay.logic_steps
        ));
    }
    assert!(paths.is_empty());
    assert_eq!(rows, expected);
}

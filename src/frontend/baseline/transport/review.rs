//! Inventory by actual HIR visibility. In particular, the public scalar
//! operation in `enclosed` is provider code, not its independent caller.
use super::*;

#[test]
fn explicit_owner_transport_review_by_layer() {
    macro_rules! sources {
        ($provider:literal,$client:literal) => {
            (
                $provider,
                $client,
                include_str!(concat!(
                    "../../../../tests/support/",
                    $provider,
                    "-explicit.nera"
                )),
                include_str!(concat!(
                    "../../../../spec/cases/modules/intrusive/",
                    $provider,
                    ".nera"
                )),
                include_str!(concat!(
                    "../../../../spec/cases/modules/intrusive/",
                    $client,
                    ".nera"
                )),
            )
        };
    }
    // Each row gives (attach,detach) before and after, private then public.
    let zero = [(0, 0); 2];
    for ((provider, client, explicit, inferred, app), private, public) in [
        (sources!("stream", "keep"), zero, [(2, 1), (0, 0)]),
        (sources!("double", "held"), zero, [(2, 1), (0, 0)]),
        (sources!("search", "found"), zero, [(9, 4), (6, 3)]),
        (sources!("relocate", "rehome"), zero, [(13, 5), (9, 4)]),
        (
            sources!("enclosed", "probe"),
            [(6, 4), (6, 3)],
            [(7, 5), (7, 5)],
        ),
        (sources!("nursery", "garden"), zero, [(1, 1), (0, 0)]),
    ] {
        for (i, source) in [explicit, inferred].into_iter().enumerate() {
            let files = [(provider, source), (client, app)]
                .into_iter()
                .map(|(m, s)| SourceInput::new(m, SourceFile::from_text(format!("{m}.nera"), s)))
                .collect();
            let session = CompilerSession::modules(
                SourceDatabase::new(files).unwrap(),
                Default::default(),
                format!("{client}::main"),
            )
            .unwrap();
            let analysis = session.analyze(client).unwrap();
            let hir = analysis.frontend().hir().unwrap();
            let mut layers: [Written; 3] = Default::default();
            for f in hir.functions() {
                let layer = if f.module == hir.entry_module_id() {
                    2
                } else {
                    usize::from(f.visibility == HirVisibility::Public)
                };
                layers[layer].visit_block(&f.body().unwrap().root);
            }
            assert_eq!(
                layers.map(|c| (c.attach, c.detach)),
                [private[i], public[i], (0, 0)],
                "{provider} {i}"
            );
            let costs = analysis.source_costs().unwrap();
            assert_eq!(costs[provider].lifetimes, 0);
            let c = costs[client];
            assert_eq!(
                (
                    c.contracts(),
                    c.lifetimes,
                    c.predicates,
                    c.actions,
                    c.invariants
                ),
                (0, 0, 0, 0, 0)
            );
        }
    }
}

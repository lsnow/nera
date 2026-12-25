//! Explicit transport controls for the later inferred-transport comparison.
//! Count resolved source operations, not spellings, folded clauses or proof runs.
use super::*;
mod review;
use crate::frontend::hir::visit::{HirVisitor, walk_statement};
use crate::{VirInstruction as I, VirRuntimeValue, VirTracePoint, interpret};

#[derive(Default)]
struct Written {
    attach: usize,
    detach: usize,
}
impl<'a> HirVisitor<'a> for Written {
    fn visit_statement(&mut self, stmt: &'a HirStatement) {
        match stmt.kind {
            HirStatementKind::AttachOwner {
                inferred: false, ..
            } => self.attach += 1,
            HirStatementKind::DetachOwner {
                inferred: false, ..
            } => self.detach += 1,
            _ => walk_statement(self, stmt),
        }
    }
}

fn check(frontend: &FrontendOutput, expected: &[(&str, usize, usize)], trace: &str) {
    let hir = frontend.hir().unwrap();
    let mut actual = Vec::new();
    for f in hir.functions() {
        let mut written = Written::default();
        written.visit_block(&f.body.as_ref().unwrap().root);
        actual.push((
            f.name.rsplit("::").next().unwrap(),
            written.attach,
            written.detach,
        ));
    }
    actual.sort_unstable();
    assert_eq!(actual, expected);

    // The runtime trace is deliberately a different measurement. Recursive
    // calls can visit the same source site repeatedly, or skip it altogether.
    let unit = frontend.vir().unwrap().resolve().unwrap();
    let run = interpret(unit.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let mut events = String::new();
    let mut previous = None;
    for e in run.trace() {
        let VirTracePoint::Instruction(i) = e.point else {
            continue;
        };
        let f = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.id == e.function)
            .unwrap();
        let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
        let op = match b.instructions[i as usize].instruction {
            I::PermissionAttach { .. } | I::PermissionAttachAt { .. } => '+',
            I::PermissionDetach { .. } | I::PermissionDetachAt { .. } => '-',
            I::Free { .. } => '!',
            _ => continue,
        };
        if previous != Some(f.id) {
            if previous.is_some() {
                events.push(' ');
            }
            events.push_str(f.name.rsplit("::").next().unwrap());
            events.push(':');
            previous = Some(f.id);
        }
        events.push(op);
    }
    assert_eq!(events, trace);
}

#[test]
fn explicit_owner_transport_distinguishes_written_sites_from_executed_operations() {
    let single = CompilerSession::single(
        SourceFile::from_text(
            "input.nera",
            include_str!("../../../spec/cases/verify/intrusive-destroy.nera"),
        ),
        Default::default(),
    );
    check(
        single.analyze("input.nera").unwrap().frontend(),
        &[("destroy", 0, 1), ("main", 2, 0)],
        "main:++ destroy:-!-!!",
    );
    let trees = CompilerSession::single(
        SourceFile::from_text(
            "input.nera",
            include_str!("../../../spec/cases/verify/intrusive-tree-factory.nera"),
        ),
        Default::default(),
    );
    check(
        trees.analyze("input.nera").unwrap().frontend(),
        &[("main", 0, 0), ("make", 0, 0)],
        "make:++++++ main:---++---++++-!!-----!!!!!!",
    );
    let destroy = CompilerSession::single(
        SourceFile::from_text(
            "input.nera",
            include_str!("../../../spec/cases/verify/intrusive-tree-destroy.nera"),
        ),
        Default::default(),
    );
    check(
        destroy.analyze("input.nera").unwrap().frontend(),
        &[("destroy", 0, 0), ("main", 0, 0), ("make", 0, 0)],
        "make:++++ destroy:---!!!-!!",
    );
    let walk = CompilerSession::single(
        SourceFile::from_text(
            "input.nera",
            include_str!("../../../spec/cases/verify/intrusive-tree-walk.nera"),
        ),
        Default::default(),
    );
    check(
        walk.analyze("input.nera").unwrap().frontend(),
        &[("main", 0, 0), ("make", 0, 0), ("walk", 0, 0)],
        "make:++++ main:----!!!!!",
    );
    let empty = CompilerSession::single(
        SourceFile::from_text(
            "input.nera",
            include_str!("../../../spec/cases/verify/intrusive-tree-empty.nera"),
        ),
        Default::default(),
    );
    check(
        empty.analyze("input.nera").unwrap().frontend(),
        &[("empty", 0, 0), ("main", 0, 0), ("make", 0, 0)],
        "make:+ main:-!!",
    );
    fn module(name: &str, source: &str) -> SourceInput {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source))
    }
    let pair = |provider, name: &str, src| {
        let session = CompilerSession::modules(
            SourceDatabase::new(vec![provider, module(name, src)]).unwrap(),
            Default::default(),
            format!("{name}::main"),
        )
        .unwrap();
        session.analyze(name).unwrap()
    };
    let garden = pair(
        module(
            "nursery",
            include_str!("../../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        "garden",
        include_str!("../../../spec/cases/modules/intrusive/garden.nera"),
    );
    check(
        garden.frontend(),
        &[
            ("create", 0, 0),
            ("destroy", 0, 0),
            ("graft", 0, 0),
            ("main", 0, 0),
            ("walk", 0, 0),
        ],
        "create:++++ graft:-+ destroy:!--!!--!!!",
    );
    let harvest = pair(
        module(
            "orchard",
            include_str!("../../../spec/cases/modules/intrusive/orchard.nera"),
        ),
        "harvest",
        include_str!("../../../spec/cases/modules/intrusive/harvest.nera"),
    );
    check(
        harvest.frontend(),
        &[
            ("destroy", 0, 0),
            ("main", 0, 0),
            ("transplant", 0, 0),
            ("walk", 0, 0),
        ],
        "transplant:+++++---++--+++ destroy:-!!-!---!!!!",
    );
    let grove = pair(
        module(
            "forest",
            include_str!("../../../spec/cases/modules/intrusive/forest.nera"),
        ),
        "grove",
        include_str!("../../../spec/cases/modules/intrusive/grove.nera"),
    );
    check(
        grove.frontend(),
        &[
            ("create", 0, 0),
            ("destroy", 0, 0),
            ("main", 0, 0),
            ("walk", 0, 0),
        ],
        "create:++++++++ destroy:---!!!-!!---!!!-!!",
    );
    let inferred = pair(
        module(
            "double",
            include_str!("../../../spec/cases/modules/intrusive/double.nera"),
        ),
        "held",
        include_str!("../../../spec/cases/modules/intrusive/held.nera"),
    );
    check(
        inferred.frontend(),
        &[
            ("create", 0, 0),
            ("destroy", 0, 0),
            ("main", 0, 0),
            ("walk", 0, 0),
        ],
        "create:++++ destroy:-!-!!-!-!!",
    );
    let double = pair(
        module(
            "double",
            include_str!("../../../tests/support/double-explicit.nera"),
        ),
        "held",
        include_str!("../../../spec/cases/modules/intrusive/held.nera"),
    );
    check(
        double.frontend(),
        &[
            ("create", 2, 0),
            ("destroy", 0, 1),
            ("main", 0, 0),
            ("walk", 0, 0),
        ],
        "create:++++ destroy:-!-!!-!-!!",
    );
    for (client, written) in [
        (
            include_str!("../../../tests/support/found-explicit.nera"),
            1,
        ),
        (
            include_str!("../../../spec/cases/modules/intrusive/found.nera"),
            0,
        ),
    ] {
        let selected = pair(
            module(
                "search",
                include_str!("../../../spec/cases/modules/intrusive/search.nera"),
            ),
            "found",
            client,
        );
        check(
            selected.frontend(),
            &[
                ("create", 0, 0),
                ("destroy", 0, 0),
                ("main", 0, written),
                ("take", 6, 3),
                ("walk", 0, 0),
            ],
            "create:++++++ take:---++-++ main:-! destroy:-!-!-!!-!-!!",
        );
    }
    for (client, written) in [
        (
            include_str!("../../../tests/support/rehome-explicit.nera"),
            3,
        ),
        (
            include_str!("../../../spec/cases/modules/intrusive/rehome.nera"),
            0,
        ),
    ] {
        let move_node = pair(
            module(
                "relocate",
                include_str!("../../../spec/cases/modules/intrusive/relocate.nera"),
            ),
            "rehome",
            client,
        );
        check(
            move_node.frontend(),
            &[
                ("create", 0, 0),
                ("destroy", 0, 0),
                ("empty", 0, 0),
                ("insert", 3, 1),
                ("main", 0, written),
                ("take", 6, 3),
            ],
            "create:+++ empty:+ take:---++-++ main:- insert:-++ take:--++ destroy:-!-!! take:--++ main:-! destroy:-!!",
        );
    }
}

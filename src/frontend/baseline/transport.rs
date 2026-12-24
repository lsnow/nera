//! Explicit transport controls for the later inferred-transport comparison.
//! Count resolved source operations, not spellings, folded clauses or proof runs.
use super::*;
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
            HirStatementKind::AttachOwner { .. } => self.attach += 1,
            HirStatementKind::DetachOwner { .. } => self.detach += 1,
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
            I::PermissionAttach { .. } => '+',
            I::PermissionDetach { .. } => '-',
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
    let double = pair(
        module(
            "double",
            include_str!("../../../spec/cases/modules/intrusive/double.nera"),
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
    let move_node = pair(
        module(
            "relocate",
            include_str!("../../../spec/cases/modules/intrusive/relocate.nera"),
        ),
        "rehome",
        include_str!("../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    check(
        move_node.frontend(),
        &[
            ("create", 3, 0),
            ("destroy", 0, 1),
            ("empty", 1, 0),
            ("insert", 3, 1),
            ("main", 0, 3),
            ("take", 6, 3),
        ],
        "create:+++ empty:+ take:---++-++ main:- insert:-++ take:--++ destroy:-!-!! take:--++ main:-! destroy:-!!",
    );
}

use super::*;
use crate::{
    SourceFile, VirInstruction,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

#[test]
fn matching_list_and_node_do_not_make_an_expired_cursor_current() {
    let files = [
        (
            "list",
            include_str!("../../../../spec/cases/modules/intrusive/list.nera"),
        ),
        (
            "members",
            include_str!("../../../../spec/cases/modules/intrusive/members.nera"),
        ),
    ];
    let db = SourceDatabase::new(
        files
            .into_iter()
            .map(|(name, text)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
            })
            .collect(),
    )
    .unwrap();
    let s = CompilerSession::modules(db, Default::default(), "members::main").unwrap();
    let analysis = s.analyze("members").unwrap();
    let unit = analysis.frontend().vir().unwrap().resolve().unwrap();
    let program = unit.runtime();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = program
        .functions
        .iter()
        .find(|f| f.id == program.entry)
        .unwrap();
    let body = &report.functions()[&main.id];
    let block = &main.blocks[0];
    let states = body.cfg().blocks()[&block.id].instruction_states().unwrap();
    let mut token = None;
    let mut checked = 0;
    for (i, op) in block.instructions.iter().enumerate() {
        let VirInstruction::Call {
            target, arguments, ..
        } = &op.instruction
        else {
            continue;
        };
        let name = target.symbol.as_str();
        if !matches!(name, "list::peek_tail" | "list::remove_middle") {
            continue;
        }
        let callee = program.functions.iter().find(|f| f.name == name).unwrap();
        let signature = &program.abis.function(callee.id).unwrap().signature;
        let member = ResourceName::Input {
            parameter: signature.parameters()[1].parameter_slots()[0] as usize,
            payload_offsets: vec![],
        };
        let header = ResourceName::Input {
            parameter: signature.parameters()[0].parameter_slots()[0] as usize,
            payload_offsets: vec![0],
        };
        let state = &states[i - 1];
        let actual = |n: &ResourceName| resolve(state, arguments, n);
        let links = &report.functions()[&callee.id].summary().link_requirements;
        assert!(
            links
                .iter()
                .all(|f| f.holds(state, program.memory, &actual))
        );
        let current = actual(&member).unwrap();
        if name == "list::peek_tail" {
            token = Some(current);
            continue;
        }
        let expired = token.unwrap();
        assert_ne!(expired, current);
        assert!(live(state, expired) && live(state, current));
        // Replay the very same requirements on the very same pre-call heap,
        // substituting ONLY the earlier token. Both tokens name B in this
        // list. Only the actual header's active-token field distinguishes them.
        let old = |n: &ResourceName| {
            if *n == member {
                Some(expired)
            } else {
                actual(n)
            }
        };
        let mismatch = links
            .iter()
            .filter(|f| !f.holds(state, program.memory, &old))
            .collect::<Vec<_>>();
        assert_eq!(links.iter().filter(|f| f.source == member).count(), 2);
        let [failed] = mismatch.as_slice() else {
            panic!("{mismatch:?}")
        };
        assert_eq!(failed.source, header);
        assert_eq!(failed.range.start(), 16);
        assert_eq!(failed.target, LinkTarget::Base(member));
        assert!(live(&states[i], expired));
        assert_eq!(
            states[i].allocation(current).unwrap().liveness(),
            LivenessState::Dead
        );
        checked += 1;
    }
    assert_eq!(checked, 1);
}

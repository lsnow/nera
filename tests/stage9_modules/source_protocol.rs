//! No Rust Spec: every logical position and representation comes from source.
use super::*;
use nera::{
    predicate_logic::protocol::{Position, Role},
    verification::{
        PreviewFailure, TextReportMode, VerificationPreview, costs::SourceCost, render_text,
        verify_source, verify_unit,
    },
    verifier::proof::linear::{Action, Failure, Reason, Rule},
};
#[path = "source_protocol/cfg.rs"]
mod cfg;
const SRC: &str = include_str!("../support/source-protocol.nera");
fn edited(from: &str, to: &str) -> String {
    assert_eq!(SRC.matches(from).count(), 1);
    SRC.replace(from, to)
}
fn erased(s: &str) -> String {
    let start = s.find("protocol Gate").unwrap();
    let end = s.find("fn main").unwrap();
    format!("{}{}{}", &s[..start], " ".repeat(end - start), &s[end..])
}
fn preview(s: &str) -> VerificationPreview {
    verify_source(&SourceFile::from_text("local.nera", s), Default::default())
}
fn success(s: &str) -> VerificationPreview {
    let v = preview(s);
    assert!(
        v.is_checked(),
        "{}",
        render_text(&v, TextReportMode::Summary)
    );
    v
}
fn failed(v: &VerificationPreview) -> (u32, Failure) {
    assert!(!v.is_checked() && v.verification().is_none());
    let Some(PreviewFailure::Verification(VerificationError::Protocol {
        function,
        origin,
        error,
    })) = v.failure()
    else {
        panic!("{}", render_text(v, TextReportMode::Summary))
    };
    assert!(
        v.validated_unit()
            .unwrap()
            .as_unit()
            .source_map
            .source_span_for_origin(*origin)
            .is_some()
    );
    (function.get(), *error)
}
#[test]
fn derivations_use_actual_positions_and_all_exits_with_equal_carriers() {
    let v = success(SRC);
    let r = v.verification().unwrap();
    assert_eq!(v.counts().unwrap().total(), 500);
    assert!(r.trust_report().entries().is_empty());
    assert_eq!(r.functions().len(), 6);
    assert!(
        r.functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
    let report = r.local_protocol().unwrap();
    assert_eq!(
        report
            .implementation_exits()
            .iter()
            .map(|s| s.function().get())
            .collect::<Vec<_>>(),
        [1, 2, 2, 3, 4, 5]
    );
    let j = report.judgment();
    let steps = j.steps();
    assert_eq!(steps.len(), 14);
    assert_eq!(j.exits(), 1);
    let Rule::Move(t) = steps[3].rule else {
        panic!()
    };
    let Rule::Remove { take: u, .. } = steps[5].rule else {
        panic!()
    };
    assert_eq!(t.ticket, u.ticket);
    assert_eq!(
        (t.ticket.instance, t.ticket.issued, t.bound, u.bound),
        (0, 2, 2, 3)
    );
    let Rule::Remove { take: v2, .. } = steps[7].rule else {
        panic!()
    };
    let Rule::Remove { take: w, .. } = steps[8].rule else {
        panic!()
    };
    assert_eq!(
        (
            v2.ticket.instance,
            v2.ticket.issued,
            w.ticket.instance,
            w.ticket.issued
        ),
        (1, 4, 0, 6)
    );
    assert!(matches!(steps[9].objective.action, Action::Unpack { .. }));
    assert_eq!(steps[11].objective.action, Action::Free);
    assert_ne!(steps[2].objective.site, steps[6].objective.site);
    let text = render_text(&v, TextReportMode::Summary);
    assert!(text.contains("local protocol: implementation exits=6 linear steps=14"));
    let cost = SourceCost::parse(v.source().unwrap(), false).unwrap();
    assert_eq!(
        (cost.predicates, cost.contracts(), cost.annotation_lines),
        (2, 10, 9)
    );
    assert_eq!(
        (j.logic_steps(), cost.statements, cost.code_lines),
        (471, 31, 34)
    );
}
#[test]
fn renaming_reordering_and_non_boolean_encodings_are_not_protocol_rules() {
    let s = SRC
        .replace("Entity", "Door")
        .replace("Gate", "Session")
        .replace("Idle", "Down")
        .replace("Active", "Up")
        .replace("Claim", "Key")
        .replace("issue", "raise")
        .replace("transfer", "forward")
        .replace("redeem", "lower")
        .replace("close", "end_session")
        .replace("create", "begin_session")
        .replace("left", "other")
        .replace("cell", "subject")
        .replace("value:u64, busy:u64", "busy:u64, value:u64")
        .replace("busy", "status")
        .replace("status == 0", "status == 8")
        .replace("status == 1", "status == 3")
        .replace("status=0", "status=8")
        .replace("status=1", "status=3")
        .replace("Up(m) * Key(t)", "Key(t) * Up(m)")
        .replace(
            "raise(m:&mut Door, flag:bool)",
            "raise(flag:bool, m:&mut Door)",
        )
        .replace("raise(&mut *other,true)", "raise(true,&mut *other)")
        .replace("raise(&mut *other,false)", "raise(false,&mut *other)")
        .replace("raise(&mut *right,false)", "raise(false,&mut *right)");
    let v = success(&s);
    let unit = v.validated_unit().unwrap();
    let p = unit.as_unit().specs.protocol.as_ref().unwrap();
    assert_eq!(p.words, [8, 3]);
    assert_eq!(p.field.get(), 0);
    assert_eq!(p.operations[1].requires[0].position, Position::Parameter(1));
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}
#[test]
fn erasure_changes_only_spec_and_source_origins_not_runtime_or_abi() {
    let v = success(SRC);
    let raw = success(&erased(SRC));
    let checked = v.validated_unit().unwrap();
    let bare = raw.validated_unit().unwrap();
    let a = checked.as_unit();
    let b = bare.as_unit();
    assert!(raw.verification().unwrap().local_protocol().is_none());
    assert_eq!(a.memory, b.memory);
    // Six additional specification spans shift numeric origin IDs. Check
    // each reference against its original source before renumbering it.
    let relocate = |from: &mut VirOriginId, to: VirOriginId| {
        let x = a.source_map.source_span_for_origin(*from).unwrap();
        assert_eq!(Some(x), b.source_map.source_span_for_origin(to));
        *from = to;
    };
    let mut regions = a.borrows.regions().to_vec();
    for (x, y) in regions.iter_mut().zip(b.borrows.regions()) {
        relocate(&mut x.source_origin, y.source_origin);
    }
    let mut constraints = a.borrows.constraints().to_vec();
    for (x, y) in constraints.iter_mut().zip(b.borrows.constraints()) {
        relocate(&mut x.source_origin, y.source_origin);
    }
    assert_eq!(
        VirBorrowEnvironment::from_tables(regions, constraints),
        b.borrows
    );
    let mut rt = a.runtime.clone();
    for f in &mut rt.functions {
        for block in &mut f.blocks {
            for (i, inst) in block.instructions.iter_mut().enumerate() {
                if let VirInstruction::LoanBegin { effect, .. }
                | VirInstruction::LoanEnd { effect } = &mut inst.instruction
                {
                    let site = VirLocation::Instruction {
                        function: f.id,
                        block: block.id,
                        ordinal: i as u64,
                    };
                    assert_eq!(
                        a.source_map.source_span(site),
                        b.source_map.source_span(site)
                    );
                    assert_eq!(effect.origin, a.source_map.origin_at(site).unwrap().id);
                    relocate(&mut effect.origin, b.source_map.origin_at(site).unwrap().id);
                }
            }
        }
    }
    assert_eq!(rt, b.runtime);
    let x = interpret(checked.resolve().unwrap().runtime()).unwrap();
    let y = interpret(bare.resolve().unwrap().runtime()).unwrap();
    assert_eq!(x.values(), [VirRuntimeValue::U64(42)]);
    assert_eq!(x, y);
    assert_eq!(x.steps(), 116);
}
#[test]
fn representation_and_formal_origins_survive_lowering_and_raw_tables_are_revalidated() {
    let out = analyze(&SourceFile::from_text("local.nera", SRC));
    let h = out.hir().unwrap();
    let p = h.specs().protocol.as_ref().unwrap();
    let unit = out.vir().unwrap().as_unit();
    let q = unit.specs.protocol.as_ref().unwrap();
    assert_eq!(h.version(), HirVersion::V71);
    assert_eq!(unit.version, VirUnitVersion::V75);
    assert_eq!(
        unit.source_map
            .source_span_for_origin(q.origin)
            .unwrap()
            .span,
        p.origin
    );
    assert_eq!(p.operations.len(), 5);
    for (a, b) in p.operations.iter().zip(&q.operations) {
        let span = unit
            .source_map
            .source_span_for_origin(b.origin)
            .unwrap()
            .span;
        assert_eq!(a.origin, span);
        assert_eq!(a.function.get(), b.function.get());
        assert_eq!(a.requires, b.requires);
        assert_eq!(a.ensures, b.ensures);
        assert!(SRC[span.start()..span.end()].starts_with(&format!(
            "fn {}",
            h.function_by_id(a.function).unwrap().name
        )));
    }
    assert!(unit.stable_dump().contains("protocol Protocol"));
    for n in 0..7 {
        let mut broken = unit.clone();
        let p = broken.specs.protocol.as_mut().unwrap();
        match n {
            0 => p.operations[1].requires[0].position = Position::Parameter(1),
            1 => p.operations[1].ensures[1].role = Role::Registered,
            2 => p.operations[3].function = p.operations[2].function,
            3 => p.words[0] = p.words[1],
            4 => p.operations[2].origin = p.operations[1].origin,
            5 => p.field = VirFieldId::new(u32::MAX),
            _ => p.operations[2].requires[0].position = Position::Result,
        }
        assert!(broken.validate().is_err(), "{n}");
    }
    let mut wrong = unit.clone();
    wrong.specs.protocol.as_mut().unwrap().words[1] = 9;
    wrong.validate().unwrap();
    assert_eq!(failed(&verify_unit(wrong, Default::default())).0, 2);
}
#[test]
fn no_public_opening_ghost_control_wrong_position_or_copied_claim() {
    for (a, z) in [
        ("protocol Gate", "pub protocol Gate"),
        ("fn issue(m:", "pub fn issue(m:"),
        (
            "let u=transfer(t);",
            "unfold Active(left); let u=transfer(t);",
        ),
        ("let u=transfer(t);", "let duplicate=t; let u=transfer(t);"),
        ("return t;", "let dup=t; return t;"),
        (
            "let u=transfer(t);",
            "let u=transfer(t); let extra=transfer(t);",
        ),
        ("left,u);", "left,t);"),
        ("left,w);", "left,u);"),
        ("let u=transfer(t);", "let u=transfer(7);"),
        (
            "Idle(m); ensures Active(m)",
            "Idle(flag); ensures Active(m)",
        ),
        (
            "Active(m) * Claim(result)",
            "Active(m) * Claim(result) * Claim(result)",
        ),
        ("Claim(t); ensures Idle(m)", "Claim(m); ensures Idle(m)"),
        ("cell.busy == 1", "cell.value == 1"),
        ("cell.busy == 1", "cell.busy == 0"),
        ("if flag", "if Active"),
        ("if flag", "if cell.busy == 0"),
        ("let answer=x.value+y.value;", "let answer=Claim;"),
    ] {
        let v = preview(&edited(a, z));
        assert!(
            v.validated_unit().is_none() && !v.is_checked() && !v.frontend_issues().is_empty(),
            "{z}"
        );
    }
}
#[test]
fn safe_physical_variants_still_fail_the_declared_linear_contract() {
    for (a, z, f, expected) in [
        (
            "else { m.busy=1;",
            "else { m.busy=0;",
            2,
            Reason::Representation,
        ),
        ("else { m.busy=1;", "else {", 2, Reason::Representation),
        (
            "else { m.busy=1;",
            "else { m.busy=1; m.busy=1;",
            2,
            Reason::Effect,
        ),
        ("else { m.busy=1;", "else { m.value=1;", 2, Reason::Effect),
        ("return t;", "return 7;", 3, Reason::Stale),
        ("a.busy=0;", "a.busy=1;", 0, Reason::Representation),
        ("left,u);", "right,u);", 0, Reason::Instance),
        (
            "let v=issue(&mut *right,false);",
            "let v=issue(&mut *left,false);",
            0,
            Reason::Occupied,
        ),
        (
            "let u=transfer(t);",
            "left.busy=0; let u=transfer(t);",
            0,
            Reason::Effect,
        ),
        (
            "let r=redeem(&mut *left,u);",
            "let old=close(left); let again=create(old); let r=redeem(&mut *again,u);",
            0,
            Reason::Outstanding,
        ),
    ] {
        let mut s = edited(a, z);
        if z.starts_with("let old=") {
            s = s
                .replace("let w=issue(&mut *left", "let w=issue(&mut *again")
                .replace("left,w);", "again,w);")
                .replace("let x=close(left)", "let x=close(again)");
        }
        success(&erased(&s));
        let (id, why) = failed(&preview(&s));
        assert_eq!(id, f, "{z}");
        assert!(
            matches!(why,Failure::Step{reason,..} if reason==expected),
            "{z}: {why:?}"
        );
    }
}

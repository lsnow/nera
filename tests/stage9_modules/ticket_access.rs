//! Compare actual guarded payload loads with the external coordinate protocol.
use super::transitions::id;
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, costs::measure},
    verifier::ticket_access::{Error as E, Guard, Slot, Spec, check},
};

fn get(v: &VerificationPreview) -> VirFunctionId {
    id(v, "pool::get")
}
fn spec(v: &VerificationPreview) -> Spec {
    let r = v.validated_unit().unwrap().runtime();
    let abi = &r.abis.function(get(v)).unwrap().signature;
    let VirAbiValue::Pointer { pointee, .. } = abi.parameters()[0].value() else {
        panic!()
    };
    let VirAbiValue::IndirectAggregate { access } = abi.parameters()[1].value() else {
        panic!()
    };
    let fields = |ty| match r.memory.kind(ty).unwrap() {
        VirMemoryTypeKind::Struct { fields } => fields,
        _ => panic!(),
    };
    let p = fields(pointee.ty);
    let t = fields(access.ty);
    Spec {
        origin: t[0],
        index: t[1],
        generation: t[2],
        anchor: p[0],
        initialized: p[6],
        payload: p[7],
        occupied: 3,
        slots: vec![
            Slot {
                occupancy: p[2],
                generation: p[4],
            },
            Slot {
                occupancy: p[3],
                generation: p[5],
            },
        ],
    }
}
fn preview(lib: &str) -> VerificationPreview {
    let v = CompilerSession::modules(
        db(&[("pool", lib), ("handles", HANDLES)]),
        Default::default(),
        "handles::main",
    )
    .unwrap()
    .verify("handles")
    .unwrap();
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    v
}

fn edit_get(from: &str, to: &str) -> String {
    let (prefix, tail) = POOL.split_once("pub fn get(").unwrap();
    let (body, suffix) = tail.split_once("fn live(").unwrap();
    assert!(body.contains(from));
    format!(
        "{prefix}pub fn get({}fn live({suffix}",
        body.replacen(from, to, 1)
    )
}

#[test]
fn safe_readers_can_still_consult_the_wrong_slot_stamp_or_origin() {
    for (from, to, guard, answer) in [
        (
            "t.origin==&raw mut p.anchor",
            "t.origin==&raw mut p.gen0",
            Guard::Origin,
            0,
        ),
        (
            "let current=p.gen0;",
            "let current=p.gen1;",
            Guard::Generation,
            0,
        ),
        ("let v=p.slots[1];", "let v=p.slots[0];", Guard::Index, 24),
    ] {
        let text = edit_get(from, to);
        let v = preview(&text);
        let f = get(&v);
        let r = check(&v, f, &spec(&v), &mut LogicBudget::default());
        let Err(E::Missing(
            VirLocation::Instruction {
                function,
                block,
                ordinal,
            },
            reason,
        )) = r
        else {
            panic!("{from}: {r:?}")
        };
        assert_eq!((function, reason), (f, guard));
        let runtime = v.validated_unit().unwrap().runtime();
        let b = runtime
            .functions
            .iter()
            .find(|x| x.id == f)
            .unwrap()
            .blocks
            .iter()
            .find(|x| x.id == block)
            .unwrap();
        assert!(matches!(
            b.instructions[ordinal as usize].instruction,
            VirInstruction::Load { .. }
        ));
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(answer)],
            "{from}"
        );
    }
}

#[test]
fn checking_after_the_load_is_too_late_even_when_the_result_is_discarded() {
    // A comparison on just one predecessor is not a fact at the join.
    for (condition, guard) in [
        ("current==generation", Guard::Generation),
        ("p.next0==3usize", Guard::Occupancy),
    ] {
        let branch = format!("if {condition} {{");
        let early = edit_get(
            &branch,
            &format!(
                "{branch} let seen=true; }} if p.initialized_count>0usize {{ let unused=p.slots[0]; }} {branch}"
            ),
        );
        let v = preview(&early);
        let result = check(&v, get(&v), &spec(&v), &mut LogicBudget::default());
        assert!(
            matches!(result,Err(E::Missing(_,g)) if g==guard),
            "{condition}: {result:?}"
        );
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
    let swapped = edit_get(
        "if current==generation {",
        "let unused=true; if generation==current {",
    );
    let v = preview(&swapped);
    let reads = check(&v, get(&v), &spec(&v), &mut LogicBudget::default())
        .unwrap()
        .reads;
    assert_eq!(reads.len(), 2);
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn each_payload_load_is_guarded_before_the_read_and_only_uses_the_receiver_loan() {
    let signed = provider("pool", POOL);
    let consumer = caller("handles", HANDLES, "main")
        .verify_caller("handles", &[signed.root()])
        .unwrap();
    let session = CompilerSession::modules(
        db(&[("pool", POOL), ("handles", HANDLES)]),
        Default::default(),
        "handles::main",
    )
    .unwrap();
    let linked = session
        .link_application(&consumer, &[], &[&signed])
        .unwrap();
    let v = linked.preview();
    let f = get(v);
    let schema = spec(v);
    let (r, cost) = measure(|| check(v, f, &schema, &mut LogicBudget::default()).unwrap());
    assert_eq!(cost.programs, 0);
    eprintln!("ticket reads {r:?}");
    assert_eq!(r.reads.len(), 2);
    assert_eq!(r.reads[0].loan, r.reads[1].loan);
    for (i, read) in r.reads.iter().enumerate() {
        assert_eq!(read.slot, i as u64);
        assert_eq!(
            read.range,
            ByteRange::from_start_and_length(56 + read.slot * 8, 8).unwrap()
        );
    }
    let program = v.validated_unit().unwrap().resolve().unwrap();
    let run = interpret(program.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let mut loads = vec![];
    let entry = program
        .runtime()
        .functions
        .iter()
        .find(|x| x.id == f)
        .unwrap()
        .entry;
    for event in run.trace().iter().filter(|e| e.function == f) {
        let VirTracePoint::Instruction(ordinal) = event.point else {
            continue;
        };
        if event.block == entry && ordinal == 0 {
            loads.push(vec![]);
        }
        for read in &r.reads {
            if read.site
                == (VirLocation::Instruction {
                    function: f,
                    block: event.block,
                    ordinal,
                })
            {
                loads.last_mut().unwrap().push(read.slot);
            }
        }
    }
    // Same address and slot, stale generation. No read, not a read followed by masking.
    assert_eq!(loads, [vec![1], vec![0], vec![], vec![0]]);
    for (n, expected) in [
        (r.logic_steps - 1, Err(E::Budget)),
        (r.logic_steps, Ok(r.clone())),
    ] {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
        assert_eq!(check(v, f, &schema, &mut b), expected);
    }
    let mut bad = schema.clone();
    bad.slots[0].generation = bad.slots[1].generation;
    assert_eq!(
        check(v, f, &bad, &mut LogicBudget::default()),
        Err(E::Schema)
    );
    bad = schema.clone();
    bad.slots.pop();
    assert_eq!(
        check(v, f, &bad, &mut LogicBudget::default()),
        Err(E::Schema)
    );
    bad = schema.clone();
    bad.occupied = 4;
    assert!(matches!(
        check(v, f, &bad, &mut LogicBudget::default()),
        Err(E::Missing(_, Guard::Occupancy))
    ));
}

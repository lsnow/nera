use nera::*;

pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-successor.nera");

// Feed the actual raw result back into the next owner ABI pointer slot.
// Keep the independent permission moves, signatures and proof actions intact.
pub fn threaded() -> ValidatedVirUnit {
    let output = analyze(&SourceFile::from_text("successor.nera", SOURCE));
    let mut unit = output.vir().unwrap().as_unit().clone();
    let mut link = None;
    let mut changes = 0;
    for op in &mut unit.runtime.functions[0].blocks[0].instructions {
        if let VirInstruction::Call {
            arguments, results, ..
        } = &mut op.instruction
        {
            if let Some(pointer) = link {
                assert_ne!(arguments[0], pointer);
                arguments[0] = pointer;
                changes += 1;
            }
            link = Some(results[0].id);
        }
    }
    assert_eq!(changes, 2);
    unit.into_validated().unwrap()
}

pub fn endpoint() -> String {
    let (decl, rest) = SOURCE.split_once("fn main()->u64 {").unwrap();
    let (_, leaf) = rest.split_once("fn advance(").unwrap();
    format!(
        "{decl}fn main()->u64 {{
        let empty=alloc<Node>(1); let end=&raw mut *empty;
        fold Segment(empty,empty,empty,empty);
        let stop=advance(empty,end,end,end);
        assert stop==end;
        return 42;
    }}\nfn advance({leaf}"
    )
}

// Included by the ledger and native tests. Change only runtime pointer
// operands. The original proof actions and permission moves remain intact.
pub fn handoff_unit() -> ValidatedVirUnit {
    use VirInstruction as I;
    let source = include_str!("../../spec/cases/verify/intrusive-handoff.nera");
    let output = analyze(&SourceFile::from_text("handoff.nera", source));
    let mut unit = output.vir().unwrap().as_unit().clone();
    let mut previous = None;
    let mut saved = None;
    let mut replacements = 0;
    for op in &mut unit.runtime.functions[0].blocks[0].instructions {
        match &mut op.instruction {
            I::FieldAddress { base, .. } | I::ObjectDrop { pointer: base, .. } => {
                if let Some(id) = previous {
                    assert_ne!(*base, id);
                    *base = id;
                    replacements += 1;
                }
            }
            I::Load { result, .. } => saved = Some(result.id),
            I::Free { pointer, .. } => {
                if let Some(id) = previous {
                    assert_ne!(*pointer, id);
                    *pointer = id;
                    replacements += 1;
                }
                previous = Some(saved.take().unwrap());
            }
            _ => {}
        }
    }
    assert_eq!(replacements, 6);
    unit.into_validated().unwrap()
}

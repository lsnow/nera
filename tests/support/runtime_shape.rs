use nera::{ByteSpan, RuntimeVirProgram, VirInstruction, VirOriginId};

// Added clauses renumber proof origins. Normalize only the source-map index
// at the same instruction and spans, never loan IDs, operands or ABI slots.
pub fn normalize(mut r: RuntimeVirProgram) -> RuntimeVirProgram {
    for f in &mut r.functions {
        f.source_span = ByteSpan::empty();
        for b in &mut f.blocks {
            b.source_span = ByteSpan::empty();
            b.terminator.source_span = ByteSpan::empty();
            for (index, i) in b.instructions.iter_mut().enumerate() {
                i.source_span = ByteSpan::empty();
                let origin = VirOriginId::new(index as u32);
                match &mut i.instruction {
                    VirInstruction::LoanBegin { effect, .. }
                    | VirInstruction::LoanBeginChecked { effect, .. }
                    | VirInstruction::LoanAliasShared { effect, .. }
                    | VirInstruction::LoanReborrow { effect, .. }
                    | VirInstruction::LoanEnd { effect } => effect.origin = origin,
                    VirInstruction::LoanAliasAuthority { effect, .. }
                    | VirInstruction::LoanReborrowAuthority { effect, .. }
                    | VirInstruction::LoanEndAuthority { effect } => effect.origin = origin,
                    _ => {}
                }
            }
        }
    }
    r
}

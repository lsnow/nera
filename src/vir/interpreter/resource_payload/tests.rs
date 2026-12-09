//! Execute actual admitted instructions before mutating the runtime shadow.
//! No resource state, predicate table or verifier proof is supplied here.
use super::*;

struct Fixture {
    unit: crate::ValidatedVirUnit,
    interpreter: Interpreter,
    frame: BlockFrame,
    locals: Vec<u64>,
    loans: RuntimeLoanShadow,
    next: usize,
}
impl Fixture {
    fn new(drop_pair: bool) -> Self {
        let suffix = if drop_pair {
            "free(first); return 0;"
        } else {
            "let second=alloc<Pair>(1); *second=*first; let owner=second.left;
             free(owner); free(first); free(second); return 0;"
        };
        let source = crate::SourceFile::from_text(
            "concrete-node-owner.nera",
            format!(
                "struct Node {{ value:u64,next:ptr<Node>, }}
             struct Pair {{ left:Own<Node>,right:Own<Node>, }}
             fn main()->u64 {{
                 let a=alloc<Node>(1); let b=alloc<Node>(1);
                 a.value=20; b.value=22; a.next=&raw mut *b; b.next=&raw mut *a;
                 let first=alloc<Pair>(1); first.left=a; first.right=b; {suffix}
             }}"
            ),
        );
        let output = crate::analyze(&source);
        let unit = output
            .vir()
            .expect("ordinary owner program admitted")
            .clone();
        let block = &unit.as_unit().runtime.functions[0].blocks[0];
        let frame = BlockFrame::new(block, vec![], block.source_span).unwrap();
        Self {
            unit,
            interpreter: Interpreter::new(VirInterpreterConfig::default()),
            frame,
            locals: vec![],
            loans: RuntimeLoanShadow::new(0),
            next: 0,
        }
    }
    fn current(&self) -> &SpannedVirInstruction {
        &self.unit.as_unit().runtime.functions[0].blocks[0].instructions[self.next]
    }
    fn step(&mut self) -> Result<(), VirExecutionError> {
        let instruction = self.current().clone();
        self.interpreter.execute_instruction(
            self.unit.runtime(),
            &mut self.frame,
            &mut self.locals,
            &mut self.loans,
            &instruction,
        )?;
        self.next += 1;
        Ok(())
    }
    fn until(&mut self, predicate: impl Fn(&VirInstruction) -> bool) {
        while !predicate(&self.current().instruction) {
            self.step().unwrap();
        }
    }
    fn finish(&mut self) {
        while self.next
            < self.unit.as_unit().runtime.functions[0].blocks[0]
                .instructions
                .len()
        {
            self.step().unwrap();
        }
    }
    fn stored(&self) -> (u64, Vec<RuntimeResourcePayloadKey>) {
        self.interpreter
            .allocations
            .iter()
            .find_map(|(id, a)| {
                (a.resource_payloads.len() == 2)
                    .then(|| (*id, a.resource_payloads.keys().copied().collect()))
            })
            .expect("two real owner carriers")
    }
    fn snapshot(&self) -> String {
        // Includes bytes, raw shadows, owner payloads, liveness and old SSA use.
        format!(
            "{:?}/{:?}/{:?}/{:?}",
            self.interpreter.allocations,
            self.frame.values,
            self.frame.consumed_permissions,
            self.frame.loan_authorities
        )
    }
}

#[test]
fn concrete_node_owners_move_take_and_drop_without_following_raw_cycles() {
    for drop_pair in [false, true] {
        let mut f = Fixture::new(drop_pair);
        let resolved = f.unit.resolve().unwrap();
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            &[VirRuntimeValue::U64(0)]
        );
        f.finish();
        let heaps: Vec<_> = f
            .interpreter
            .allocations
            .values()
            .filter(|a| matches!(a.kind, RuntimeAllocationKind::Heap))
            .collect();
        assert_eq!(heaps.len(), if drop_pair { 3 } else { 4 });
        assert!(
            heaps
                .iter()
                .all(|a| !a.live && a.resource_payloads.is_empty())
        );
        // A raw cycle never creates a third owner or follows a freed neighbour.
        assert!(
            f.interpreter
                .allocations
                .values()
                .any(|a| !a.raw_payloads.is_empty())
        );
    }
}

#[test]
fn taking_an_owner_rechecks_lifetime_type_and_complete_authority_before_consumption() {
    for mutation in 0..6 {
        let mut f = Fixture::new(false);
        f.until(|i| matches!(i, VirInstruction::ResourceTake { .. }));
        let (carrier, keys) = f.stored();
        let payload = &mut f
            .interpreter
            .allocations
            .get_mut(&carrier)
            .unwrap()
            .resource_payloads
            .get_mut(&keys[0])
            .unwrap();
        let owner = payload.pointer.allocation;
        let expected = match mutation {
            0 => {
                f.interpreter.allocations.get_mut(&owner).unwrap().live = false;
                VirExecutionErrorKind::UseAfterFree { allocation: owner }
            }
            1 => {
                let expected = payload.pointer.access;
                payload.pointer.access = VirMemoryAccess::core_u64();
                VirExecutionErrorKind::AddressTypeMismatch {
                    found: payload.pointer.access,
                    expected,
                }
            }
            _ => {
                match mutation {
                    2 => payload.permission.end_bytes -= 1,
                    3 => payload.permission.can_free_when_complete = false,
                    4 => payload.permission.allocation = carrier,
                    _ => payload.pointer.offset_bytes = 1,
                }
                VirExecutionErrorKind::InvalidFree {
                    allocation: owner,
                    offset_bytes: payload.pointer.offset_bytes,
                }
            }
        };
        let before = f.snapshot();
        let span = f.current().source_span;
        let failure = f.step().unwrap_err();
        assert_eq!(failure.kind(), &expected, "mutation {mutation}");
        assert_eq!(failure.source_span(), span);
        assert_eq!(
            f.snapshot(),
            before,
            "failed take must retain the actual payload"
        );
    }
}

#[test]
fn moving_a_carrier_rejects_dead_or_duplicate_owners_before_touching_either_object() {
    for duplicate in [false, true] {
        let mut f = Fixture::new(false);
        f.until(|i| matches!(i, VirInstruction::ObjectTransfer { .. }));
        let (carrier, keys) = f.stored();
        let payload = f.interpreter.allocations[&carrier].resource_payloads[&keys[0]];
        let owner = payload.pointer.allocation;
        let expected = if duplicate {
            f.interpreter
                .allocations
                .get_mut(&carrier)
                .unwrap()
                .resource_payloads
                .insert(keys[1], payload);
            VirExecutionErrorKind::DuplicateOwnedPayload { allocation: owner }
        } else {
            f.interpreter.allocations.get_mut(&owner).unwrap().live = false;
            VirExecutionErrorKind::UseAfterFree { allocation: owner }
        };
        let before = f.snapshot();
        assert_eq!(f.step().unwrap_err().kind(), &expected);
        assert_eq!(f.snapshot(), before);
    }
}

#[test]
fn drop_preflights_all_present_owner_carriers_before_freeing_the_first_child() {
    for duplicate in [false, true] {
        let mut f = Fixture::new(true);
        // Field assignment may first drop an empty destination. Reach the
        // actual owning Pair drop only after both owners have been stored.
        for _ in 0..2 {
            f.until(|i| matches!(i, VirInstruction::ResourceInitialize { .. }));
            f.step().unwrap();
        }
        f.until(|i| matches!(i, VirInstruction::ObjectDrop { .. }));
        let (carrier, keys) = f.stored();
        let first = f.interpreter.allocations[&carrier].resource_payloads[&keys[0]];
        let second = f.interpreter.allocations[&carrier].resource_payloads[&keys[1]];
        let expected = if duplicate {
            f.interpreter
                .allocations
                .get_mut(&carrier)
                .unwrap()
                .resource_payloads
                .insert(keys[1], first);
            VirExecutionErrorKind::DuplicateOwnedPayload {
                allocation: first.pointer.allocation,
            }
        } else {
            f.interpreter
                .allocations
                .get_mut(&second.pointer.allocation)
                .unwrap()
                .live = false;
            VirExecutionErrorKind::UseAfterFree {
                allocation: second.pointer.allocation,
            }
        };
        let before = f.snapshot();
        assert_eq!(f.step().unwrap_err().kind(), &expected);
        assert_eq!(f.snapshot(), before);
        assert!(f.interpreter.allocations[&first.pointer.allocation].live);
    }
}

#[test]
fn storing_an_owner_consumes_the_old_ssa_permission_even_when_raw_links_survive() {
    let mut f = Fixture::new(false);
    f.until(|i| matches!(i, VirInstruction::ResourceInitialize { .. }));
    let VirInstruction::ResourceInitialize {
        value_permission, ..
    } = f.current().instruction
    else {
        panic!()
    };
    f.step().unwrap();
    assert_eq!(
        f.frame
            .permission(value_permission, ByteSpan::empty())
            .unwrap_err()
            .kind(),
        &VirExecutionErrorKind::PermissionAlreadyConsumed(value_permission)
    );
    f.finish();
}

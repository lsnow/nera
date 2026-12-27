use super::*;
use crate::predicate_logic::sets::{Fact, Rule};
use crate::{SourceFile, verification::verify_source};
use LogicError::{MissingWitness, StaleInstance, Unproved};
use Place::{Independent, Set};
const ONE: &str = "struct Node { key:u64, } fn main()->u64 { let x=alloc<Node>(1); x.key=42; let n=x.key; free(x); return n; }";

#[test]
fn both_general_laws_require_the_fixed_premise_and_the_exact_separating_product() {
    let b = &mut LogicBudget::default();
    for direction in [Direction::Insert, Direction::Take] {
        let (law, d) = Law::propose("Node", direction, b).unwrap();
        assert!(matches!(
            (direction, law.premise()),
            (Direction::Insert, Fact::Disjoint(..)) | (Direction::Take, Fact::Member(..))
        ));
        let theorem = law.replay(&d, b).unwrap();
        for mask in 0..16 {
            let mut whole: BTreeSet<_> = (0..4).filter(|i| mask & (1 << i) != 0).collect();
            let rest = whole.clone();
            whole.insert(4);
            theorem.compare(&rest, 4, &whole, b).unwrap();
            assert_eq!(theorem.compare(&rest, 5, &whole, b), Err(Unproved));
            assert_eq!(theorem.compare(&whole, 4, &whole, b), Err(Unproved));
        }
        for i in 0..d.steps.len() {
            let mut short = d.clone();
            short.steps.remove(i);
            assert!(law.replay(&short, b).is_err());
        }
        for i in 0..d.linear.len() {
            let mut short = d.clone();
            short.linear.remove(i);
            assert!(law.replay(&short, b).is_err());
        }
        let mut duplicate = d.clone();
        duplicate.linear.push(Regroup::Unpack);
        assert!(law.replay(&duplicate, b).is_err());
        let mut bad = d.clone();
        bad.steps[0].rule = Rule::Given(1);
        assert_eq!(law.replay(&bad, b).unwrap_err(), Unproved);
        let mut bad = d.clone();
        bad.inputs.clear();
        assert_eq!(law.replay(&bad, b).unwrap_err(), MissingWitness);
        let mut bad = d.clone();
        bad.outputs.push(d.outputs[0]);
        assert_eq!(law.replay(&bad, b).unwrap_err(), MissingWitness);
        let (_, foreign) = Law::propose("Node", direction, b).unwrap();
        let mut bad = d.clone();
        bad.steps[0] = foreign.steps[0];
        assert_eq!(law.replay(&bad, b).unwrap_err(), StaleInstance);
        let mut bad = d.clone();
        bad.steps[bad.count].fact = bad.steps[bad.subset].fact;
        assert_eq!(law.replay(&bad, b).unwrap_err(), Unproved);
        let mut bad = d.clone();
        bad.recovery = d.member;
        assert_eq!(law.replay(&bad, b).unwrap_err(), Unproved);
    }
}

// Repeat the same verified local lifetime, not a loop-induction argument.
// Each pass obtains a real owner and consumes it at the actual Free. The
// simulated machine allocator independently reuses a single address.
#[test]
fn same_site_machine_address_and_revision_cannot_resurrect_an_old_selection() {
    let v = verify_source(&SourceFile::from_text("one.nera", ONE), Default::default());
    assert!(v.is_checked());
    let runtime = v.validated_unit().unwrap().runtime();
    let f = runtime.functions[0].id;
    let t = LocalTrace::get(&v, f).unwrap();
    let mut audit = Audit::new(Scope::new().unwrap());
    let mut resident = BTreeMap::new();
    let address = 0x1000;
    let b = &mut LogicBudget::default();
    for _ in 0..8 {
        let mut p = Partition::default();
        let mut state = t.entry;
        for (i, (op, after)) in t.block.instructions.iter().zip(t.states).enumerate() {
            let site = VirLocation::Instruction {
                function: f,
                block: t.block.id,
                ordinal: i as u64,
            };
            if matches!(op.instruction, I::Load { .. }) {
                let (id, _, claim) = p.rows().next().unwrap();
                let x = audit.ids.current(id).unwrap();
                assert_eq!(audit.ids.acquire(id), Err(E::Symbolic(StaleInstance)));
                for (from, to, revision) in [(Independent, Set(3), 0), (Set(3), Independent, 1)] {
                    let c = Change {
                        before: site,
                        from,
                        to,
                        owners: vec![Claim { revision, ..claim }],
                    };
                    audit.change(&mut p, state, t.memory, &c, b).unwrap();
                }
                let last = audit.witnesses.transfers.last().unwrap();
                assert_eq!(last.object, x);
                assert_eq!(last.revision, 2);
                for (_, retired) in &audit.witnesses.retired {
                    assert_ne!(*retired, x)
                }
            }
            if let Some(e) = p
                .step(t.memory, site, &op.instruction, state, after)
                .unwrap()
            {
                audit.observe(site, &op.instruction, &e, b).unwrap();
                match e {
                    Event::Acquired { id, .. } => assert_eq!(
                        resident.insert(address, audit.ids.current(id).unwrap()),
                        None
                    ),
                    Event::Released { id, .. } => {
                        assert!(audit.ids.current(id).is_err());
                        assert_eq!(
                            resident.remove(&address),
                            Some(audit.witnesses.retired.last().unwrap().1)
                        );
                    }
                    _ => {}
                }
            }
            state = after;
        }
        p.finish(state).unwrap();
    }
    assert_eq!(audit.witnesses.births.len(), 8);
    assert_eq!(audit.witnesses.transfers.len(), 16);
    assert_eq!(audit.ids.next, 8);
    let old = audit.witnesses.transfers[1];
    let new = audit.witnesses.transfers[15];
    assert_ne!(old.object, new.object);
    assert_eq!(
        Transfer {
            object: new.object,
            ..old
        },
        new
    );
    audit.ids.next = u64::MAX;
    assert_eq!(
        audit.ids.acquire(audit.witnesses.births[0].allocation),
        Err(E::Symbolic(LogicError::Overflow))
    );
    assert!(audit.ids.live.is_empty());
}

#[test]
fn membership_without_current_authority_or_the_last_budget_unit_cannot_open_a_pool() {
    let v = verify_source(&SourceFile::from_text("one.nera", ONE), Default::default());
    let f = v.validated_unit().unwrap().runtime().functions[0].id;
    let t = LocalTrace::get(&v, f).unwrap();
    let mut state = t.entry;
    let mut p = Partition::default();
    let mut audit = Audit::new(Scope::new().unwrap());
    let b = &mut LogicBudget::default();
    for (i, (op, after)) in t.block.instructions.iter().zip(t.states).enumerate() {
        let site = VirLocation::Instruction {
            function: f,
            block: t.block.id,
            ordinal: i as u64,
        };
        if matches!(op.instruction, I::Load { .. }) {
            let (id, _, claim) = p.rows().next().unwrap();
            let mut c = Change {
                before: site,
                from: Independent,
                to: Set(5),
                owners: vec![claim],
            };
            audit.change(&mut p, state, t.memory, &c, b).unwrap();
            c.from = Set(5);
            c.to = Independent;
            c.owners[0] = p.member(id).unwrap().claim;
            let old = p.clone();
            let witnesses = audit.witnesses.clone();
            let mut missing = state.clone();
            let Some(AbstractValue::Permission(perm)) = missing.value_mut(claim.binding.permission)
            else {
                panic!()
            };
            perm.mark_consumed();
            assert!(
                matches!(audit.change(&mut p,&missing,t.memory,&c,b),Err(E::Owner(at,x,_)) if at==site && x==id)
            );
            assert_eq!(p, old);
            assert_eq!(audit.witnesses, witnesses);
            let mut probe = Audit {
                ids: Identities {
                    scope: audit.ids.scope,
                    next: audit.ids.next,
                    live: audit.ids.live.clone(),
                },
                witnesses: witnesses.clone(),
            };
            let start = b.remaining();
            probe
                .change(&mut p.clone(), state, t.memory, &c, b)
                .unwrap();
            let cost = start - b.remaining();
            b.charge(b.remaining() - cost + 1).unwrap();
            assert_eq!(audit.change(&mut p, state, t.memory, &c, b), Err(E::Budget));
            assert_eq!(b.remaining(), 0);
            assert_eq!(p, old);
            assert_eq!(audit.witnesses, witnesses);
            return;
        }
        if let Some(e) = p
            .step(t.memory, site, &op.instruction, state, after)
            .unwrap()
        {
            audit.observe(site, &op.instruction, &e, b).unwrap();
        }
        state = after;
    }
    panic!("no read")
}

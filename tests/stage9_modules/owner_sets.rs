//! Same heap objects and link edits, two different ownership structures.
use super::*;
use AbstractAllocationId as Id;
use Place::{Independent as Loose, Set};
use VirInstruction as I;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, costs::measure, verify_source},
    verifier::{
        PredicateBinding,
        owner_sets::{Address, Change, Claim, Error as E, Event, Place, Report, check},
        resource_steps::{Plan, ReplayError, Rule, propose, replay},
    },
};
const FLAT: &str = include_str!("../support/owner-sets.nera");
const TREE: &str = include_str!("../../spec/cases/verify/intrusive-compose.nera");
#[path = "owner_sets/access.rs"]
mod access;
#[path = "../support/chain_reverse.rs"]
mod chain_reverse;
#[path = "owner_sets/chains.rs"]
mod chains;
#[path = "owner_sets/graph.rs"]
mod graph;
#[path = "owner_sets/induction.rs"]
mod induction;
#[path = "owner_sets/multi.rs"]
mod multi;
#[path = "../support/multi_link.rs"]
mod multi_link;
#[path = "../support/range_exchange.rs"]
mod range_exchange;
#[path = "owner_sets/rejections.rs"]
mod rejections;
#[path = "owner_sets/symbolic.rs"]
mod symbolic;
const A: Place = Set(7);
const B: Place = Set(42);

struct Example {
    v: VerificationPreview,
    f: VirFunctionId,
    plan: Plan,
    sites: Vec<VirLocation>,
    owners: Vec<PredicateBinding>,
}
impl Example {
    fn new(text: &str) -> Self {
        let v = verify_source(
            &SourceFile::from_text("sets.nera", text),
            Default::default(),
        );
        Self::from_preview(v)
    }
    fn from_preview(v: VerificationPreview) -> Self {
        assert!(v.is_checked(), "{:?}", v.diagnostics());
        let runtime = v.validated_unit().unwrap().runtime();
        let f = runtime.entry;
        let block = &runtime.functions.iter().find(|x| x.id == f).unwrap().blocks[0];
        let sites = (0..block.instructions.len())
            .map(|i| VirLocation::Instruction {
                function: f,
                block: block.id,
                ordinal: i as u64,
            })
            .collect();
        let owners = block
            .instructions
            .iter()
            .filter_map(|op| match op.instruction {
                I::Allocate {
                    pointer_result,
                    permission_result,
                    ..
                } => Some(PredicateBinding {
                    pointer: pointer_result.id,
                    permission: permission_result.id,
                }),
                _ => None,
            })
            .collect();
        let plan = propose(&v, f, &mut LogicBudget::default()).unwrap();
        Self {
            v,
            f,
            plan,
            sites,
            owners,
        }
    }
    fn instructions(&self) -> impl Iterator<Item = &I> {
        self.v
            .validated_unit()
            .unwrap()
            .runtime()
            .functions
            .iter()
            .find(|f| f.id == self.f)
            .unwrap()
            .blocks[0]
            .instructions
            .iter()
            .map(|op| &op.instruction)
    }
    fn first(&self, which: impl Fn(&I) -> bool) -> VirLocation {
        self.sites[self.instructions().position(which).unwrap()]
    }
    fn drop_site(&self, index: usize) -> VirLocation {
        self.first(
            |op| matches!(op,I::ObjectDrop{pointer,..} if *pointer==self.owners[index].pointer),
        )
    }
    fn claim(&self, index: usize, revision: usize) -> Claim {
        Claim {
            binding: self.owners[index],
            revision,
        }
    }
    fn id(&self, index: usize) -> Id {
        Id::vir_allocation_site(self.owners[index].pointer)
    }
    fn changes(&self) -> Vec<Change> {
        let write = self.first(|op| matches!(op, I::Store { .. }));
        let read = self.first(|op| matches!(op, I::Load { .. }));
        let [outer, head, right, left] = [0, 1, 2, 3];
        vec![
            Change {
                before: write,
                from: Loose,
                to: A,
                owners: vec![
                    self.claim(outer, 0),
                    self.claim(head, 0),
                    self.claim(left, 0),
                ],
            },
            Change {
                before: write,
                from: Loose,
                to: B,
                owners: vec![self.claim(right, 0)],
            },
            Change {
                before: read,
                from: A,
                to: B,
                owners: vec![self.claim(head, 1), self.claim(left, 1)],
            },
            Change {
                before: read,
                from: B,
                to: Loose,
                owners: vec![self.claim(right, 1)],
            },
            Change {
                before: read,
                from: Loose,
                to: A,
                owners: vec![self.claim(right, 2)],
            },
            Change {
                before: self.drop_site(left),
                from: B,
                to: Loose,
                owners: vec![self.claim(left, 2)],
            },
            Change {
                before: self.drop_site(right),
                from: A,
                to: Loose,
                owners: vec![self.claim(right, 3)],
            },
            Change {
                before: self.drop_site(head),
                from: B,
                to: Loose,
                owners: vec![self.claim(head, 2)],
            },
            Change {
                before: self.drop_site(outer),
                from: A,
                to: Loose,
                owners: vec![self.claim(outer, 1)],
            },
        ]
    }
    fn check(&self, changes: &[Change]) -> Result<Report, E> {
        check(
            &self.v,
            self.f,
            &self.plan,
            changes,
            &mut LogicBudget::default(),
        )
    }
    // Compare the address writes by original allocation ordinal, never by
    // assuming SSA or allocation IDs in two programs share a namespace.
    fn links(&self) -> Vec<(usize, u64, Option<usize>)> {
        let cfg = self.v.verification().unwrap().functions()[&self.f].cfg();
        let states = cfg
            .block(self.sites[0].block().unwrap())
            .unwrap()
            .instruction_states()
            .unwrap();
        let index = |p: AbstractPointer| {
            (0..self.owners.len())
                .find(|&i| p.provenance() == AbstractProvenance::Known(self.id(i)))
                .unwrap()
        };
        self.instructions()
            .enumerate()
            .filter_map(|(i, op)| {
                let (I::Initialize { pointer, value, .. } | I::Store { pointer, value, .. }) = *op
                else {
                    return None;
                };
                let pointer_at = |v| match states[i - 1].value(v) {
                    Some(AbstractValue::Pointer(p)) => *p,
                    _ => panic!(),
                };
                let dst = pointer_at(pointer);
                let src = pointer_at(value);
                let target = (!src.is_exact_null()).then(|| {
                    assert_eq!(src.offset_bytes().exact_value(), Some(0));
                    index(src)
                });
                Some((
                    index(dst),
                    dst.offset_bytes().exact_value().unwrap(),
                    target,
                ))
            })
            .collect()
    }
    fn run(&self) -> Vec<usize> {
        let program = self.v.validated_unit().unwrap().resolve().unwrap();
        let run = interpret(program.runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
        let ops = self.instructions().collect::<Vec<_>>();
        run.trace()
            .iter()
            .filter_map(|event| {
                let VirTracePoint::Instruction(i) = event.point else {
                    return None;
                };
                let I::Free { pointer, .. } = ops[i as usize] else {
                    return None;
                };
                Some(
                    self.owners
                        .iter()
                        .position(|b| b.pointer == *pointer)
                        .unwrap(),
                )
            })
            .collect()
    }
}

#[test]
fn same_links_and_cleanup_do_not_require_the_same_ownership_edges() {
    let flat = Example::new(FLAT);
    let tree = Example::new(TREE);
    let changes = flat.changes();
    let (report, cost) = measure(|| flat.check(&changes).unwrap());
    assert_eq!(cost.programs, 0);
    let recursive = replay(&tree.v, tree.f, &tree.plan, &mut LogicBudget::default()).unwrap();
    eprintln!(
        "flat {:?} with set checks {} vs tree {recursive:?}",
        report.replay, report.logic_steps
    );
    assert_eq!(flat.links().len(), 14);
    assert_eq!(flat.links(), tree.links());
    assert_eq!(flat.run(), [3, 2, 1, 0]);
    assert_eq!(tree.run(), flat.run());
    let transports = |p: &Plan| {
        p.steps
            .iter()
            .filter(|s| matches!(s.rule, Rule::Transport { .. }))
            .count()
    };
    assert_eq!((transports(&flat.plan), transports(&tree.plan)), (0, 8));
    assert_eq!(tree.check(&changes), Err(E::Unsupported));
    assert_eq!(
        check(
            &flat.v,
            flat.f,
            &tree.plan,
            &changes,
            &mut LogicBudget::default()
        ),
        Err(E::Replay(ReplayError::Binding))
    );
    let events = report.events.iter().map(|(_, e)| e).collect::<Vec<_>>();
    let released = events
        .iter()
        .filter_map(|e| {
            if let Event::Released { id, .. } = e {
                Some(*id)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(released, [3, 2, 1, 0].map(|i| flat.id(i)));
    let writes = events
        .iter()
        .filter_map(|e| match e {
            Event::Link {
                source,
                place,
                offset,
                previous: Some(old),
                current,
            } => Some((*source, *place, *offset, *old, *current)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let left = Address::Location(flat.id(3), 0);
    let right = Address::Location(flat.id(2), 0);
    // The intermediate state has two links to right, not two owners of right.
    assert_eq!(
        writes,
        [
            (flat.id(1), A, 8, left, right),
            (flat.id(1), A, 16, right, left)
        ]
    );
    let moved = report
        .events
        .iter()
        .filter_map(|(site, e)| match e {
            Event::Changed {
                from,
                to,
                revisions,
            } => Some((*site, *from, *to, revisions)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(moved.len(), changes.len());
    assert_eq!(moved[2].3, &[(flat.id(1), 2), (flat.id(3), 2)].into());
    for ((site, from, to, owners), c) in moved.iter().zip(&changes) {
        assert_eq!((*site, *from, *to), (c.before, c.from, c.to));
        assert_eq!(owners.len(), c.owners.len());
    }
    let mut one = changes[0].clone();
    one.owners.push(flat.claim(2, 0));
    let mut release = one.clone();
    release.before = flat.drop_site(3);
    release.from = A;
    release.to = Loose;
    for member in &mut release.owners {
        member.revision = 1;
    }
    let other = flat.check(&[one, release]).unwrap();
    let physical = |r: &Report| {
        r.events
            .iter()
            .filter(|(_, e)| !matches!(e, Event::Changed { .. }))
            .cloned()
            .collect::<Vec<_>>()
    };
    assert_eq!(physical(&other), physical(&report));
    let mut budget = LogicBudget::default();
    budget
        .charge(MAX_SUBSTITUTION_NODES - report.logic_steps + 1)
        .unwrap();
    assert_eq!(
        check(&flat.v, flat.f, &flat.plan, &changes, &mut budget),
        Err(E::Budget)
    );
    let mut exact = LogicBudget::default();
    exact
        .charge(MAX_SUBSTITUTION_NODES - report.logic_steps)
        .unwrap();
    assert_eq!(
        check(&flat.v, flat.f, &flat.plan, &changes, &mut exact),
        Ok(report)
    );
}

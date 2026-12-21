//! Finite case split on metadata only. No concrete values, tickets or
//! generation samples stand in for the inductive step.
use super::*;
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Shape {
    free: Vec<usize>,
    initialized: usize,
}
impl Shape {
    fn fields(&self) -> String {
        let mut links = [3; 2];
        let mut head = 2;
        for &i in self.free.iter().rev() {
            assert_eq!(links[i], 3, "a slot cannot occur twice");
            links[i] = head;
            head = i;
        }
        format!(
            "p.head=={head}usize && p.next0=={}usize && p.next1=={}usize && p.initialized_count=={}usize",
            links[0], links[1], self.initialized
        )
    }
    fn input(&self) -> String {
        self.fields()
            .split(" && ")
            .map(|s| format!("requires {s};\n"))
            .collect()
    }
    fn taken(&self, saturated: bool) -> String {
        let mut clauses = self.input();
        let mut next = self.clone();
        let mut advance = [0, 0];
        if let Some(&head) = self.free.first() {
            let op = if saturated { "==" } else { "<" };
            writeln!(clauses, "requires p.gen{head}{op}{};", u64::MAX).unwrap();
            if !saturated {
                advance[head] = 1;
                next.free.remove(0);
                next.initialized = 2;
            }
        }
        writeln!(clauses, "ensures {};", next.fields()).unwrap();
        for (i, delta) in advance.into_iter().enumerate() {
            let increment = if delta == 1 { "+1" } else { "" };
            writeln!(clauses, "ensures p.gen{i}==old(p.gen{i}){increment};").unwrap();
        }
        clauses
    }
    fn returned(&self) -> String {
        // Any ticket, including malformed ones. Failure preserves the entire
        // chain. Success must prepend exactly one previously occupied slot.
        let mut clauses = self.input();
        writeln!(clauses, "ensures result || ({});", self.fields()).unwrap();
        clauses.push_str("ensures !result");
        for i in 0..2 {
            if !self.free.contains(&i) {
                let mut next = self.clone();
                next.free.insert(0, i);
                write!(clauses, " || ({})", next.fields()).unwrap();
            }
        }
        clauses.push_str(";\n");
        clauses
    }
    fn refine(&self, lib: &str, saturated: bool) -> String {
        let mut source = lib.to_owned();
        for (name, clauses) in [("take", self.taken(saturated)), ("put", self.returned())] {
            let start = source.find(&format!("pub fn {name}(")).unwrap();
            let at = start + source[start..].find("ensures Ready(p);").unwrap();
            source.insert_str(at, &clauses);
        }
        source
    }
}

// No change to a callee body, its guards, parameter/result ABI or the
// application. Only source offsets shift when contract lines are added.
fn erased(lib: &str) -> RuntimeVirProgram {
    let analysis = full(lib, COLD, "app::cold").analyze("app").unwrap();
    let mut r = analysis.frontend().vir().unwrap().as_unit().runtime.clone();
    for f in &mut r.functions {
        f.source_span = ByteSpan::empty();
        for b in &mut f.blocks {
            b.source_span = ByteSpan::empty();
            b.terminator.source_span = ByteSpan::empty();
            for i in &mut b.instructions {
                i.source_span = ByteSpan::empty();
            }
        }
    }
    r
}
const COLD: &str = "module app;use pool::Pool;use pool::Ready;use pool::create;use pool::destroy;fn cold()->u64 {let p=create();destroy(p);return 42;}";

#[test]
fn every_free_list_permutation_is_closed_under_pop_push_failure_and_saturation() {
    let original = erased(LIB);
    let mut steps = 0;
    // Cold is the constructor postcondition. Warm lists are all ordered
    // subsets (including the empty one) of the two physical slot indices.
    let mut shapes = vec![Shape {
        free: vec![0, 1],
        initialized: 0,
    }];
    for free in [vec![], vec![0], vec![1], vec![0, 1], vec![1, 0]] {
        shapes.push(Shape {
            free,
            initialized: 2,
        });
    }
    for shape in shapes {
        for saturated in [false, true] {
            if saturated && shape.free.is_empty() {
                continue;
            }
            let refined = shape.refine(LIB, saturated);
            assert_eq!(erased(&refined), original);
            let proof = provider(&refined)
                .verify_provider("pool")
                .unwrap_or_else(|e| panic!("{shape:?}, saturated={saturated}: {e:?}"));
            assert_eq!(proof.verified_function_count(), 5);
            steps += 1;
        }
    }
    assert_eq!(steps, 11);
}

#[test]
fn list_corruption_or_generation_reuse_fails_the_exact_transition_not_just_a_client() {
    use nera::session::ProviderError;
    for (order, op, from, to, expected) in [
        (
            vec![0, 1],
            "take",
            "p.head=p.next0;",
            "p.head=0usize;",
            "ensures p.head==1usize",
        ),
        (
            vec![1, 0],
            "take",
            "p.head=p.next1;",
            "p.head=2usize;",
            "ensures p.head==0usize",
        ),
        (
            vec![0],
            "put",
            "p.next1=p.head;",
            "p.next0=0usize; p.next1=p.head;",
            "ensures !result || (p.head==1usize",
        ),
        (
            vec![1],
            "take",
            "let g=p.gen1+1;",
            "let g=p.gen1;",
            "ensures p.gen1==old(p.gen1)+1;",
        ),
    ] {
        let shape = Shape {
            free: order,
            initialized: 2,
        };
        let bad = LIB.replace(from, to);
        // Memory safety and a nondecreasing stamp alone are insufficient.
        provider(&bad).verify_provider("pool").unwrap();
        let refined = shape.refine(&bad, false);
        let start = refined.find(&format!("pub fn {op}(")).unwrap();
        let at = start + refined[start..].find(expected).unwrap();
        let err = provider(&refined).verify_provider("pool").unwrap_err();
        let ProviderError::Unproved(ds) = err else {
            panic!("{err:?}")
        };
        assert!(
            ds.iter().any(|d| d.source_span().start() == at
                && matches!(d.check(), DiagnosticCheck::Postcondition(_))
                && d.status() == ObligationStatus::Refuted),
            "{from}: {ds:?}"
        );
    }
}

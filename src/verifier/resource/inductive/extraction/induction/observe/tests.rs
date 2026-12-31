use super::*;

#[test]
fn observed_prefix_requires_both_the_read_and_its_actual_input_on_every_physical_exit() {
    let v = super::super::frontier::tests::preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let mut rows = 0;
    for (name, inverse) in [("relocate::take", false), ("relocate::insert", true)] {
        let f = runtime.functions.iter().find(|f| f.name == name).unwrap();
        let traces = &v.verification().unwrap().functions()[&f.id]
            .cfg()
            .segment_traces;
        for t in traces {
            rows += 1;
            let valid = |candidate: &Trace| {
                if inverse {
                    candidate.placement(t.occupied).is_some()
                } else {
                    candidate.selection().is_some()
                }
            };
            assert!(valid(t));
            for other in traces {
                let mut changed = t.clone();
                changed.prefix = other.prefix.clone();
                assert_eq!(valid(&changed), t.prefix == other.prefix);
            }
            for &owner in t.prefix.names() {
                if t.prefix.read(owner).is_none() {
                    continue;
                }
                let mut missing = t.clone();
                missing
                    .accesses
                    .retain(|&((write, n, field), _)| write || n != owner || field != t.links[0]);
                assert!(!valid(&missing));
            }
            let mut bad = t.clone();
            bad.prefix = word::Prefix::new(Node::Root);
            assert!(!valid(&bad));
            bad.prefix.record(Node::Root, Some(Node::Selected)).unwrap();
            assert!(!valid(&bad));
            if t.next.is_some() {
                let mut inverted = t.clone();
                let index = |n| {
                    t.accesses
                        .iter()
                        .position(|a| a.0 == (false, n, t.links[0]))
                        .unwrap()
                };
                inverted
                    .accesses
                    .swap(index(Node::Root), index(Node::Child));
                assert!(!valid(&inverted));
            }
        }
    }
    assert_eq!(rows, 7);
}

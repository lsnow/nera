use super::*;

#[test]
fn replay_requires_exact_coverage_the_original_fringe_and_strong_height_conclusion() {
    let proof = Proof::propose(&mut LogicBudget::default()).unwrap();
    let law = proof.replay(&mut LogicBudget::default()).unwrap();
    assert_eq!(law.branches(), 18);
    let mut missing = proof.clone();
    missing.base.clear();
    assert!(missing.replay(&mut LogicBudget::default()).is_err());
    let mut closed = 0;
    for (&case, code) in &proof.steps {
        let mut bad = proof.clone();
        bad.steps.remove(&case);
        assert_eq!(
            bad.replay(&mut LogicBudget::default()),
            Err(E::MissingWitness)
        );
        for (i, part) in code.iter().enumerate() {
            let mut bad = proof.clone();
            bad.steps.get_mut(&case).unwrap()[i] = match part {
                Piece::Many(n) => Piece::Many(n ^ 1),
                Piece::One(n) => Piece::One(n + 1),
            };
            assert!(bad.replay(&mut LogicBudget::default()).is_err());
        }
        if case.split != Split::Whole {
            // Retaining the original bracketing preserves every identity
            // and the exact word. It fails the independent height check.
            let mut bad = proof.clone();
            let pattern = bad.steps.get_mut(&case).unwrap();
            pattern.clear();
            case.premise().0.encode(pattern);
            assert_eq!(bad.replay(&mut LogicBudget::default()), Err(E::Unproved));
            let mut bad = proof.clone();
            let wires = bad.rebindings.get_mut(&case).unwrap();
            assert!(wires.iter().any(|&(from, _)| from == Slot::Outside));
            wires.reverse();
            assert_eq!(bad.replay(&mut LogicBudget::default()), Ok(law.clone()));
            let wires = bad.rebindings.get_mut(&case).unwrap();
            wires.pop();
            assert_eq!(bad.replay(&mut LogicBudget::default()), Err(E::Unproved));
            let mut bad = proof.clone();
            let wires = bad.rebindings.get_mut(&case).unwrap();
            wires[1] = wires[0];
            assert_eq!(
                bad.replay(&mut LogicBudget::default()),
                Err(E::MissingWitness)
            );
            closed += 1;
        }
    }
    assert_eq!(closed, 8);
    for left in [864, 865] {
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - left).unwrap();
        assert_eq!(
            proof.replay(&mut b),
            if left == 864 {
                Err(E::Budget)
            } else {
                Ok(law.clone())
            }
        );
    }
}

/// An independent finite oracle, not the general proof. Give every pivot a
/// distinct label and collect all actual empty positions in traversal order.
fn shapes(height: usize) -> Vec<Concrete<()>> {
    if height == 0 {
        return vec![Tip(())];
    }
    let mut out = vec![];
    for l in height.saturating_sub(2)..height {
        for r in height.saturating_sub(2)..height {
            if l.max(r) + 1 != height {
                continue;
            }
            let right = shapes(r);
            for left in shapes(l) {
                for y in &right {
                    out.push(Tree::fork((), left.clone(), y.clone()));
                }
            }
        }
    }
    out
}
fn number(tree: &Concrete<()>, path: &mut Vec<Side>, gaps: &mut Vec<Vec<Side>>) -> Concrete<usize> {
    match tree {
        Tip(()) => {
            gaps.push(path.clone());
            Tip(())
        }
        Fork(_, c) => {
            path.push(Side::Left);
            let left = number(&c[0], path, gaps);
            path.pop();
            let x = gaps.len();
            path.push(Side::Right);
            let right = number(&c[1], path, gaps);
            path.pop();
            Tree::fork(x, left, right)
        }
    }
}
fn oracle(tree: &Concrete<usize>, word: &mut Vec<usize>) -> usize {
    match tree {
        Tip(()) => 0,
        Fork(x, c) => {
            let l = oracle(&c[0], word);
            word.push(*x);
            let r = oracle(&c[1], word);
            assert!(l.abs_diff(r) <= 1);
            l.max(r) + 1
        }
    }
}
#[test]
fn every_gap_through_height_four_agrees_with_an_independent_traversal() {
    let law = Proof::propose(&mut LogicBudget::default())
        .unwrap()
        .replay(&mut LogicBudget::default())
        .unwrap();
    let mut seen = BTreeSet::new();
    let mut count = 0;
    for h in 0..=4 {
        for t in shapes(h) {
            let mut gaps = vec![];
            let input = number(&t, &mut vec![], &mut gaps);
            for (rank, path) in gaps.iter().enumerate() {
                let mut frames = vec![];
                let result = law
                    .fill(
                        input.clone(),
                        path,
                        0,
                        &mut frames,
                        &mut LogicBudget::default(),
                    )
                    .unwrap();
                assert_eq!(frames.len(), path.len());
                seen.extend(frames);
                let mut word = vec![];
                let height = oracle(&result, &mut word);
                let mut expected: Vec<_> = (1..gaps.len()).collect();
                expected.insert(rank, 0);
                assert_eq!(word, expected);
                assert!((h..=h + 1).contains(&height));
                count += 1;
            }
        }
    }
    assert_eq!(count, 3717);
    assert_eq!(seen.len(), 18);
}

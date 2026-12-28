//! Positive, single-child spatial induction. The head and the child are two
//! distinct resources. The child's root is an existential local to Step.
use super::*;
use LogicError as L;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Induction {
    /// Input package being eliminated in both branches.
    pub on: usize,
    /// Bijection from the Base conclusions to the surviving input slots.
    pub base: Vec<usize>,
    pub child_field: u32,
    /// The IH addresses the sole, local induction hypothesis (lemma 0).
    pub ih: Apply,
    /// Positions in the opened product, with the child in place of `on`.
    pub take: Vec<usize>,
    /// Position in the IH outputs which consumes the preserved head.
    pub fold: usize,
    pub step: Vec<usize>,
}
fn consume(xs: &mut [Option<Package>], i: usize) -> Result<Package, L> {
    xs.get_mut(i)
        .and_then(Option::take)
        .ok_or(L::MissingWitness)
}
fn finish(mut live: Vec<Option<Package>>, required: &[Package], order: &[usize]) -> Result<(), L> {
    if order.len() != required.len() {
        return Err(L::MissingWitness);
    }
    for (&n, &p) in order.iter().zip(required) {
        if consume(&mut live, n)? != p {
            return Err(L::Unproved);
        }
    }
    if live.iter().any(Option::is_some) {
        return Err(L::Unproved);
    }
    Ok(())
}
impl Induction {
    pub(super) fn replay(&self, d: &Statement, field: u32, b: &mut LogicBudget) -> Result<(), L> {
        b.charge(2 + self.base.len() + self.take.len() + self.step.len())?;
        let Conclusion::Product {
            consume: inputs,
            produce: outputs,
        } = &d.conclusion
        else {
            return Err(L::TypeMismatch);
        };
        let mut opened: Vec<_> = inputs.iter().copied().map(Some).collect();
        let root = consume(&mut opened, self.on)?;
        // Base owns no head. Its guard identifies the two endpoints, not
        // any other package, including other empty instances.
        let rename = |i| if i == root.root { root.end } else { i };
        let base = |p: Package| Package {
            root: rename(p.root),
            end: rename(p.end),
        };
        finish(
            opened.iter().map(|p| p.map(base)).collect(),
            &outputs.iter().copied().map(base).collect::<Vec<_>>(),
            &self.base,
        )?;

        if self.child_field != field {
            return Err(L::Unproved);
        }
        let mut env = d.parameters.clone();
        let witness = env.len();
        env.push(env[root.root]);
        let child = Package {
            root: witness,
            end: root.end,
        };
        opened[self.on] = Some(child);
        let mut facts = d.requires.clone();
        for &g in &d.requires {
            if let Guard::Outside {
                root: x,
                end,
                address,
            } = g
                && (x, end) == (root.root, root.end)
            {
                facts.push(Guard::Outside {
                    root: witness,
                    end,
                    address,
                });
            }
        }
        let Conclusion::Product {
            consume: actual,
            produce: mut out,
        } = self.ih.bind(std::slice::from_ref(d), &env, &facts, b)?
        else {
            return Err(L::TypeMismatch);
        };
        // Descent is certified by the exact child occurrence, not merely by
        // a new name or an address inequality.
        if actual.get(self.on) != Some(&child)
            || self.take.get(self.on) != Some(&self.on)
            || actual.len() != self.take.len()
        {
            return Err(L::Unproved);
        }
        for (&slot, p) in self.take.iter().zip(actual) {
            if consume(&mut opened, slot)? != p {
                return Err(L::Unproved);
            }
        }
        let folded = out.get_mut(self.fold).ok_or(L::MissingWitness)?;
        if folded.root != witness
            || !(folded.end == root.end
                || d.requires.contains(&Guard::Outside {
                    root: root.root,
                    end: root.end,
                    address: folded.end,
                }))
        {
            return Err(L::Unproved);
        }
        folded.root = root.root;
        // The head was held out of the IH and is used exactly once here.
        opened.extend(out.into_iter().map(Some));
        finish(opened, outputs, &self.step)
    }
}

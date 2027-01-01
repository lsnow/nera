//! First-order instantiation of a checked single-tail declaration. A row
//! contains the incoming arguments of each Step and the final application
//! (Base or an unopened Step). No ABI, selection policy or owner tokens.
use super::word::Prefix;
use crate::predicate_logic::{
    auxiliary::induction::traversal_shape,
    inductive::{InductiveDefinition, InductiveTerm},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Address<N> {
    At(N),
    End,
    Outside,
    Last,
}
use Address::*;
#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Rule {
    root: usize,
    end: usize,
    before: usize,
    last: Option<usize>,
    forward: u32,
    backward: u32,
    // None is the observed field, including a defaulted field witness.
    child: Vec<Option<usize>>,
}

impl Rule {
    fn compile<T: Copy + Eq>(d: &InductiveDefinition<T>) -> Option<Self> {
        // This recognizer verifies the guard, witness definition, separated
        // head, predecessor equation, endpoint and every child expression.
        let shape = traversal_shape(d)?;
        let [terms] = d.step.children.as_slice() else {
            return None;
        };
        let child = terms
            .iter()
            .enumerate()
            .map(|(i, term)| match term {
                InductiveTerm::Parameter(p) => Some(Some(*p as usize)),
                _ if i == shape.root => Some(None),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self {
            root: shape.root,
            end: shape.end,
            before: shape.before?,
            last: shape.last,
            forward: shape.field,
            backward: shape.back_field?,
            child,
        })
    }

    fn instantiate<N: Copy + Eq>(&self, prefix: &Prefix<N>) -> Option<Vec<Vec<Address<N>>>> {
        let names = prefix.names();
        let mut args = vec![End; self.child.len()];
        *args.get_mut(self.root)? = At(*names.first()?);
        *args.get_mut(self.before)? = Outside;
        if let Some(last) = self.last {
            *args.get_mut(last)? = if prefix.closed() {
                At(*names.last()?)
            } else {
                Last
            };
        }
        let mut rows = vec![args];
        for (i, &owner) in names.iter().enumerate() {
            let args = rows.last()?;
            if args[self.root] != At(owner) || *args.get(self.end)? != End {
                return None;
            }
            let next = match names.get(i + 1) {
                Some(&n) => At(n),
                None if prefix.closed() => End,
                None => break,
            };
            let child = self
                .child
                .iter()
                .map(|source| source.map_or(Some(next), |j| args.get(j).copied()))
                .collect::<Option<Vec<_>>>()?;
            if child[self.root] != next
                || child[self.before] != At(owner)
                || child[self.end] != End
                || self.last.is_some_and(|i| child[i] != args[i])
            {
                return None;
            }
            rows.push(child);
        }
        Some(rows)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Spine<N> {
    rule: Rule,
    prefix: Prefix<N>,
    arguments: Vec<Vec<Address<N>>>,
}

impl<N: Copy + Eq> Spine<N> {
    pub(crate) fn derive<T: Copy + Eq>(
        d: &InductiveDefinition<T>,
        prefix: Prefix<N>,
    ) -> Option<Self> {
        let rule = Rule::compile(d)?;
        let arguments = rule.instantiate(&prefix)?;
        Some(Self {
            rule,
            prefix,
            arguments,
        })
    }

    pub(crate) fn prefix(&self) -> &Prefix<N> {
        &self.prefix
    }

    pub(crate) fn arguments(&self, depth: usize) -> Option<&[Address<N>]> {
        Some(self.arguments.get(depth)?.as_slice())
    }

    pub(crate) fn declared<T: Copy + Eq>(&self, definition: &InductiveDefinition<T>) -> bool {
        Rule::compile(definition).as_ref() == Some(&self.rule)
    }

    pub(crate) fn matches(&self, prefix: &Prefix<N>) -> bool {
        self.prefix == *prefix && self.rule.instantiate(prefix).as_ref() == Some(&self.arguments)
    }

    /// A strict, nonempty child is the next *application*, not any later
    /// address in the prefix. Base and an unread successor have no child.
    pub(crate) fn child(&self, parent: N) -> Option<N> {
        let i = self.prefix.names().iter().position(|&n| n == parent)?;
        let args = self.arguments(i + 1)?;
        let At(child) = *args.get(self.rule.root)? else {
            return None;
        };
        (*self.arguments(i)?.get(self.rule.root)? == At(parent)
            && *args.get(self.rule.before)? == At(parent)
            && self.prefix.read(parent) == Some(Some(child)))
        .then_some(child)
    }

    /// Unify the formal entry with the immediate child application. The
    /// candidate may refine an opaque continuation or leave more unopened.
    /// Only a proved Base / Step conflict excludes a leaf. Malformed rows
    /// must fail the proof rather than become impossible alternatives.
    pub(crate) fn admits(&self, parent: N, candidate: &Self) -> Option<bool> {
        if self.rule != candidate.rule
            || !self.matches(&self.prefix)
            || !candidate.matches(&candidate.prefix)
        {
            return None;
        }
        let child = self.child(parent)?;
        let offset = self.prefix.names().iter().position(|&n| n == child)?;
        let names = &self.prefix.names()[offset..];
        let formal = candidate.prefix.names();
        let actual = &self.arguments[offset..];
        let base = |args: &[Address<N>]| args[self.rule.root] == args[self.rule.end];
        if actual
            .iter()
            .zip(&candidate.arguments)
            .any(|(a, b)| base(a) != base(b))
        {
            return Some(false);
        }
        for (row, supplied) in actual.iter().zip(&candidate.arguments) {
            for (i, (&a, &b)) in row.iter().zip(supplied).enumerate() {
                // An unknown terminal is shared by all rows. It can be
                // specialized to the other side's unique proven terminal.
                if self.rule.last == Some(i) && (a == Last || b == Last) {
                    continue;
                }
                let rebound = match b {
                    Outside => At(parent),
                    At(n) => At(*names.get(formal.iter().position(|&v| v == n)?)?),
                    End => End,
                    Last => return None,
                };
                if a != rebound {
                    return None;
                }
            }
        }
        Some(true)
    }
}

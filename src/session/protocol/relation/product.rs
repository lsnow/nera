//! Finite separating substitution. Also instantiated on the linker side with
//! actual object identities and SSA locations, not the source local names.
use super::*;
use std::collections::BTreeSet;

type Witness = (usize, usize);
#[derive(Clone)]
struct Fact {
    declaration: Key,
    predicate: Option<String>,
    arguments: Vec<(Sort, Witness)>,
    producer: (usize, Position),
}
#[derive(Clone)]
pub(crate) enum Value<K> {
    Place(K),
    Bool(bool),
}
#[derive(Clone)]
pub(crate) struct Product<K>(BTreeMap<K, Fact>);
impl<K: Ord + Clone> Product<K> {
    pub fn empty() -> Self {
        Self(BTreeMap::new())
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn rename(&mut self, moves: &[(K, K)]) -> Option<()> {
        let mut new = Vec::new();
        for (from, to) in moves {
            new.push((to.clone(), self.0.remove(from)?));
        }
        for (to, fact) in new {
            if self.0.insert(to, fact).is_some() {
                return None;
            }
        }
        Some(())
    }
    pub fn release(&mut self, k: &K) -> Option<()> {
        let f = self.0.remove(k)?;
        // Only the original handed back by elimination. The fresh factory
        // binding must first pass through the abstract representation.
        (f.predicate.is_none() && matches!(f.arguments.as_slice(),[(Sort::Storage(_),(origin,_))] if *origin!=f.producer.0)).then_some(())
    }
    // Only private candidate states are mutated; failure discards the proof.
    pub fn apply(
        &mut self,
        r: &Relation,
        args: &[Value<K>],
        result: K,
        site: usize,
        arm: Option<usize>,
    ) -> Option<Instantiation> {
        let at = |p| match p {
            Position::Result => Some(result.clone()),
            Position::Parameter(i) => match args.get(i)? {
                Value::Place(k) => Some(k.clone()),
                _ => None,
            },
        };
        let mut env = vec![None; r.parameters.len()];
        let mut consumed = vec![];
        for a in &r.requires {
            let f = self.0.remove(&at(a.position)?)?;
            if f.declaration != r.declaration
                || f.predicate != a.predicate
                || f.arguments.len() != a.arguments.len()
            {
                return None;
            }
            consumed.push(f.producer);
            for (&i, (ty, id)) in a.arguments.iter().zip(f.arguments) {
                if r.parameters.get(i) != Some(&ty)
                    || env.get_mut(i)?.replace(id).is_some_and(|old| old != id)
                {
                    return None;
                }
            }
        }
        let mut variables = env.into_iter().collect::<Option<Vec<_>>>()?;
        let mut choices = r.outcomes.iter().enumerate().filter(|(_, o)| {
            o.guard
                .is_none_or(|(i, v)| matches!(args.get(i),Some(Value::Bool(x)) if *x==v))
        });
        let (outcome, post) = choices.next()?;
        if choices.next().is_some() {
            return None;
        }
        let mut frame = self.0.values().map(|f| f.producer).collect::<Vec<_>>();
        frame.sort_unstable();
        variables.extend((0..post.exists.len()).map(|i| (site, i)));
        let sorts = r.parameters.iter().chain(&post.exists).collect::<Vec<_>>();
        let mut used = BTreeSet::new();
        for a in &post.ensures {
            let arguments = a
                .arguments
                .iter()
                .map(|&i| {
                    used.insert(i);
                    Some(((*sorts.get(i)?).clone(), *variables.get(i)?))
                })
                .collect::<Option<Vec<_>>>()?;
            let f = Fact {
                declaration: r.declaration.clone(),
                predicate: a.predicate.clone(),
                arguments,
                producer: (site, a.position),
            };
            if self.0.insert(at(a.position)?, f).is_some() {
                return None;
            }
        }
        if (r.parameters.len()..variables.len()).any(|i| !used.contains(&i)) {
            return None;
        }
        Some(Instantiation {
            target: r.signature.identity.clone(),
            arm,
            outcome,
            variables,
            consumed,
            frame,
        })
    }
}

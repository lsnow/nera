//! Read over a finite chain of writes to an arbitrary map M. Skipping a
//! write requires an explicit disequality premise, never different SSA names.
use super::*;
use crate::predicate_logic::sets::{Arena, Object};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Edit {
    Put(Object, Object),
    Delete(Object),
}
impl Edit {
    fn key(self) -> Object {
        match self {
            Self::Put(k, _) | Self::Delete(k) => k,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Original(Object),
    Value(Object),
    Missing,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Same,
    Other(usize),
    Base,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub rules: Vec<Rule>,
    pub answer: Answer,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    pub key: Object,
    /// Oldest first. Removal of an absent key is defined and leaves it absent.
    pub edits: Vec<Edit>,
    pub distinct: Vec<(Object, Object)>,
}
#[derive(Debug)]
pub struct Checked<'a> {
    query: &'a Query,
    answer: Answer,
}
impl Query {
    /// The arenas fix the two sorts. The result is conditional on *all*
    /// distinct pairs. The proof cannot introduce another premise or key.
    pub fn replay<'a, K, V>(
        &'a self,
        keys: &Arena<K>,
        values: &Arena<V>,
        proof: &Proof,
        b: &mut LogicBudget,
    ) -> Result<Checked<'a>, E> {
        let size = self.edits.len() + self.distinct.len() + proof.rules.len();
        b.charge(1 + size)?;
        if size > MAX_EXPRESSION_NODES {
            return Err(E::Budget);
        }
        keys.object(self.key)?;
        for &(l, r) in &self.distinct {
            keys.object(l)?;
            keys.object(r)?;
            if l == r {
                return Err(E::Unproved);
            }
        }
        for edit in &self.edits {
            keys.object(edit.key())?;
            if let Edit::Put(_, v) = edit {
                values.object(*v)?;
            }
        }
        let mut rest = self.edits.iter().rev();
        let mut answer = None;
        for rule in &proof.rules {
            if answer.is_some() {
                return Err(E::InvalidNode);
            }
            match (*rule, rest.next().copied()) {
                (Rule::Same, Some(edit)) if edit.key() == self.key => {
                    answer = Some(match edit {
                        Edit::Put(_, x) => Answer::Value(x),
                        Edit::Delete(_) => Answer::Missing,
                    });
                }
                (Rule::Other(i), Some(edit)) => {
                    let &(a, c) = self.distinct.get(i).ok_or(E::MissingWitness)?;
                    if (a, c) != (edit.key(), self.key) && (c, a) != (edit.key(), self.key) {
                        return Err(E::Unproved);
                    }
                }
                (Rule::Base, None) => answer = Some(Answer::Original(self.key)),
                _ => return Err(E::Unproved),
            }
        }
        if answer != Some(proof.answer) {
            return Err(E::Unproved);
        }
        Ok(Checked {
            query: self,
            answer: proof.answer,
        })
    }
}

/// No ownership or uniqueness of values is implied by a functional map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Map<K, V>(BTreeMap<K, V>);
impl<K: Ord + Copy, V: Copy> Map<K, V> {
    pub fn get(&self, key: K) -> Option<V> {
        self.0.get(&key).copied()
    }
    pub fn domain(&self, b: &mut LogicBudget) -> Result<BTreeSet<K>, E> {
        b.charge(1 + self.0.len())?;
        Ok(self.0.keys().copied().collect())
    }
}
impl Checked<'_> {
    pub fn answer(&self) -> Answer {
        self.answer
    }
    /// Interpret the full history independently, including writes shadowed
    /// by a later one. No input changes if a late witness or binding fails.
    pub fn instantiate<K: Copy + Ord, V: Copy + Eq>(
        &self,
        original: &BTreeMap<K, V>,
        keys: &BTreeMap<Object, K>,
        values: &BTreeMap<Object, V>,
        b: &mut LogicBudget,
    ) -> Result<Map<K, V>, E> {
        let q = self.query;
        b.charge(1 + original.len() + q.distinct.len() + q.edits.len())?;
        let key = |k| keys.get(&k).copied().ok_or(E::Unbound);
        let val = |v| values.get(&v).copied().ok_or(E::Unbound);
        for &(a, c) in &q.distinct {
            if key(a)? == key(c)? {
                return Err(E::Unproved);
            }
        }
        let mut out = original.clone();
        for &edit in &q.edits {
            match edit {
                Edit::Put(k, v) => {
                    out.insert(key(k)?, val(v)?);
                }
                Edit::Delete(k) => {
                    out.remove(&key(k)?);
                }
            }
        }
        let expected = match self.answer {
            Answer::Original(k) => original.get(&key(k)?).copied(),
            Answer::Value(v) => Some(val(v)?),
            Answer::Missing => None,
        };
        if out.get(&key(q.key)?).copied() != expected {
            return Err(E::Unproved);
        }
        Ok(Map(out))
    }
}

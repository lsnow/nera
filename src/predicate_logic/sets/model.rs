//! Finite interpretation for comparison with actual partitions. This is not
//! how arbitrary-size statements are proved. Singletons are not permissions.
use super::*;

#[derive(Clone, Debug)]
pub struct Bindings<V> {
    pub objects: BTreeMap<Object, V>,
    pub variables: BTreeMap<Set, BTreeSet<V>>,
}
#[derive(Debug)]
pub struct Model<'a, T, V> {
    arena: &'a Arena<T>,
    bindings: &'a Bindings<V>,
    values: Vec<BTreeSet<V>>,
}
impl<T, V> Model<'_, T, V> {
    pub fn value(&self, s: Set) -> Result<&BTreeSet<V>, E> {
        if self.arena.scope != s.0 {
            return Err(E::StaleInstance);
        }
        self.values.get(s.1).ok_or(E::InvalidNode)
    }
}
/// Check a full bijection of input names at a boundary. Compare the bound
/// values, never the spelling or order of the variables. This does not move
/// facts about derived expressions or establish a CFG join by itself.
impl<T: Eq, V: Ord> Model<'_, T, V> {
    pub fn agree(
        &self,
        other: &Model<'_, T, V>,
        objects: &[(Object, Object)],
        variables: &[(Set, Set)],
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        if self.arena.element != other.arena.element {
            return Err(E::TypeMismatch);
        }
        let (a, z) = (self.bindings, other.bindings);
        bijection(&a.objects, &z.objects, objects, b, |x, y, _| Ok(x == y))?;
        bijection(&a.variables, &z.variables, variables, b, |x, y, b| {
            b.charge(x.len())?;
            b.charge(y.len())?;
            Ok(x == y)
        })
    }
}
fn bijection<K: Ord + Copy, V>(
    a: &BTreeMap<K, V>,
    z: &BTreeMap<K, V>,
    pairs: &[(K, K)],
    b: &mut LogicBudget,
    compare: impl Fn(&V, &V, &mut LogicBudget) -> Result<bool, E>,
) -> Result<(), E> {
    if a.len() != pairs.len() || z.len() != pairs.len() {
        return Err(E::Unbound);
    }
    let (mut left, mut right) = (BTreeSet::new(), BTreeSet::new());
    for &(x, y) in pairs {
        b.charge(1)?;
        if !left.insert(x) || !right.insert(y) {
            return Err(E::DuplicateName);
        }
        if !compare(
            a.get(&x).ok_or(E::Unbound)?,
            z.get(&y).ok_or(E::Unbound)?,
            b,
        )? {
            return Err(E::Unproved);
        }
    }
    Ok(())
}
impl<T> Checked<'_, T> {
    /// Bind every input once and check the interpretation independently of
    /// the derivation. In particular, do not coalesce overlapping union arms.
    pub fn instantiate<'a, V: Copy + Ord>(
        &'a self,
        bindings: &'a Bindings<V>,
        b: &mut LogicBudget,
    ) -> Result<Model<'a, T, V>, E> {
        let Bindings { objects, variables } = bindings;
        b.charge(objects.len())?;
        b.charge(variables.len())?;
        if !objects.keys().eq(self.arena.objects.iter()) {
            return Err(E::Unbound);
        }
        for &key in variables.keys() {
            if !matches!(self.arena.term(key)?, Term::Variable(_)) {
                return Err(E::InvalidNode);
            }
        }
        let scope = self.arena.scope;
        let mut model = Model {
            arena: self.arena,
            bindings,
            values: Vec::with_capacity(self.arena.node_count()),
        };
        let object = |x| objects.get(&x).copied().ok_or(E::Unbound);
        for (index, &term) in self.arena.nodes.iter().enumerate() {
            b.charge(1)?;
            let value = match term {
                Term::Empty => BTreeSet::new(),
                Term::Variable(_) => {
                    let set = variables.get(&Set(scope, index)).ok_or(E::Unbound)?;
                    b.charge(set.len())?;
                    set.clone()
                }
                Term::Singleton(x) => BTreeSet::from([object(x)?]),
                Term::Union(l, r) => {
                    let (left, right) = (model.value(l)?, model.value(r)?);
                    b.charge(left.len())?;
                    b.charge(right.len())?;
                    if !left.is_disjoint(right) {
                        return Err(E::Unproved);
                    }
                    left.union(right).copied().collect()
                }
                Term::Without(s, x) => {
                    let source = model.value(s)?;
                    b.charge(source.len())?;
                    let mut result = source.clone();
                    if !result.remove(&object(x)?) {
                        return Err(E::Unproved);
                    }
                    result
                }
            };
            model.values.push(value);
        }
        for &f in self
            .premises
            .iter()
            .chain(self.steps.iter().map(|step| &step.fact))
        {
            b.charge(1)?;
            let holds = match f {
                Fact::Formed(s) => model.value(s).is_ok(),
                Fact::Member(x, s) => model.value(s)?.contains(&object(x)?),
                Fact::Disjoint(l, r) | Fact::Subset(l, r) | Fact::Equal(l, r) => {
                    let (left, right) = (model.value(l)?, model.value(r)?);
                    b.charge(left.len())?;
                    b.charge(right.len())?;
                    match f {
                        Fact::Disjoint(..) => left.is_disjoint(right),
                        Fact::Subset(..) => left.is_subset(right),
                        _ => left == right,
                    }
                }
                Fact::Cardinality { total, left, right } => {
                    model.value(total)?.len()
                        == model
                            .value(left)?
                            .len()
                            .checked_add(model.value(right)?.len())
                            .ok_or(E::Overflow)?
                }
            };
            if !holds {
                return Err(E::Unproved);
            }
        }
        Ok(model)
    }
}

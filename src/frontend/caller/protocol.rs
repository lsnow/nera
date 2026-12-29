//! Match complete, typed import patterns, never source spellings. An
//! unsupported precondition, authority or effect rejects the whole import.
use super::*;
pub(super) mod data;
pub(crate) mod migration;
use crate::{HirIntegerType as I, HirMutability::Mutable, InterfaceFunction};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Action {
    Create,
    View(u64),
    Restore,
    Consume,
    /// Consume the source owner and produce an owner of the indexed protocol.
    Replace(usize),
    /// A private by-value group is one linear caller token, not a public owner.
    PackageCreate,
    PackageMove(usize),
    #[cfg(test)]
    PackageSplit(usize),
    #[cfg(test)]
    TreePair(usize),
    #[cfg(test)]
    TreeTransfer(usize),
    #[cfg(test)]
    PackageMerge {
        second: usize,
        dest: usize,
    },
    PackageRelease,
    SegmentRelease(usize),
    SegmentReturn,
    TreeReturn,
    SegmentExtract,
    SegmentInsert,
}
pub(super) struct Protocol {
    pub ty: String,
    pub predicate: Option<String>,
    pub key: Key,
    nominal: Key,
}
type Product = (Key, [(String, usize); 2]);
pub(super) struct Imports {
    /// Structured imports have no executable recipe until projection.
    pub(super) pending: BTreeMap<Key, String>,
    pub(super) bindings: BTreeMap<String, (Key, migration::BindingPlan)>,
    pub protocols: Vec<Protocol>,
    pub products: Vec<Product>,
    pub words: BTreeMap<String, (Key, Option<crate::session::protocol::Computation>)>,
    pub actions: BTreeMap<String, (Key, usize, Action)>,
    pub capacity: u64,
    pub data: data::Data,
}
impl Imports {
    pub fn resolve(
        ast: &AstFile,
        authorized: &BTreeMap<String, ImportAssumption>,
        d: &mut ModuleDiagnostic,
    ) -> Result<Self> {
        let mut symbols = BTreeSet::new();
        let mut modules = BTreeSet::new();
        let mut types = BTreeMap::new();
        let mut predicates = vec![];
        let mut protocols = vec![];
        let mut pairs = vec![];
        let mut functions = vec![];
        let mut data = data::Data::default();
        for (import, span) in &ast.imports {
            let (path, local) = import
                .rsplit_once("::")
                .ok_or_else(|| Error::Import(import.clone()))?;
            let module = authorized.get(path).ok_or_else(|| {
                d.dependency = Some(path.into());
                Error::Import(path.into())
            })?;
            if !symbols.insert(local)
                || local == "len"
                || ast.structs.iter().any(|s| s.name == local)
                || ast.functions.iter().any(|f| f.name == local)
            {
                d.primary = Some(*span);
                d.dependency = Some(path.into());
                return Err(Error::Import(import.clone()));
            }
            modules.insert(path);
            let key = Key::Named {
                module: module.summary.module().identity.clone(),
                name: local.into(),
            };
            if module.summary.opaque_types().contains(&key) {
                if module.summary.contracts().packages.contains(&key)
                    || module.summary.contracts().segments.contains(&key)
                    || module.summary.contracts().trees.contains(&key)
                {
                    protocols.push(Protocol {
                        ty: local.into(),
                        predicate: None,
                        key: key.clone(),
                        nominal: key,
                    });
                } else {
                    types.insert(key, local);
                }
            } else if let Some(parts) = module.summary.contracts().products.get(&key) {
                pairs.push((key, parts));
            } else if let Some(record) = module
                .summary
                .module()
                .types
                .iter()
                .find(|r| r.identity == key)
            {
                data.declare(record, *span).ok_or_else(|| {
                    d.target(&key);
                    d.primary = Some(*span);
                    Error::Import(import.clone())
                })?;
            } else if let Some(params) = module.summary.contracts().predicates.get(&key) {
                let [Ty::Nominal(nominal)] = params.as_slice() else {
                    return Err(Error::Import(import.clone()));
                };
                predicates.push((key, local, nominal));
            } else if let Some(f) = module
                .summary
                .module()
                .functions
                .iter()
                .find(|f| f.identity == key)
            {
                functions.push((local, f, module));
            } else {
                d.target(&key);
                d.primary = Some(*span);
                return Err(Error::Import(import.clone()));
            }
        }
        if modules.len() != authorized.len() {
            return Err(reject("extraneous authorization"));
        }
        // Pair by qualified identity, never declaration order. Two predicates
        // for one type would make a local owner token ambiguous.
        for (predicate_key, predicate, nominal) in predicates {
            let ty = types
                .remove(nominal)
                .ok_or(reject("missing or ambiguous opaque type import"))?;
            protocols.push(Protocol {
                ty: ty.into(),
                predicate: Some(predicate.into()),
                key: predicate_key,
                nominal: nominal.clone(),
            });
        }
        if !types.is_empty() {
            return Err(reject("missing predicate import"));
        }
        let mut products = vec![];
        for (key, parts) in pairs {
            let component = |(field, ty): &(String, Key)| {
                let id = protocols
                    .iter()
                    .position(|p| p.predicate.is_none() && &p.nominal == ty)
                    .ok_or(reject("missing product component import"))?;
                Ok((field.clone(), id))
            };
            products.push((key, [component(&parts[0])?, component(&parts[1])?]));
        }
        let mut pending = BTreeMap::new();
        let mut actions = BTreeMap::new();
        let mut words = BTreeMap::new();
        let mut capacity = 1;
        for (local, f, module) in functions {
            if protocols.is_empty() && word_only(f, module) {
                words.insert(
                    local.into(),
                    (
                        f.identity.clone(),
                        module.computations.get(&f.identity).cloned(),
                    ),
                );
                continue;
            }
            let mut owners = f
                .parameters
                .iter()
                .chain([&f.result])
                .filter_map(|t| match t {
                    Ty::Own(inner) => Some(inner.as_ref()),
                    _ => None,
                });
            let declarations = module.summary.contracts();
            let recursive = |t: &Ty| matches!(t, Ty::Nominal(k) if declarations.segments.contains(k) || declarations.trees.contains(k));
            let product = matches!(&f.result, Ty::Nominal(k) if declarations.products.get(k).is_some_and(|parts| parts.iter().any(|(_,ty)| declarations.trees.contains(ty))));
            if owners.clone().any(recursive) || product {
                let imported = |ty: &Ty| {
                    protocols.iter().any(|p| {
                        p.predicate.is_none() && matches!(ty, Ty::Nominal(k) if k == &p.nominal)
                    })
                };
                if !declarations
                    .functions
                    .get(&f.identity)
                    .is_some_and(|c| plain_signature(f, c))
                    || !owners.all(imported)
                    || (product
                        && !products
                            .iter()
                            .any(|(k, _)| matches!(&f.result, Ty::Nominal(key) if k == key)))
                {
                    d.target(&f.identity);
                    return Err(Error::Import(local.into()));
                }
                pending.insert(f.identity.clone(), local.into());
                continue;
            }
            if f.parameters.iter().chain([&f.result]).any(
                |t| matches!(t, Ty::Nominal(k) if module.summary.contracts().packages.contains(k)),
            ) {
                let imported = |k: &Key| {
                    module.summary.contracts().packages.contains(k)
                        && protocols
                            .iter()
                            .any(|p| p.predicate.is_none() && &p.nominal == k)
                };
                if !module
                    .summary
                    .contracts()
                    .functions
                    .get(&f.identity)
                    .is_some_and(|c| plain_signature(f, c))
                    || !f
                        .parameters
                        .iter()
                        .all(|ty| matches!(ty, Ty::Nominal(k) if imported(k)))
                    || !match &f.result {
                        Ty::Integer(I::U64) => true,
                        Ty::Nominal(k) => imported(k) || products.iter().any(|(p, _)| p == k),
                        _ => false,
                    }
                {
                    d.target(&f.identity);
                    return Err(Error::Import(local.into()));
                }
                pending.insert(f.identity.clone(), local.into());
                continue;
            }
            if let Some(op) = data.operation(f, module, &protocols) {
                if let data::OutputKind::View(bound) = op.result {
                    capacity = capacity.max(bound);
                }
                data.operations.insert(local.into(), op);
                continue;
            }
            let (index, action) = classify(f, module, &protocols).ok_or_else(|| {
                d.target(&f.identity);
                Error::Import(local.into())
            })?;
            if let Action::View(bound) = action {
                capacity = capacity.max(bound);
            }
            actions.insert(local.into(), (f.identity.clone(), index, action));
        }
        if pending.is_empty()
            && actions.is_empty()
            && words.is_empty()
            && data.operations.is_empty()
        {
            return Err(reject("missing authorized operations"));
        }
        Ok(Self {
            pending,
            bindings: BTreeMap::new(),
            protocols,
            products,
            words,
            actions,
            capacity,
            data,
        })
    }
}

// A word-only import can hide local resources, but must have *known*
// empty external effects. Without a separately issued computation the
// application must still prove its assertions for an arbitrary return.
fn word_only(f: &InterfaceFunction, m: &ImportAssumption) -> bool {
    let Some(c) = m.summary.contracts().functions.get(&f.identity) else {
        return false;
    };
    let Some(e) = m.effects.get(&f.identity) else {
        return false;
    };
    f.calling_convention == crate::HirCallingConvention::Nera
        && match m.computations.get(&f.identity) {
            Some(relation) => c.ensures.is_empty() && relation.signature(f),
            None => f.parameters == [Ty::Integer(I::U64)],
        }
        && f.result == Ty::Integer(I::U64)
        && f.borrow_result.is_none()
        && f.borrow_result_alternatives.is_empty()
        && c.requires.is_empty()
        && c.entry_trust.is_empty()
        && c.predicates.is_empty()
        && c.sealed_slice.is_none()
        && c.reads.is_none()
        && c.writes.is_none()
        && c.ensures.iter().all(|clause| {
            matches!(clause.root, Root::Pure(_))
                && clause.binders.is_empty()
                && clause.assertions.is_empty()
                && clause.terms.iter().all(|(_, term)| {
                    matches!(
                        term,
                        Term::U64(_)
                            | Term::Observe(
                                Observation::Value(Output | Parameter(0)) | Observation::Entry(0)
                            )
                            | Term::Equal(_, _)
                            | Term::LessOrEqual(_, _)
                            | Term::LessThan(_, _)
                            | Term::Or(_)
                    )
                })
        })
        && !m.exits.contains_key(&f.identity)
        && e.may_read.is_empty()
        && e.may_write.is_empty()
        && e.may_free.is_empty()
}

pub(super) fn upper_bound(clause: &Clause) -> bool {
    let Root::Pure(i) = clause.root else {
        return false;
    };
    let Term::LessOrEqual(a, b) = clause.terms[i].1 else {
        return false;
    };
    matches!(
        clause.terms[a].1,
        Term::Observe(Observation::Length {
            source: Output,
            entry: false
        })
    ) && matches!(
        clause.terms[b].1,
        Term::Observe(Observation::Entry(1) | Observation::Value(Parameter(1)))
    )
}
// Historical comparison only. Neither replay nor delegation may select it.
#[cfg(test)]
fn package_action(
    f: &InterfaceFunction,
    m: &ImportAssumption,
    protocols: &[Protocol],
    products: &[Product],
    c: &FunctionContract,
) -> Option<(usize, Action)> {
    if !plain_signature(f, c) {
        return None;
    }
    let e = m.effects.get(&f.identity)?;
    let exit = m.exits.get(&f.identity)?;
    let touched = e.may_read.union(&e.may_write);
    use EffectTarget::{Fresh, Parameter as Input, ResultBuffer};
    let resolve = |key: &Key| {
        let index = protocols
            .iter()
            .position(|p| p.predicate.is_none() && &p.nominal == key)?;
        (m.summary.opaque_types().contains(key) && m.summary.contracts().packages.contains(key))
            .then_some(index)
    };
    if matches!(
        exit,
        SealedExit::TreePairCreated | SealedExit::TreeTransferred
    ) {
        let Ty::Nominal(dest) = &f.result else {
            return None;
        };
        let product = products.iter().position(|(k, _)| k == dest)?;
        let [(_, a), (_, b)] = &products[product].1;
        let key = &protocols[*a].nominal;
        if *exit == SealedExit::TreeTransferred {
            let owner = Ty::Own(Box::new(Ty::Nominal(key.clone())));
            return (a == b
                && f.parameters == [owner.clone(), owner]
                && m.summary.contracts().products.contains_key(dest)
                && m.summary.contracts().trees.contains(key)
                && m.summary.opaque_types().contains(key)
                && e.may_free.is_empty()
                && e.may_read == [Input(0), Input(1)].into()
                && e.may_write == [Input(0), Input(1), ResultBuffer(0)].into())
            .then_some((*a, Action::TreeTransfer(product)));
        }
        return (a == b
            && f.parameters.is_empty()
            && m.summary.contracts().products.contains_key(dest)
            && m.summary.contracts().trees.contains(key)
            && m.summary.opaque_types().contains(key)
            && e.may_free.is_empty()
            && e.may_write == [Fresh, ResultBuffer(0)].into()
            && e.may_read.iter().all(|x| *x == Fresh))
        .then_some((*a, Action::TreePair(product)));
    }
    if matches!(
        exit,
        SealedExit::TreeCreated | SealedExit::TreeReturned | SealedExit::TreeReleased
    ) {
        let (ty, action) = match (f.parameters.as_slice(), &f.result, exit) {
            ([], Ty::Own(t), SealedExit::TreeCreated)
                if e.may_free.is_empty() && touched.clone().all(|x| *x == Fresh) =>
            {
                (t, Action::PackageCreate)
            }
            ([Ty::Own(t)], Ty::Integer(I::U64), SealedExit::TreeReleased)
                if e.may_free == [Input(0)].into() && touched.clone().all(|x| *x == Input(0)) =>
            {
                (t, Action::PackageRelease)
            }
            (
                [
                    Ty::Own(t),
                    Ty::RawPointer { pointee: end, .. },
                    Ty::RawPointer { pointee: prior, .. },
                    Ty::Integer(I::U64),
                    Ty::Integer(I::U64),
                ],
                Ty::Own(dest),
                SealedExit::TreeReturned,
            ) if t == dest
                && t == end
                && t == prior
                && e.may_free.is_empty()
                && e.may_write.is_empty()
                && e.may_read.iter().all(|x| *x == Input(0)) =>
            {
                (t, Action::TreeReturn)
            }
            _ => return None,
        };
        let Ty::Nominal(key) = ty.as_ref() else {
            return None;
        };
        let index = protocols
            .iter()
            .position(|p| p.predicate.is_none() && &p.nominal == key)?;
        return (m.summary.opaque_types().contains(key)
            && m.summary.contracts().trees.contains(key))
        .then_some((index, action));
    }
    if matches!(
        exit,
        SealedExit::SegmentCreated
            | SealedExit::SegmentReleased
            | SealedExit::SegmentReturned
            | SealedExit::SegmentExtracted
            | SealedExit::SegmentInserted
    ) {
        let (ty, op) = match (f.parameters.as_slice(), &f.result, exit) {
            ([], Ty::Own(t), SealedExit::SegmentCreated)
                if e.may_free.is_empty() && touched.clone().all(|t| *t == Fresh) =>
            {
                (t, Action::PackageCreate)
            }
            ([Ty::Own(t), Ty::Own(item)], Ty::Own(dest), SealedExit::SegmentInserted)
                if t == dest
                    && t == item
                    && e.may_free.is_empty()
                    && e.may_read == [Input(0)].into()
                    && e.may_write == [Input(0), Input(1)].into() =>
            {
                (t, Action::SegmentInsert)
            }
            ([Ty::Own(t), Ty::Integer(I::U64)], Ty::Own(dest), SealedExit::SegmentExtracted)
                if t == dest
                    && e.may_free.is_empty()
                    && e.may_read == [Input(0)].into()
                    && e.may_write == [Input(0)].into() =>
            {
                (t, Action::SegmentExtract)
            }
            ([Ty::Own(t), coordinates @ ..], Ty::Integer(I::U64), SealedExit::SegmentReleased)
                if matches!(coordinates.len(), 1 | 2)
                    && coordinates
                        .iter()
                        .all(|ty| matches!(ty,Ty::RawPointer{pointee,..} if pointee==t))
                    && e.may_free == [Input(0)].into()
                    && touched.clone().all(|t| *t == Input(0)) =>
            {
                (t, Action::SegmentRelease(coordinates.len()))
            }
            (
                [
                    Ty::Own(t),
                    Ty::RawPointer { pointee: end, .. },
                    Ty::RawPointer {
                        pointee: before, ..
                    },
                    Ty::Integer(I::U64),
                ],
                Ty::Own(dest),
                SealedExit::SegmentReturned,
            ) if t == end
                && t == before
                && t == dest
                && e.may_free.is_empty()
                && e.may_write.is_empty()
                && e.may_read.iter().all(|x| *x == Input(0)) =>
            {
                (t, Action::SegmentReturn)
            }
            _ => return None,
        };
        let Ty::Nominal(key) = ty.as_ref() else {
            return None;
        };
        let index = protocols
            .iter()
            .position(|p| p.predicate.is_none() && &p.nominal == key)?;
        return (m.summary.opaque_types().contains(key)
            && m.summary.contracts().segments.contains(key))
        .then_some((index, op));
    }
    let (key, op) = match (f.parameters.as_slice(), &f.result, exit) {
        ([], Ty::Nominal(key), SealedExit::PackageCreated)
            if e.may_free.is_empty()
                && touched
                    .clone()
                    .all(|t| matches!(t, Fresh | ResultBuffer(0))) =>
        {
            (key, Action::PackageCreate)
        }
        ([Ty::Nominal(key)], Ty::Nominal(dest), SealedExit::PackageReturned)
            if e.may_free.is_empty()
                && touched
                    .clone()
                    .all(|t| matches!(t, Input(0) | ResultBuffer(0))) =>
        {
            (key, Action::PackageMove(resolve(dest)?))
        }
        ([Ty::Nominal(key)], Ty::Nominal(dest), SealedExit::PackageSplit)
            if e.may_free.is_empty()
                && touched
                    .clone()
                    .all(|t| matches!(t, Input(0) | ResultBuffer(0))) =>
        {
            let parts = products.iter().position(|(k, _)| k == dest)?;
            if !m.summary.contracts().products.contains_key(dest) {
                return None;
            }
            (key, Action::PackageSplit(parts))
        }
        ([Ty::Nominal(key), Ty::Nominal(other)], Ty::Nominal(dest), SealedExit::PackageMerged)
            if e.may_free.is_empty()
                && touched
                    .clone()
                    .all(|t| matches!(t, Input(0 | 1) | ResultBuffer(0))) =>
        {
            (
                key,
                Action::PackageMerge {
                    second: resolve(other)?,
                    dest: resolve(dest)?,
                },
            )
        }
        ([Ty::Nominal(key)], Ty::Integer(I::U64), SealedExit::PackageReleased)
            if e.may_free == [Input(0)].into() && touched.clone().all(|t| *t == Input(0)) =>
        {
            (key, Action::PackageRelease)
        }
        _ => return None,
    };
    Some((resolve(key)?, op))
}

fn classify(
    f: &InterfaceFunction,
    m: &ImportAssumption,
    protocols: &[Protocol],
) -> Option<(usize, Action)> {
    let c = m.summary.contracts().functions.get(&f.identity)?;
    let resolve = |key: &Key| {
        let index = protocols
            .iter()
            .position(|p| p.predicate.is_some() && &p.key == key)?;
        let protocol = &protocols[index];
        let ty = Ty::Nominal(protocol.nominal.clone());
        (m.summary.opaque_types().contains(&protocol.nominal)
            && m.summary.contracts().predicates.get(key)?.as_slice() == std::slice::from_ref(&ty))
        .then_some((index, ty))
    };
    let predicate = &c.predicates.first()?.predicate;
    let (index, ty) = resolve(predicate)?;
    let effects = m.effects.get(&f.identity)?;
    let exit = m.exits.get(&f.identity)?;
    if !c.entry_trust.is_empty()
        || f.borrow_result.is_some()
        || !f.borrow_result_alternatives.is_empty()
    {
        return None;
    }
    let owner = Ty::Own(Box::new(ty.clone()));
    let reference = |t| Ty::Reference {
        pointee: Box::new(t),
        mutability: Mutable,
    };
    let borrowed = reference(ty.clone());
    let slice = reference(Ty::Slice {
        element: Box::new(Ty::Integer(I::U64)),
        mutability: Mutable,
    });
    let pre = PredicateUse {
        predicate: predicate.clone(),
        side: Side::Requires,
        resources: vec![Parameter(0)],
    };
    let post = PredicateUse {
        side: Side::Ensures,
        ..pre.clone()
    };
    let input = EffectTarget::Parameter(0);
    let touched = effects.may_read.union(&effects.may_write);
    if f.parameters.is_empty()
        && f.result == owner
        && *exit == SealedExit::FreshOwner
        && c.requires.is_empty()
        && c.predicates
            == [PredicateUse {
                resources: vec![Output],
                ..post.clone()
            }]
        && effects.may_free.is_empty()
        && touched.clone().all(|r| *r == EffectTarget::Fresh)
    {
        return Some((index, Action::Create));
    }
    if *exit == SealedExit::ReplacedInput {
        let [before, after] = c.predicates.as_slice() else {
            return None;
        };
        let (dest, result) = resolve(&after.predicate)?;
        return (f.parameters == [owner]
            && f.result == Ty::Own(Box::new(result))
            && c.requires.is_empty()
            && *before == pre
            && after.side == Side::Ensures
            && after.resources == [Output]
            && effects.may_free == [input].into()
            && touched
                .into_iter()
                .all(|r| matches!(r, EffectTarget::Parameter(0) | EffectTarget::Fresh)))
        .then_some((index, Action::Replace(dest)));
    }
    if touched.into_iter().any(|r| *r != input) {
        return None;
    }
    if f.parameters == [owner]
        && f.result == Ty::Unit
        && *exit == SealedExit::ReleasedInput
        && c.requires.is_empty()
        && c.predicates == [pre.clone()]
        && effects.may_free == [input].into()
    {
        return Some((index, Action::Consume));
    }
    if !effects.may_free.is_empty() || c.predicates != [pre, post] {
        return None;
    }
    if f.parameters == [borrowed.clone()]
        && f.result == Ty::Unit
        && *exit == SealedExit::LiveInput
        && c.requires.is_empty()
    {
        return Some((index, Action::Restore));
    }
    if f.parameters != [borrowed, Ty::Integer(I::Usize)]
        || f.result != slice
        || *exit != SealedExit::InputView
        || c.sealed_slice
            != Some(SealedSlice {
                restore_parameter: 0,
                access: crate::BorrowAccess::Mutable,
            })
        || !c.ensures.iter().any(upper_bound)
    {
        return None;
    }
    let [bound] = c.requires.as_slice() else {
        return None;
    };
    let (source, limit) = bound.usize_parameter_limit()?;
    (matches!(
        source,
        Observation::Value(Parameter(1)) | Observation::Entry(1)
    ) && (1..=64).contains(&limit))
    .then_some((index, Action::View(limit)))
}

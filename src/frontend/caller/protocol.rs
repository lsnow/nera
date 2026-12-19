//! Match complete, typed import patterns, never source spellings. An
//! unsupported precondition, authority or effect rejects the whole import.
use super::*;
use crate::{HirIntegerType as I, HirMutability::Mutable, InterfaceFunction};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Action {
    Create,
    View(u64),
    Restore,
    Consume,
}
pub(super) struct Imports {
    pub ty: String,
    pub predicate: String,
    pub predicate_key: Key,
    pub actions: BTreeMap<String, (Key, Action)>,
    pub capacity: u64,
}
impl Imports {
    pub fn resolve(
        ast: &AstFile,
        authorized: &BTreeMap<String, ImportAssumption>,
        d: &mut ModuleDiagnostic,
    ) -> Result<Self> {
        let mut symbols = BTreeSet::new();
        let mut modules = BTreeSet::new();
        let mut ty = None;
        let mut predicate = None;
        let mut functions = vec![];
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
            if module.summary.opaque_types().contains(&key) && ty.is_none() {
                ty = Some((key, local));
            } else if module.summary.contracts().predicates.contains_key(&key)
                && predicate.is_none()
            {
                predicate = Some((key, local));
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
        let (nominal, ty) = ty.ok_or(reject("missing opaque type import"))?;
        let (pred, predicate) = predicate.ok_or(reject("missing predicate import"))?;
        let pointee = Ty::Nominal(nominal.clone());
        let mut actions = BTreeMap::new();
        let mut capacity = 1;
        for (local, f, module) in functions {
            if !module.summary.opaque_types().contains(&nominal)
                || module
                    .summary
                    .contracts()
                    .predicates
                    .get(&pred)
                    .map(Vec::as_slice)
                    != Some(std::slice::from_ref(&pointee))
            {
                d.target(&f.identity);
                d.reason = ModuleReason::PredicateResponsibility;
                return Err(reject("inconsistent sealed dependency"));
            }
            let action = classify(f, module, &pred, &pointee).ok_or_else(|| {
                d.target(&f.identity);
                Error::Import(local.into())
            })?;
            if let Action::View(bound) = action {
                capacity = capacity.max(bound);
            }
            actions.insert(local.into(), (f.identity.clone(), action));
        }
        if actions.is_empty() {
            return Err(reject("missing authorized operations"));
        }
        Ok(Self {
            ty: ty.into(),
            predicate: predicate.into(),
            predicate_key: pred,
            actions,
            capacity,
        })
    }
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
fn classify(
    f: &InterfaceFunction,
    m: &ImportAssumption,
    predicate: &Key,
    ty: &Ty,
) -> Option<Action> {
    let c = m.summary.contracts().functions.get(&f.identity)?;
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
        return Some(Action::Create);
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
        return Some(Action::Consume);
    }
    if !effects.may_free.is_empty() || c.predicates != [pre, post] {
        return None;
    }
    if f.parameters == [borrowed.clone()]
        && f.result == Ty::Unit
        && *exit == SealedExit::LiveInput
        && c.requires.is_empty()
    {
        return Some(Action::Restore);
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
    .then_some(Action::View(limit))
}

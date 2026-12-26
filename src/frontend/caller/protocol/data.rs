//! Transparent coordinates are typed Copy data. An imported record is never a
//! protocol token, even if one of its fields is a raw address into a live owner.
use super::*;
use crate::{DropCapability, InterfaceNominalKind, InterfaceTypeDeclaration, ValueCapability};

#[derive(Default)]
pub(in crate::frontend::caller) struct Data {
    pub records: BTreeMap<Key, AstStruct>,
    pub operations: BTreeMap<String, Operation>,
}

#[derive(PartialEq, Eq)]
pub(in crate::frontend::caller) struct Operation {
    pub target: Key,
    pub receiver: Receiver,
    pub arguments: Vec<T>,
    pub result: OutputKind,
}

#[derive(PartialEq, Eq)]
pub(in crate::frontend::caller) enum Receiver {
    Sealed(usize),
    Storage {
        ty: T,
        requirements: Vec<Comparison>,
    },
}

#[derive(PartialEq, Eq)]
pub(in crate::frontend::caller) struct Comparison {
    pub predicate: AstIntegerPredicate,
    pub left: Operand,
    pub right: Operand,
}

#[derive(PartialEq, Eq)]
pub(in crate::frontend::caller) enum Operand {
    Argument(usize),
    Literal(u64),
}

#[derive(PartialEq, Eq)]
pub(in crate::frontend::caller) enum OutputKind {
    Value(T),
    View(u64),
}

fn scalar(ty: &Ty) -> Option<T> {
    match ty {
        Ty::Integer(I::Usize) => Some(T::Usize),
        Ty::Integer(I::U64) => Some(T::U64),
        Ty::Bool => Some(T::Bool),
        _ => None,
    }
}

impl Data {
    pub fn declare(&mut self, record: &InterfaceTypeDeclaration, span: ByteSpan) -> Option<()> {
        let Key::Named { name, .. } = &record.identity else {
            return None;
        };
        let InterfaceNominalKind::Struct { fields } = &record.kind else {
            return None;
        };
        if fields.is_empty()
            || record.capabilities.value != ValueCapability::Copy
            || record.capabilities.drop != DropCapability::TrivialDrop
        {
            return None;
        }
        let fields = fields
            .iter()
            .map(|field| {
                let ty = match &field.ty {
                    Ty::RawPointer {
                        pointee,
                        mutability: Mutable,
                    } if **pointee == Ty::Integer(I::U64) => T::RawU64,
                    Ty::Array { element, length }
                        if **element == Ty::Integer(I::U64) && (1..=64).contains(length) =>
                    {
                        T::Array {
                            element: Box::new(T::U64),
                            length: *length,
                        }
                    }
                    ty => scalar(ty)?,
                };
                Some(AstStructField {
                    name: field.name.clone(),
                    ty,
                    span,
                })
            })
            .collect::<Option<_>>()?;
        self.records.insert(
            record.identity.clone(),
            AstStruct {
                opaque: false,
                name: name.clone(),
                generics: vec![],
                fields,
                span,
            },
        );
        Some(())
    }
    pub fn parameter(&self, ty: &T) -> bool {
        matches!(ty, T::Named(n) if self.records.values().any(|r| &r.name == n))
    }
    fn ty(&self, ty: &Ty) -> Option<T> {
        match ty {
            Ty::Nominal(key) => Some(T::Named(self.records.get(key)?.name.clone())),
            ty => scalar(ty),
        }
    }
    pub fn constructible(&self, name: &str) -> bool {
        self.records
            .values()
            .find(|r| r.name == name)
            .is_none_or(|r| r.fields.iter().all(|f| f.ty != T::RawU64))
    }
    pub fn raw_field(&self, name: &str) -> bool {
        self.records
            .values()
            .any(|r| r.fields.iter().any(|f| f.name == name && f.ty == T::RawU64))
    }
    // Resolve the exact nominal types; a missing public declaration cannot
    // be inferred from matching field names, offsets, or a buffer size.
    pub fn operation(
        &self,
        f: &InterfaceFunction,
        module: &ImportAssumption,
        protocols: &[Protocol],
    ) -> Option<Operation> {
        let shape = match module.exits.get(&f.identity)? {
            SealedExit::InitializedInput => Shape::Storage,
            SealedExit::InitializedResult => Shape::Buffer,
            SealedExit::LiveInput => Shape::Value,
            SealedExit::InputView => Shape::View,
            _ => return None,
        };
        self.typed_operation(f, module, protocols, shape)
    }
    pub(super) fn typed_operation(
        &self,
        f: &InterfaceFunction,
        module: &ImportAssumption,
        protocols: &[Protocol],
        shape: Shape,
    ) -> Option<Operation> {
        use EffectTarget::{Parameter as Arg, ResultBuffer};
        let [
            Ty::Reference {
                pointee,
                mutability: Mutable,
            },
            args @ ..,
        ] = f.parameters.as_slice()
        else {
            return None;
        };
        let Ty::Nominal(nominal) = &**pointee else {
            return None;
        };
        let contracts = module.summary.contracts();
        let c = contracts.functions.get(&f.identity)?;
        let e = module.effects.get(&f.identity)?;
        if f.calling_convention != crate::HirCallingConvention::Nera
            || f.borrow_result.is_some()
            || !f.borrow_result_alternatives.is_empty()
            || !c.entry_trust.is_empty()
            || !e.may_free.is_empty()
        {
            return None;
        }
        let arguments = args
            .iter()
            .map(|t| self.ty(t))
            .collect::<Option<Vec<_>>>()?;
        if shape == Shape::Storage {
            let record = self.records.get(nominal)?;
            if !self.constructible(&record.name)
                || !c.predicates.is_empty()
                || c.sealed_slice.is_some()
                || !e.may_read.union(&e.may_write).all(|t| *t == Arg(0))
                || !arguments.iter().all(|arg| matches!(arg, T::U64 | T::Usize))
            {
                return None;
            }
            let requirements = c
                .requires
                .iter()
                .map(|clause| comparison(clause, &arguments))
                .collect::<Option<_>>()?;
            return Some(Operation {
                target: f.identity.clone(),
                receiver: Receiver::Storage {
                    ty: T::Named(record.name.clone()),
                    requirements,
                },
                arguments,
                result: OutputKind::Value(scalar(&f.result)?),
            });
        }
        let protocol = protocols
            .iter()
            .position(|p| p.predicate.is_some() && &p.nominal == nominal)?;
        let key = &protocols[protocol].key;
        let expected = [Side::Requires, Side::Ensures].map(|side| PredicateUse {
            predicate: key.clone(),
            side,
            resources: vec![Parameter(0)],
        });
        let readable = |x: &EffectTarget| match x {
            Arg(0) => true,
            Arg(i) => matches!(f.parameters.get(*i as usize), Some(Ty::Nominal(_))),
            _ => false,
        };
        if !c.requires.is_empty()
            || !module.summary.opaque_types().contains(nominal)
            || contracts.predicates.get(key)?.as_slice() != std::slice::from_ref(&**pointee)
            || c.predicates != expected
            || !e.may_read.iter().all(readable)
        {
            return None;
        }
        let result = match (&f.result, shape, &c.sealed_slice) {
            (
                Ty::Reference {
                    pointee,
                    mutability: Mutable,
                },
                Shape::View,
                Some(SealedSlice {
                    restore_parameter: 0,
                    access: crate::BorrowAccess::Mutable,
                }),
            ) if matches!(&**pointee, Ty::Slice{element,mutability:Mutable} if **element==Ty::Integer(I::U64))
                && matches!(arguments.as_slice(), [T::Named(_)])
                && e.may_write.is_empty() =>
            {
                OutputKind::View(c.ensures.iter().find_map(length_limit)?)
            }
            (ty, Shape::Value | Shape::Buffer, None) => {
                let result = self.ty(ty)?;
                let record = matches!(result, T::Named(_));
                if record != (shape == Shape::Buffer)
                    || record != e.may_write.contains(&ResultBuffer(0))
                    || !(record || arguments.iter().any(|arg| self.parameter(arg)))
                    || !e
                        .may_write
                        .iter()
                        .all(|x| matches!(x, Arg(0)) || (record && matches!(x, ResultBuffer(0))))
                {
                    return None;
                }
                OutputKind::Value(result)
            }
            _ => return None,
        };
        Some(Operation {
            target: f.identity.clone(),
            receiver: Receiver::Sealed(protocol),
            arguments,
            result,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    Storage,
    Buffer,
    Value,
    View,
}

// Every admitted requires clause becomes an actual check, not an assumption.
fn comparison(c: &Clause, args: &[T]) -> Option<Comparison> {
    let Root::Pure(root) = c.root else {
        return None;
    };
    if !c.binders.is_empty() || !c.assertions.is_empty() {
        return None;
    }
    let (Ty::Bool, term) = c.terms.get(root)? else {
        return None;
    };
    let (predicate, left, right) = match *term {
        Term::LessThan(a, b) => (AstIntegerPredicate::LessThan, a, b),
        Term::LessOrEqual(a, b) => (AstIntegerPredicate::LessOrEqual, a, b),
        _ => return None,
    };
    let operand = |id: usize| match c.terms.get(id)? {
        (Ty::Integer(I::Usize), Term::U64(k)) => Some(Operand::Literal(*k)),
        (
            Ty::Integer(I::Usize),
            Term::Observe(Observation::Value(Parameter(i)) | Observation::Entry(i)),
        ) => {
            let j = (*i as usize).checked_sub(1)?;
            (args.get(j) == Some(&T::Usize)).then_some(Operand::Argument(j))
        }
        _ => None,
    };
    Some(Comparison {
        predicate,
        left: operand(left)?,
        right: operand(right)?,
    })
}

// A proved disjunction of exact lengths implies the maximum of *all* arms.
// The caller gets every length up to that maximum, not a successful lookup.
fn length_limit(c: &Clause) -> Option<u64> {
    let Root::Pure(root) = c.root else {
        return None;
    };
    if !c.binders.is_empty() || !c.assertions.is_empty() {
        return None;
    }
    let mut bounds = Vec::<Option<u64>>::new();
    for (ty, term) in &c.terms {
        let limit = match (ty, term) {
            (Ty::Bool, Term::Equal(l, r)) => match (c.terms.get(*l)?, c.terms.get(*r)?) {
                (
                    (
                        Ty::Integer(I::Usize),
                        Term::Observe(Observation::Length {
                            source: Output,
                            entry: false,
                        }),
                    ),
                    (Ty::Integer(I::Usize), Term::U64(k)),
                ) => Some(*k),
                _ => None,
            },
            (Ty::Bool, Term::Or(arms)) if !arms.is_empty() => arms
                .iter()
                .try_fold(0, |n, &a| Some(n.max((*bounds.get(a)?)?))),
            _ => None,
        };
        bounds.push(limit);
    }
    bounds
        .get(root)
        .copied()
        .flatten()
        .filter(|n| (1..=64).contains(n))
}

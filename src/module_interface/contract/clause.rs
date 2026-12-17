//! Clause-local, child-first coordinates. Sharing is preserved without
//! recursively expanding the specification DAG or exposing arena offsets.
use super::*;
use crate::{
    HirFieldId, HirSpecClause, HirSpecSnapshot as S, HirSpecTermKind as T, SpecAssertionKind as A,
    SpecMemoryProjection as P,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Observation {
    Value(InterfaceBinder),
    Entry(u32),
    Length {
        source: InterfaceBinder,
        entry: bool,
    },
    Memory {
        source: InterfaceBinder,
        old: bool,
        path: MemoryPath,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemoryPath {
    Cell,
    Index(crate::SpecMemoryIndex),
    Fields(Vec<String>),
    /// A logical scalar, not an address or field ordinal. Scoped by the
    /// exporting module and the source's nominal type. Rebind privately.
    Abstract(u32),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Bool(bool),
    U64(u64),
    Binder(usize),
    Observe(Observation),
    CheckedAdd(usize, usize),
    CheckedSub(usize, usize),
    CheckedScale(usize, u64),
    RangeContains([usize; 4]),
    RangeDisjoint([usize; 4]),
    Equal(usize, usize),
    LessThan(usize, usize),
    LessOrEqual(usize, usize),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Root {
    Pure(usize),
    Assertion(usize),
}
pub type Assertion = A<usize, usize, usize, Observation, InterfaceType>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub binders: Vec<InterfaceType>,
    pub terms: Vec<(InterfaceType, Term)>,
    pub assertions: Vec<Assertion>,
    pub root: Root,
}
impl Clause {
    /// Recognize only a typed, direct entry `usize` upper bound. Follow the
    /// logical edges; no inference from the size or order of the term table.
    pub(crate) fn usize_parameter_limit(&self) -> Option<(&Observation, u64)> {
        if !self.assertions.is_empty() || !self.binders.is_empty() {
            return None;
        }
        let Root::Pure(root) = self.root else {
            return None;
        };
        let (InterfaceType::Bool, Term::LessOrEqual(left, right)) = self.terms.get(root)? else {
            return None;
        };
        let (ty, Term::Observe(source)) = self.terms.get(*left)? else {
            return None;
        };
        let (rhs, Term::U64(limit)) = self.terms.get(*right)? else {
            return None;
        };
        if *ty != InterfaceType::Integer(crate::HirIntegerType::Usize)
            || ty != rhs
            || !matches!(
                source,
                Observation::Value(InterfaceBinder::Parameter(_)) | Observation::Entry(_)
            )
        {
            return None;
        }
        Some((source, *limit))
    }

    pub(super) fn footprint(&self) -> Option<bool> {
        if let Root::Assertion(i) = self.root
            && let A::Footprint { write, .. } = self.assertions[i]
        {
            Some(write)
        } else {
            None
        }
    }
}

pub(super) type Observations = BTreeMap<HirFieldId, u32>;
impl Projector<'_> {
    fn scalar(&self, ty: HirTypeId) -> Result<InterfaceType> {
        match self.hir.type_kind(ty) {
            Some(HirTypeKind::Bool) => Ok(InterfaceType::Bool),
            Some(HirTypeKind::Integer(integer)) => Ok(InterfaceType::Integer(*integer)),
            _ => Err(invalid("non-scalar contract term or memory layout")),
        }
    }
    fn observe(
        &self,
        f: &HirFunction,
        s: S,
        observations: &mut Observations,
    ) -> Result<Observation> {
        use InterfaceBinder::{Parameter, Result as Output};
        let source = |i: Option<u32>| i.map_or(Output, Parameter);
        Ok(match s {
            S::EntryParameter { parameter, .. } => Observation::Entry(parameter),
            S::Local { local, .. } => Observation::Value(Parameter(
                f.body()
                    .and_then(|b| b.parameters.iter().position(|&p| p == local))
                    .ok_or(invalid("body-local contract observation"))? as u32,
            )),
            S::Result { .. } => Observation::Value(Output),
            S::Length {
                parameter, entry, ..
            } => Observation::Length {
                source: source(parameter),
                entry,
            },
            S::Memory {
                parameter,
                old,
                projection,
                ..
            } => {
                let field = |id| self.hir.field(id).unwrap();
                let opaque = |id| {
                    self.hir
                        .type_definition(field(id).owner)
                        .unwrap()
                        .opaque
                        .is_some()
                };
                let path = match projection {
                    P::Cell => MemoryPath::Cell,
                    P::Index(i) => MemoryPath::Index(i),
                    P::Field(id) if opaque(id) => {
                        let next = observations.len() as u32;
                        MemoryPath::Abstract(*observations.entry(id).or_insert(next))
                    }
                    P::Field(id) => MemoryPath::Fields(vec![field(id).name.clone()]),
                    P::Fields(path) => {
                        if path.fields().iter().copied().any(opaque) {
                            return Err(invalid("nested private field observation"));
                        }
                        MemoryPath::Fields(
                            path.fields()
                                .iter()
                                .map(|&id| field(id).name.clone())
                                .collect(),
                        )
                    }
                };
                Observation::Memory {
                    source: source(parameter),
                    old,
                    path,
                }
            }
            S::Opened { .. } | S::LoopEntry { .. } => {
                return Err(invalid("non-interface observation"));
            }
        })
    }

    pub(super) fn clause(
        &self,
        f: &HirFunction,
        c: &HirSpecClause,
        observations: &mut Observations,
    ) -> Result<Clause> {
        let specs = self.hir.specs();
        let mut binders = Vec::new();
        let mut binder_ids = BTreeMap::new();
        for b in specs
            .binders
            .iter()
            .filter(|b| b.owner == crate::HirSpecBinderOwner::Clause(c.id))
        {
            binder_ids.insert(b.id, binders.len());
            binders.push(self.scalar(b.ty)?);
        }
        let mut terms = Vec::new();
        let mut ids = BTreeMap::new();
        for node in specs.terms.iter().filter(|t| t.clause == c.id) {
            let t = |id| ids[id];
            let term = match &node.kind {
                T::Bool(b) => Term::Bool(*b),
                T::U64(n) => Term::U64(*n),
                T::Binder(i) => Term::Binder(binder_ids[i]),
                T::Snapshot(s) => Term::Observe(self.observe(f, *s, observations)?),
                T::CheckedAdd { left, right } => Term::CheckedAdd(t(left), t(right)),
                T::CheckedSub { left, right } => Term::CheckedSub(t(left), t(right)),
                T::CheckedScale { operand, stride } => Term::CheckedScale(t(operand), *stride),
                T::Equal { left, right } => Term::Equal(t(left), t(right)),
                T::LessThan { left, right } => Term::LessThan(t(left), t(right)),
                T::LessOrEqual { left, right } => Term::LessOrEqual(t(left), t(right)),
                T::Not(i) => Term::Not(t(i)),
                T::And(v) => Term::And(v.iter().map(t).collect()),
                T::Or(v) => Term::Or(v.iter().map(t).collect()),
                T::RangeContains {
                    outer_start,
                    outer_end,
                    inner_start,
                    inner_end,
                } => Term::RangeContains([outer_start, outer_end, inner_start, inner_end].map(t)),
                T::RangeDisjoint {
                    left_start,
                    left_end,
                    right_start,
                    right_end,
                } => Term::RangeDisjoint([left_start, left_end, right_start, right_end].map(t)),
            };
            ids.insert(node.id, terms.len());
            terms.push((self.scalar(node.ty)?, term));
        }
        let mut assertions = Vec::new();
        let mut indices = BTreeMap::new();
        for a in specs.assertions.iter().filter(|a| a.clause == c.id) {
            let mut obs = |s| self.observe(f, s, observations);
            let mut project_range =
                |r: &crate::SpecMemoryRange<S, crate::HirSpecTermId, HirTypeId>| -> Result<_> {
                    Ok(crate::SpecMemoryRange {
                        pointer: obs(r.pointer)?,
                        start_bytes: ids[&r.start_bytes],
                        end_bytes: ids[&r.end_bytes],
                        layout: self.scalar(r.layout)?,
                    })
                };
            let assertion = match &a.kind {
                A::Footprint { write, range } => A::Footprint {
                    write: *write,
                    range: range.as_ref().map(project_range).transpose()?,
                },
                A::Disjoint { left, right } => A::Disjoint {
                    left: project_range(left)?,
                    right: project_range(right)?,
                },
                A::Pure(t) => A::Pure(ids[t]),
                A::Alive(s) => A::Alive(obs(*s)?),
                A::SameAllocation { left, right } => A::SameAllocation {
                    left: obs(*left)?,
                    right: obs(*right)?,
                },
                A::Initialized {
                    pointer,
                    start_bytes,
                    end_bytes,
                    layout,
                } => A::Initialized {
                    pointer: obs(*pointer)?,
                    start_bytes: ids[start_bytes],
                    end_bytes: ids[end_bytes],
                    layout: self.scalar(*layout)?,
                },
                A::Separation(v) => A::Separation(v.iter().map(|i| indices[i]).collect()),
                A::Exists {
                    binder,
                    body,
                    witness,
                } => A::Exists {
                    binder: binder_ids[binder],
                    body: indices[body],
                    witness: witness.map(|i| ids[&i]),
                },
                A::Permission(memory) | A::PointsTo { memory, .. } => {
                    let memory = crate::SpecMemoryClaim {
                        pointer: obs(memory.pointer)?,
                        authority: obs(memory.authority)?,
                        start_bytes: ids[&memory.start_bytes],
                        end_bytes: ids[&memory.end_bytes],
                        layout: self.scalar(memory.layout)?,
                        access: memory.access,
                    };
                    if let A::PointsTo { value, .. } = &a.kind {
                        A::PointsTo {
                            memory,
                            value: value.map(|i| ids[&i]),
                        }
                    } else {
                        A::Permission(memory)
                    }
                }
                A::Conditional { .. } => {
                    return Err(invalid("unsupported interface assertion"));
                }
            };
            indices.insert(a.id, assertions.len());
            assertions.push(assertion);
        }
        let root = match c.root {
            crate::HirSpecRoot::Pure(i) => Root::Pure(ids[&i]),
            crate::HirSpecRoot::Assertion(i) => Root::Assertion(indices[&i]),
        };
        Ok(Clause {
            binders,
            terms,
            assertions,
            root,
        })
    }
}

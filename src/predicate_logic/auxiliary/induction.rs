//! Bounded proof syntax for unbounded segment composition and decomposition theorems.
//! This module inspects definitions and proof terms only. `outside` is a
//! premise about the entire owned footprint, never a raw-address permission.
use super::{Claim, Definition, Definitions};
use crate::PredicateBody;
use crate::predicate_logic::{LogicType, inductive::*};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub predicate: u32,
    pub arguments: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outside {
    pub segment: Segment,
    pub address: u32,
}

/// A non-owning path witness for a specific whole segment. Here identifies its
/// root (and predecessor); There follows that whole's strict child, preserves
/// the cut/predecessor, and requires head != cut. It is not raw reachability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decomposition {
    pub whole: Segment,
    pub cut: u32,
    pub predecessor: Option<u32>,
}

/// The segments are separated resources; outside facts own no resources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpatialClaim {
    pub segments: Vec<Segment>,
    pub outside: Option<Outside>,
    pub decomposition: Option<Decomposition>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IhArgument {
    Parameter(u32),
    /// A field of the head opened by this proof's step, not an arbitrary address.
    ChildRoot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
/// Concatenation selects premise resources; split selects conclusion resources.
/// The rule tag fixes which side of the implication these positions belong to.
pub struct BaseCase {
    pub empty: u32,
    pub retained: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCase {
    pub unfolded: u32,
    pub branch: BranchId,
    pub child: u32,
    pub child_field: u32,
    /// Concatenation retains an input frame; splitting produces its suffix via IH.
    pub frame: Option<u32>,
    pub substitution: Vec<IhArgument>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InductionRule {
    Concatenate,
    Split,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductionProof {
    pub rule: InductionRule,
    pub base: BaseCase,
    pub step: StepCase,
}

/// Roles come from the constructor terms, never parameter or predicate names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentShape<T> {
    pub ty: T,
    pub root: usize,
    pub end: usize,
    pub predecessor: Option<(usize, usize)>,
    pub back_field: Option<u32>,
    pub field: u32,
}

fn equal<T: Eq>(r: &AddressRelation<T>, a: &InductiveTerm<T>, b: &InductiveTerm<T>) -> bool {
    r.equal && ((&r.left == a && &r.right == b) || (&r.right == a && &r.left == b))
}

/// A deliberately exact constructor profile, shared with witness authentication.
/// Consumers must separately validate the full definition against their typed
/// layout schema; this inspection neither validates fields nor grants authority.
/// Additional scalar facts are not silently erased.
pub fn segment_shape<T: Copy + Eq>(d: &InductiveDefinition<T>) -> Option<SegmentShape<T>> {
    let shape = traversal_shape(d)?;
    // Splitting, concatenation and relinking need an explicit right-hand
    // predecessor coordinate. Never treat a three-coordinate chain as a
    // forward-only segment or invent a last address for it.
    let predecessor = match (shape.before, shape.last) {
        (Some(before), Some(last)) => Some((before, last)),
        (None, None) => None,
        _ => return None,
    };
    Some(SegmentShape {
        ty: shape.ty,
        root: shape.root,
        end: shape.end,
        predecessor,
        back_field: shape.back_field,
        field: shape.field,
    })
}

/// A cursor and a destructive tail jump only need the incoming predecessor.
/// A terminal equality is available iff it was part of the actual Base.
pub(crate) struct TraversalShape<T> {
    pub ty: T,
    pub root: usize,
    pub end: usize,
    pub before: Option<usize>,
    pub last: Option<usize>,
    pub back_field: Option<u32>,
    pub field: u32,
}

pub(crate) fn traversal_shape<T: Copy + Eq>(
    d: &InductiveDefinition<T>,
) -> Option<TraversalShape<T>> {
    use InductiveTerm as Term;
    if !matches!(d.parameters.len(), 2..=4)
        || !d.base.witnesses.is_empty()
        || !d.base.constraints.is_empty()
        || !d.base.owns.is_empty()
        || !d.base.initialized.is_empty()
        || !d.base.children.is_empty()
        || !d.step.constraints.is_empty()
        || d.step.witnesses.len() > 1
    {
        return None;
    }
    let [Term::Parameter(root)] = d.step.owns.as_slice() else {
        return None;
    };
    let root = *root as usize;
    let LogicType::Address(ty) = d.parameters.get(root)?.ty else {
        return None;
    };
    if d.parameters.iter().any(|p| p.ty != LogicType::Address(ty))
        || d.step.initialized != d.step.owns
    {
        return None;
    }
    let root_term = Term::Parameter(root as u32);
    let end = (0..d.parameters.len())
        .find(|i| *i != root && equal(&d.guard, &root_term, &Term::Parameter(*i as u32)))?;
    let [child] = d.step.children.as_slice() else {
        return None;
    };
    if child.len() != d.parameters.len() || child[end] != Term::Parameter(end as u32) {
        return None;
    }
    let child_root = match &child[root] {
        Term::Witness {
            branch: BranchId::Step,
            index: 0,
        } => {
            let [w] = d.step.witnesses.as_slice() else {
                return None;
            };
            if w.binder.ty != LogicType::Address(ty) {
                return None;
            }
            w.default.as_ref()?
        }
        term if d.step.witnesses.is_empty() => term,
        _ => return None,
    };
    let Term::Field {
        root: field_root,
        field,
    } = child_root
    else {
        return None;
    };
    if *field_root as usize != root {
        return None;
    }
    let (before, last, back_field) = if d.parameters.len() == 2 {
        if !d.base.relations.is_empty() || !d.step.relations.is_empty() {
            return None;
        }
        (None, None, None)
    } else {
        let [relation] = d.step.relations.as_slice() else {
            return None;
        };
        let (before, back_field) = match (&relation.left, &relation.right) {
            (Term::Field { root: r, field }, Term::Parameter(p))
            | (Term::Parameter(p), Term::Field { root: r, field })
                if relation.equal && *r as usize == root =>
            {
                (*p as usize, *field)
            }
            _ => return None,
        };
        if before >= d.parameters.len() || before == root || before == end || back_field == *field {
            return None;
        }
        if child[before] != root_term {
            return None;
        }
        let last = (0..d.parameters.len()).find(|i| ![root, end, before].contains(i));
        match (last, d.base.relations.as_slice()) {
            (None, []) => {}
            (Some(last), [base])
                if equal(
                    base,
                    &Term::Parameter(before as u32),
                    &Term::Parameter(last as u32),
                ) && child[last] == Term::Parameter(last as u32) => {}
            _ => return None,
        }
        (Some(before), last, Some(back_field))
    };
    Some(TraversalShape {
        back_field,
        ty,
        root,
        end,
        before,
        last,
        field: *field,
    })
}

struct Composition<'a, T> {
    left: &'a Segment,
    right: &'a Segment,
    whole: &'a Segment,
    shape: SegmentShape<T>,
    rule: InductionRule,
}

fn composition<'a, T: Copy + Eq>(
    d: &'a Definition<T>,
    schema: &impl Definitions<T>,
) -> Option<Composition<'a, T>> {
    let (Claim::Spatial(premise), Claim::Spatial(conclusion)) = (&d.premise, &d.conclusion) else {
        return None;
    };
    let (rule, left, right, whole) =
        match (premise.segments.as_slice(), conclusion.segments.as_slice()) {
            ([left, right], [whole])
                if premise.decomposition.is_none()
                    && conclusion.decomposition.is_none()
                    && conclusion.outside.is_none() =>
            {
                (InductionRule::Concatenate, left, right, whole)
            }
            ([whole], [left, right])
                if premise.outside.is_none()
                    && conclusion.outside.is_none()
                    && conclusion.decomposition.is_none() =>
            {
                (InductionRule::Split, left, right, whole)
            }
            _ => return None,
        };
    if left.predicate != right.predicate || left.predicate != whole.predicate {
        return None;
    }
    let (module, PredicateBody::Inductive(body)) = schema.predicate(left.predicate)? else {
        return None;
    };
    if module != d.module {
        return None;
    }
    let shape = segment_shape(body)?;
    for segment in [left, right, whole] {
        if segment.arguments.len() != body.parameters.len()
            || segment
                .arguments
                .iter()
                .any(|p| d.parameters.get(*p as usize) != Some(&LogicType::Address(shape.ty)))
        {
            return None;
        }
    }
    // Distinct formal roles keep this first proof rule small. Actual values may
    // alias only when the theorem's spatial and outside premises permit it.
    let mut roles = vec![
        left.arguments[shape.root],
        left.arguments[shape.end],
        right.arguments[shape.end],
    ];
    if let Some((before, last)) = shape.predecessor {
        roles.extend([
            left.arguments[before],
            left.arguments[last],
            right.arguments[last],
        ]);
        if right.arguments[before] != left.arguments[last]
            || whole.arguments[before] != left.arguments[before]
            || whole.arguments[last] != right.arguments[last]
        {
            return None;
        }
    }
    if roles.len() != d.parameters.len()
        || roles
            .iter()
            .enumerate()
            .any(|(i, p)| roles[..i].contains(p))
        || d.induction != Some(left.arguments[shape.root])
        || left.arguments[shape.end] != right.arguments[shape.root]
        || whole.arguments[shape.root] != left.arguments[shape.root]
        || whole.arguments[shape.end] != right.arguments[shape.end]
    {
        return None;
    }
    match rule {
        InductionRule::Concatenate => {
            let outside = premise.outside.as_ref()?;
            if outside.segment != *left || outside.address != whole.arguments[shape.end] {
                return None;
            }
        }
        InductionRule::Split => {
            let witness = premise.decomposition.as_ref()?;
            if witness.whole != *whole
                || witness.cut != left.arguments[shape.end]
                || witness.predecessor != shape.predecessor.map(|(_, last)| left.arguments[last])
            {
                return None;
            }
        }
    }
    Some(Composition {
        left,
        right,
        whole,
        shape,
        rule,
    })
}

pub(super) fn valid<T: Copy + Eq>(d: &Definition<T>, schema: &impl Definitions<T>) -> bool {
    composition(d, schema).is_some()
}

pub(super) fn candidate<T: Copy + Eq>(
    d: &Definition<T>,
    schema: &impl Definitions<T>,
) -> Option<InductionProof> {
    let c = composition(d, schema)?;
    let mut substitution = (0..d.parameters.len() as u32)
        .map(IhArgument::Parameter)
        .collect::<Vec<_>>();
    substitution[c.left.arguments[c.shape.root] as usize] = IhArgument::ChildRoot;
    if let Some((before, _)) = c.shape.predecessor {
        substitution[c.left.arguments[before] as usize] =
            IhArgument::Parameter(c.left.arguments[c.shape.root]);
    }
    Some(InductionProof {
        rule: c.rule,
        base: BaseCase {
            empty: 0,
            retained: 1,
        },
        step: StepCase {
            unfolded: 0,
            branch: BranchId::Step,
            child: 0,
            child_field: c.shape.field,
            frame: (c.rule == InductionRule::Concatenate).then_some(1),
            substitution,
        },
    })
}

/// Replay the base equation and the IH instantiation on the unique direct child.
/// The rule preserves the opened head and the separated right frame exactly.
/// Outside(left, final_end) supplies head != final_end and is inherited by the
/// strict tail; without it a cyclic concatenation could be folded as empty.
/// For splitting, the decomposition witness supplies Here's endpoint and
/// predecessor equations, or There's head != cut and strict child witness.
/// The IH partitions the child into prefix-tail and suffix; only the prefix-tail
/// is refolded with the preserved head. No input frame is duplicated.
pub(super) fn replay<T: Copy + Eq>(
    d: &Definition<T>,
    proof: &InductionProof,
    schema: &impl Definitions<T>,
) -> bool {
    let Some(c) = composition(d, schema) else {
        return false;
    };
    if proof.rule != c.rule
        || proof.base.empty != 0
        || proof.base.retained != 1
        || proof.step.unfolded != 0
        || proof.step.branch != BranchId::Step
        || proof.step.child != 0
        || proof.step.child_field != c.shape.field
        || proof.step.frame != (c.rule == InductionRule::Concatenate).then_some(1)
        || proof.step.substitution.len() != d.parameters.len()
    {
        return false;
    }
    let root = c.left.arguments[c.shape.root];
    let end = c.left.arguments[c.shape.end];
    let normalize_base = |p| {
        if p == root {
            end
        } else if let Some((before, last)) = c.shape.predecessor
            && p == c.left.arguments[before]
        {
            c.left.arguments[last]
        } else {
            p
        }
    };
    if !c
        .whole
        .arguments
        .iter()
        .copied()
        .map(normalize_base)
        .eq(c.right.arguments.iter().copied())
    {
        return false;
    }
    // Only this unfolding's root changes to the strict child. For a backward
    // link its predecessor changes to the preserved head; every frame argument
    // and endpoint stays fixed. Self IH, foreign children and substitutions fail.
    for (i, actual) in proof.step.substitution.iter().enumerate() {
        let expected = if i as u32 == root {
            IhArgument::ChildRoot
        } else if let Some((before, _)) = c.shape.predecessor
            && i as u32 == c.left.arguments[before]
        {
            IhArgument::Parameter(root)
        } else {
            IhArgument::Parameter(i as u32)
        };
        if *actual != expected {
            return false;
        }
    }
    true
}

pub(super) fn substitute(c: &SpatialClaim, actuals: &[u32]) -> Option<SpatialClaim> {
    let segment = |s: &Segment| {
        Some(Segment {
            predicate: s.predicate,
            arguments: s
                .arguments
                .iter()
                .map(|p| actuals.get(*p as usize).copied())
                .collect::<Option<_>>()?,
        })
    };
    Some(SpatialClaim {
        segments: c.segments.iter().map(segment).collect::<Option<_>>()?,
        outside: match &c.outside {
            Some(o) => Some(Outside {
                segment: segment(&o.segment)?,
                address: *actuals.get(o.address as usize)?,
            }),
            None => None,
        },
        decomposition: match &c.decomposition {
            Some(w) => Some(Decomposition {
                whole: segment(&w.whole)?,
                cut: *actuals.get(w.cut as usize)?,
                predecessor: match w.predecessor {
                    Some(p) => Some(*actuals.get(p as usize)?),
                    None => None,
                },
            }),
            None => None,
        },
    })
}

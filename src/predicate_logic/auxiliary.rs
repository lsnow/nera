//! Checked auxiliary implications. This component handles immutable definitions
//! only: it cannot read a heap, change a ledger, or manufacture authority.
pub mod induction;
use super::LogicType;
use crate::{PredicateBody, PredicateRepresentation};

pub const MAX_HELPERS: usize = 128;
pub const MAX_DEPENDENCIES: usize = 32;
pub const MAX_PARAMETERS: usize = 32;
pub const MAX_APPLICATIONS: usize = 256;
/// Candidates in the current module with matching arity, per anonymous use.
pub const MAX_MATCHES: usize = 32;
pub const MAX_INITIALIZED_RANGES: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Spatial(induction::SpatialClaim),
    True,
    EmptySegment {
        predicate: u32,
        root: u32,
        end: u32,
    },
    Equal(u32, u32),
    /// The first finite profile has one resource argument and no witnesses.
    Predicate {
        predicate: u32,
        argument: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition<T> {
    pub name: String,
    pub module: u32,
    pub parameters: Vec<LogicType<T>>,
    pub premise: Claim,
    pub conclusion: Claim,
    pub dependencies: Vec<u32>,
    pub induction: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    Induction(induction::InductionProof),
    Reflexivity,
    EmptyBase,
    Symmetry,
    /// The normalized linear footprint and initialized bytes must be equal.
    UnfoldFold,
    Dependency(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedDeclaration<T> {
    pub definition: Definition<T>,
    /// An untrusted candidate: every consumer must replay it against definitions.
    pub proof: Proof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Target {
    Clause(u32),
    /// Explicit loop clause; arguments are local IDs bound at this header.
    Loop(u32),
    Interface(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Application {
    pub helper: u32,
    pub function: u32,
    pub parameters: Vec<u32>,
    pub target: Target,
}

/// Definition lookup is supplied by a typed HIR or VIR adapter. Visibility is
/// checked here as well as at source name resolution.
pub trait Definitions<T> {
    fn predicate(&self, id: u32) -> Option<(u32, &PredicateBody<T>)>;
}

fn finite<T: Copy + Eq>(body: &PredicateBody<T>) -> Option<&PredicateRepresentation<T>> {
    let body = body.as_finite()?;
    (body.resources.len() == 1
        && body.bounds.is_empty()
        && body.prefixes.is_empty()
        && body.witnesses.is_empty()
        && body.logic == Default::default())
    .then_some(body)
}

fn ranges(mut ranges: Vec<(u64, u64)>) -> Option<Vec<(u64, u64)>> {
    if ranges.len() > MAX_INITIALIZED_RANGES {
        return None;
    }
    ranges.sort_unstable();
    let mut result: Vec<(u64, u64)> = Vec::new();
    for (start, end) in ranges {
        if start >= end {
            return None;
        }
        if let Some(last) = result.last_mut()
            && start <= last.1
        {
            last.1 = last.1.max(end);
        } else {
            result.push((start, end));
        }
    }
    Some(result)
}

fn valid_claim<T: Copy + Eq>(
    definition: &Definition<T>,
    claim: &Claim,
    schema: &impl Definitions<T>,
) -> bool {
    match *claim {
        Claim::Spatial(_) => induction::valid(definition, schema),
        Claim::True => true,
        Claim::EmptySegment {
            predicate,
            root,
            end,
        } => schema.predicate(predicate).is_some_and(|(module, body)| {
            module == definition.module
                && empty_shape(body).is_some_and(|ty| {
                    definition.parameters.get(root as usize) == Some(&LogicType::Resource(ty))
                        && definition.parameters.get(end as usize) == Some(&LogicType::Resource(ty))
                })
        }),
        Claim::Equal(a, b) => definition
            .parameters
            .get(a as usize)
            .zip(definition.parameters.get(b as usize))
            .is_some_and(|(a, b)| {
                a == b
                    && !matches!(a, LogicType::Address(_))
                    && (!matches!(a, LogicType::Resource(_))
                        || matches!(definition.conclusion, Claim::EmptySegment { .. }))
            }),
        Claim::Predicate {
            predicate,
            argument,
        } => schema.predicate(predicate).is_some_and(|(module, body)| {
            module == definition.module
                && finite(body).is_some_and(|body| {
                    definition.parameters.get(argument as usize)
                        == Some(&LogicType::Resource(body.resources[0].pointee))
                        && ranges(body.resources[0].initialized.clone()).is_some()
                })
        }),
    }
}

pub fn candidate<T: Copy + Eq>(
    definition: &Definition<T>,
    schema: &impl Definitions<T>,
) -> Option<Proof> {
    if !valid_claim(definition, &definition.premise, schema)
        || !valid_claim(definition, &definition.conclusion, schema)
    {
        return None;
    }
    if definition.induction.is_some() {
        return induction::candidate(definition, schema).map(Proof::Induction);
    }
    match (&definition.premise, &definition.conclusion) {
        (Claim::Equal(a, b), Claim::EmptySegment { root, end, .. })
            if (a == root && b == end) || (a == end && b == root) =>
        {
            Some(Proof::EmptyBase)
        }
        (_, Claim::True)
            if !matches!(
                definition.premise,
                Claim::Predicate { .. } | Claim::EmptySegment { .. } | Claim::Spatial(_)
            ) =>
        {
            Some(Proof::Reflexivity)
        }
        (_, Claim::Equal(a, b))
            if a == b
                && !matches!(
                    definition.premise,
                    Claim::Predicate { .. } | Claim::EmptySegment { .. } | Claim::Spatial(_)
                ) =>
        {
            Some(Proof::Reflexivity)
        }
        (Claim::Equal(a, b), Claim::Equal(c, d)) if (a == c && b == d) || (a == d && b == c) => {
            Some(Proof::Symmetry)
        }
        (Claim::Predicate { .. }, Claim::Predicate { .. }) => Some(Proof::UnfoldFold),
        _ => None,
    }
}

/// Replay does not trust the candidate generator or a stored success flag.
/// Dependencies are topologically checked and cannot justify themselves.
pub fn replay<T: Copy + Eq>(
    declarations: &[CheckedDeclaration<T>],
    schema: &impl Definitions<T>,
) -> bool {
    if declarations.len() > MAX_HELPERS {
        return false;
    }
    let mut checked = vec![false; declarations.len()];
    for _ in 0..declarations.len() {
        let mut progress = false;
        for (id, item) in declarations.iter().enumerate() {
            if checked[id] {
                continue;
            }
            let d = &item.definition;
            if d.name.is_empty()
                || d.parameters.len() > MAX_PARAMETERS
                || d.dependencies.len() > MAX_DEPENDENCIES
                || declarations[..id]
                    .iter()
                    .any(|x| x.definition.name == d.name && x.definition.module == d.module)
                || !valid_claim(d, &d.premise, schema)
                || !valid_claim(d, &d.conclusion, schema)
                || d.parameters.iter().enumerate().any(|(i, ty)| {
                    (matches!(ty, LogicType::Address(_)) && d.induction.is_none())
                        || (matches!(ty, LogicType::Resource(_))
                            && ![&d.premise, &d.conclusion].iter().any(|c| match c {
                                Claim::Predicate { argument, .. } => *argument == i as u32,
                                Claim::EmptySegment { root, end, .. } => {
                                    *root == i as u32 || *end == i as u32
                                }
                                _ => false,
                            }))
                })
                || d.dependencies.iter().enumerate().any(|(i, n)| {
                    d.dependencies[..i].contains(n)
                        || declarations
                            .get(*n as usize)
                            .is_none_or(|x| x.definition.module != d.module)
                })
            {
                return false;
            }
            if !d.dependencies.iter().all(|n| checked[*n as usize]) {
                continue;
            }
            let valid = match &item.proof {
                Proof::Induction(proof) => induction::replay(d, proof, schema),
                Proof::EmptyBase => {
                    matches!((&d.premise,&d.conclusion),(Claim::Equal(a,b),Claim::EmptySegment{root,end,..}) if (a==root && b==end)||(a==end && b==root))
                }
                Proof::Reflexivity => {
                    !matches!(
                        d.premise,
                        Claim::Predicate { .. } | Claim::EmptySegment { .. } | Claim::Spatial(_)
                    ) && (d.conclusion == Claim::True
                        || matches!(d.conclusion,Claim::Equal(a,b) if a == b))
                }
                Proof::Symmetry => {
                    matches!((&d.premise,&d.conclusion),(Claim::Equal(a,b),Claim::Equal(c,e)) if (a==c && b==e)||(a==e && b==c))
                }
                Proof::Dependency(n) => {
                    d.dependencies.contains(n)
                        && checked[*n as usize]
                        && declarations[*n as usize].definition.induction == d.induction
                        && declarations[*n as usize].definition.parameters == d.parameters
                        && declarations[*n as usize].definition.premise == d.premise
                        && declarations[*n as usize].definition.conclusion == d.conclusion
                }
                Proof::UnfoldFold => match (&d.premise, &d.conclusion) {
                    (
                        Claim::Predicate {
                            predicate: a,
                            argument: x,
                        },
                        Claim::Predicate {
                            predicate: b,
                            argument: y,
                        },
                    ) if x == y => {
                        let a = schema.predicate(*a).and_then(|(_, b)| finite(b));
                        let b = schema.predicate(*b).and_then(|(_, b)| finite(b));
                        a.zip(b).is_some_and(|(a, b)| {
                            a.resources[0].pointee == b.resources[0].pointee
                                && ranges(a.resources[0].initialized.clone())
                                    == ranges(b.resources[0].initialized.clone())
                        })
                    }
                    _ => false,
                },
            };
            if !valid
                || (d.induction.is_some()
                    && !matches!(item.proof, Proof::Induction(_) | Proof::Dependency(_)))
            {
                return false;
            }
            checked[id] = true;
            progress = true;
        }
        if checked.iter().all(|x| *x) {
            return true;
        }
        if !progress {
            return false;
        }
    }
    declarations.is_empty()
}

/// An unchanged owner call can temporarily present two separated inputs as
/// one segment. Split is not a precondition rule: it has two outputs.
pub fn concatenation_goal<T>(
    helper: &CheckedDeclaration<T>,
    predicate: u32,
    arguments: Vec<u32>,
) -> Option<Claim> {
    if !helper.definition.dependencies.is_empty()
        || !matches!(&helper.proof, Proof::Induction(p) if p.rule == induction::InductionRule::Concatenate)
    {
        return None;
    }
    Some(Claim::Spatial(induction::SpatialClaim {
        segments: vec![induction::Segment {
            predicate,
            arguments,
        }],
        outside: None,
        decomposition: None,
    }))
}

pub fn substitute(claim: &Claim, actuals: &[u32]) -> Option<Claim> {
    Some(match *claim {
        Claim::Spatial(ref c) => Claim::Spatial(induction::substitute(c, actuals)?),
        Claim::True => Claim::True,
        Claim::EmptySegment {
            predicate,
            root,
            end,
        } => Claim::EmptySegment {
            predicate,
            root: *actuals.get(root as usize)?,
            end: *actuals.get(end as usize)?,
        },
        Claim::Equal(a, b) => Claim::Equal(*actuals.get(a as usize)?, *actuals.get(b as usize)?),
        Claim::Predicate {
            predicate,
            argument,
        } => Claim::Predicate {
            predicate,
            argument: *actuals.get(argument as usize)?,
        },
    })
}

fn empty_shape<T: Copy + Eq>(body: &PredicateBody<T>) -> Option<T> {
    use super::inductive::InductiveTerm as Term;
    let PredicateBody::Inductive(d) = body else {
        return None;
    };
    let [a, b] = d.parameters.as_slice() else {
        return None;
    };
    let LogicType::Address(ty) = a.ty else {
        return None;
    };
    if b.ty != a.ty
        || !d.guard.equal
        || !matches!(
            (&d.guard.left, &d.guard.right),
            (Term::Parameter(0), Term::Parameter(1)) | (Term::Parameter(1), Term::Parameter(0))
        )
        || !d.base.witnesses.is_empty()
        || !d.base.relations.is_empty()
        || !d.base.constraints.is_empty()
        || !d.base.owns.is_empty()
        || !d.base.initialized.is_empty()
        || !d.base.children.is_empty()
    {
        return None;
    }
    Some(ty)
}

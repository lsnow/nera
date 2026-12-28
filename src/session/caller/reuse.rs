//! Direct import compatibility for an existing caller proof. Never mint an
//! authorization here: even an exact match says nothing about linked bytes.
use super::*;
#[cfg(test)]
mod tests;
use crate::interface_contract::{Clause, FunctionContract, Observation, Root, Term};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReuseKind {
    /// All recorded public assumptions match. Not implementation equality.
    Exact,
    /// At least one replacement satisfies a strictly directional rule.
    Refinement,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Incompatibility {
    Profile,
    Declaration,
    Predicate,
    Borrow,
    Trust,
    Requires,
    Ensures,
    Frame,
    Exit,
    Read,
    Write,
    Free,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReuseError {
    CallerInput,
    Duplicate(String),
    Missing(String),
    Unexpected(String),
    Incompatible {
        module: String,
        function: Option<Box<Key>>,
        reason: Incompatibility,
    },
}
impl fmt::Display for ReuseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "caller proof cannot be reused: {self:?}")
    }
}
impl Error for ReuseError {}

impl VerifiedCaller {
    /// Check this proof against a replacement set of live, authorized public
    /// views. Neither caller nor provider bodies are analyzed here. The result
    /// cannot authorize execution or stand in for transitive link validation.
    ///
    /// ```compile_fail
    /// fn substitute(c: &nera::session::VerifiedCaller, s: &nera::session::CompilerSession) {
    ///     let description = c.assumptions().values().next().unwrap();
    ///     c.check_reuse(s, &[description]);
    /// }
    /// ```
    pub fn check_reuse(
        &self,
        session: &CompilerSession,
        imports: &[&AuthorizedModule],
    ) -> Result<ReuseKind, ReuseError> {
        if !self.matches_session(session) {
            return Err(ReuseError::CallerInput);
        }
        let mut actual = BTreeMap::new();
        for &import in imports {
            let name = import.summary().module().identity.path.join("::");
            if actual.insert(name.clone(), import).is_some() {
                return Err(ReuseError::Duplicate(name));
            }
        }
        let mut kind = ReuseKind::Exact;
        // Include direct type and predicate dependencies, even if there is no
        // runtime call to the defining module. Do not narrow the recorded set.
        for (name, old) in &self.assumptions {
            let new = actual
                .remove(name)
                .ok_or_else(|| ReuseError::Missing(name.clone()))?;
            if compare(name, old, new)? == ReuseKind::Refinement {
                kind = ReuseKind::Refinement;
            }
        }
        if let Some((extra, _)) = actual.pop_first() {
            return Err(ReuseError::Unexpected(extra));
        }
        Ok(kind)
    }
}

fn compare(
    name: &str,
    old: &ImportAssumption,
    new: &AuthorizedModule,
) -> Result<ReuseKind, ReuseError> {
    use Incompatibility as I;
    let previous = &old.summary;
    let next = new.summary();
    let failure = |function: Option<&Key>, reason| ReuseError::Incompatible {
        module: name.into(),
        function: function.cloned().map(Box::new),
        reason,
    };
    if previous.profile() != next.profile() {
        return Err(failure(None, I::Profile));
    }
    if old.relations != new.relations
        || (!old.relations.is_empty()
            && (previous != next || old.effects != new.effects || old.exits != new.exits))
    {
        return Err(failure(None, I::Ensures));
    }
    if old.computations != new.computations {
        let changed = old
            .computations
            .keys()
            .chain(new.computations.keys())
            .find(|k| old.computations.get(*k) != new.computations.get(*k));
        return Err(failure(changed, I::Ensures));
    }
    if previous == next && old.effects == new.effects && old.exits == new.exits {
        return Ok(ReuseKind::Exact);
    }
    let (a, b) = (previous.module(), next.module());
    if a.identity != b.identity
        || a.types != b.types
        || previous.required_types() != next.required_types()
        || previous.opaque_types() != next.opaque_types()
        || a.functions.len() != b.functions.len()
        || previous
            .contracts()
            .functions
            .keys()
            .ne(next.contracts().functions.keys())
        || old.effects.keys().ne(new.effects.keys())
    {
        return Err(failure(None, I::Declaration));
    }
    if previous.contracts().products != next.contracts().products
        || previous.contracts().packages != next.contracts().packages
        || previous.contracts().segments != next.contracts().segments
        || previous.contracts().trees != next.contracts().trees
        || previous.contracts().predicates != next.contracts().predicates
    {
        return Err(failure(None, I::Predicate));
    }
    for (before, after) in a.functions.iter().zip(&b.functions) {
        let key = &before.identity;
        let fail = |reason| failure(Some(key), reason);
        if before.borrow_result != after.borrow_result
            || before.borrow_result_alternatives != after.borrow_result_alternatives
        {
            return Err(fail(I::Borrow));
        }
        if before != after {
            return Err(fail(I::Declaration));
        }
        let (Some(p), Some(q)) = (
            previous.contracts().functions.get(key),
            next.contracts().functions.get(key),
        ) else {
            return Err(fail(I::Declaration));
        };
        refines(p, q).map_err(fail)?;
        if old.exits.get(key) != new.exits.get(key) {
            return Err(fail(I::Exit));
        }
        let (Some(x), Some(y)) = (old.effects.get(key), new.effects.get(key)) else {
            return Err(fail(I::Frame));
        };
        for (prior, replacement, reason) in [
            (&x.may_read, &y.may_read, I::Read),
            (&x.may_write, &y.may_write, I::Write),
            (&x.may_free, &y.may_free, I::Free),
        ] {
            if !replacement.is_subset(prior) {
                return Err(fail(reason));
            }
        }
    }
    Ok(ReuseKind::Refinement)
}

fn refines(old: &FunctionContract, new: &FunctionContract) -> Result<(), Incompatibility> {
    use Incompatibility as I;
    if old.entry_trust != new.entry_trust {
        return Err(I::Trust);
    }
    if old.predicates != new.predicates {
        return Err(I::Predicate);
    }
    if old.sealed_slice != new.sealed_slice {
        return Err(I::Borrow);
    }
    // Footprint declarations are occurrence-sensitive. Unspecified bounds
    // and explicit empty bounds are distinct, even with identical observations.
    if old.reads != new.reads || old.writes != new.writes {
        return Err(I::Frame);
    }
    if old.requires != new.requires && !weaker_bound(&old.requires, &new.requires) {
        return Err(I::Requires);
    }
    if old.ensures != new.ensures && !stronger_post(&old.ensures, &new.ensures) {
        return Err(I::Ensures);
    }
    Ok(())
}

// Old admission implies new admission for the same unsigned entry coordinate.
// No reasoning from a successful execution, or from implementation constants.
fn weaker_bound(old: &[Clause], new: &[Clause]) -> bool {
    let ([prior], [replacement]) = (old, new) else {
        return false;
    };
    matches!((prior.usize_parameter_limit(), replacement.usize_parameter_limit()),
        (Some((x,a)),Some((y,b))) if x == y && a <= b)
}

// New guarantees imply the old ordered conjunction by elimination. Never
// discard a linear assertion, memory observation, trust entry or witness.
fn stronger_post(old: &[Clause], new: &[Clause]) -> bool {
    let mut needed = old.iter().peekable();
    for clause in new {
        if needed.next_if_eq(&clause).is_some() {
            continue;
        }
        if !matches!(clause.root, Root::Pure(_))
            || !clause.binders.is_empty()
            || !clause.assertions.is_empty()
            || clause.terms.iter().any(|(_, t)| {
                matches!(
                    t,
                    Term::Binder(_) | Term::Observe(Observation::Memory { .. })
                )
            })
        {
            return false;
        }
    }
    needed.next().is_none()
}

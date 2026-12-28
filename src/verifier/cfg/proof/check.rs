//! Deterministic check-only path. The linear frontier is populated only by
//! actual CFG edges; pure nodes never carry an input or unlock an action.
use super::*;
use crate::predicate_logic::MAX_EXPRESSION_NODES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Atom {
    Word(VirValueId, u64),
    Literal(u64),
}
impl Atom {
    fn value(self) -> u64 {
        match self {
            Self::Word(_, v) | Self::Literal(v) => v,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Pointer(VirValueId, VirMemoryAccess),
    Word(Atom),
    Equality(Atom, Atom),
}
impl Value {
    fn sort(self) -> Sort {
        match self {
            Self::Pointer(_, a) => Sort::Pointer(a),
            Self::Word(_) => Sort::Word,
            Self::Equality(..) => Sort::Equality,
        }
    }
}
#[derive(Default)]
struct Graph(Vec<(Site, Value, bool)>);
impl Graph {
    fn use_at(&mut self, id: usize, site: Site) -> Result<Value, Reason> {
        let (scope, value, used) = self.0.get_mut(id).ok_or(Reason::Reference)?;
        if *scope != site {
            return Err(Reason::Scope);
        }
        *used = true;
        Ok(*value)
    }
    fn derive(&mut self, t: &Term, w: &Write) -> Result<(), Reason> {
        let site = t.site;
        let value = match t.expression {
            Expression::Operand(id) if id == w.pointer => Value::Pointer(id, w.access),
            Expression::Operand(id) if id == w.value => Value::Word(Atom::Word(id, w.word)),
            Expression::Operand(_) => return Err(Reason::Operand),
            Expression::Literal(n) => Value::Word(Atom::Literal(n)),
            Expression::Equal(a, b) => {
                let (Value::Word(l), Value::Word(r)) =
                    (self.use_at(a, site)?, self.use_at(b, site)?)
                else {
                    return Err(Reason::Type);
                };
                if l.value() != r.value() {
                    return Err(Reason::False);
                }
                Value::Equality(l, r)
            }
            Expression::Symmetry(id) => {
                let Value::Equality(l, r) = self.use_at(id, site)? else {
                    return Err(Reason::Type);
                };
                Value::Equality(r, l)
            }
        };
        if t.sort != value.sort() {
            return Err(Reason::Type);
        }
        self.0.push((site, value, false));
        Ok(())
    }
    fn check(g: &Goal, terms: &[Term], b: &mut LogicBudget) -> Result<Self, E> {
        if terms.len() > MAX_EXPRESSION_NODES {
            return Err(E::Budget(Stage::Pure));
        }
        let scopes: BTreeMap<_, _> = g
            .objectives
            .iter()
            .filter_map(|o| match &o.claim {
                Claim::Write(w) => Some((o.site.before(), w)),
                _ => None,
            })
            .collect();
        let mut graph = Self::default();
        for (index, t) in terms.iter().enumerate() {
            let refs = match t.expression {
                Expression::Equal(..) => 2,
                Expression::Symmetry(_) => 1,
                _ => 0,
            };
            spend(b, Stage::Pure, 1 + refs)?;
            let w = scopes.get(&t.site).ok_or(E::Term {
                index,
                reason: Reason::Scope,
            })?;
            graph
                .derive(t, w)
                .map_err(|reason| E::Term { index, reason })?;
        }
        Ok(graph)
    }
    fn write(
        &mut self,
        site: Site,
        w: &Write,
        addr: usize,
        value: usize,
        equality: usize,
    ) -> Result<(), Reason> {
        let word = Atom::Word(w.value, w.word);
        let expected = [
            Value::Pointer(w.pointer, w.access),
            Value::Word(word),
            Value::Equality(word, Atom::Literal(w.word)),
        ];
        for (id, wanted) in [addr, value, equality].into_iter().zip(expected) {
            let found = self.use_at(id, site)?;
            if found.sort() != wanted.sort() {
                return Err(Reason::Type);
            }
            if found != wanted {
                return Err(Reason::Operand);
            }
        }
        Ok(())
    }
}

/// Check only the supplied derivation. No search, repair, fallback to R3, or
/// publication. The expected statements are reconstructed even on replay.
pub fn check(
    v: &VerificationPreview,
    function: VirFunctionId,
    d: &Derivation,
    b: &mut LogicBudget,
) -> Result<Judgment, E> {
    let start = b.remaining();
    let g = source::goal(v, function, b)?;
    replay(&g, d, start, b, false)
}

/// A physical prefix hands exactly its final continuation to the first
/// protocol call. The end is fixed by the actual instruction walk.
pub(super) fn replay(
    g: &Goal,
    d: &Derivation,
    start: usize,
    b: &mut LogicBudget,
    prefix: bool,
) -> Result<Judgment, E> {
    if g.binding != d.binding {
        return Err(E::Binding);
    }
    let mut graph = Graph::check(g, &d.terms, b)?;
    let mut live = BTreeMap::from([(g.entry, Input::Entry)]);
    for (index, objective) in g.objectives.iter().enumerate() {
        let site = objective.site;
        let s = d.steps.get(index).ok_or(E::Missing(site))?;
        spend(b, Stage::Linear, s.conclusion.claim.weight())?;
        if s.conclusion.site != site {
            return Err(E::Site {
                step: index,
                expected: site,
            });
        }
        if s.conclusion.claim != objective.claim {
            return Err(E::Conclusion(index));
        }
        let block = site.location.block().ok_or(E::Unsupported)?;
        if live.remove(&block) != Some(s.input) {
            return Err(E::Input(index));
        }
        let mut emit = |target, input| {
            if live.insert(target, input).is_some() {
                Err(E::Input(index))
            } else {
                Ok(())
            }
        };
        match (&objective.claim, s.rule) {
            (Claim::Predicate { open: true, .. }, Rule::Open)
            | (Claim::Predicate { open: false, .. }, Rule::Close) => {
                emit(block, Input::After(index))?
            }
            (
                Claim::Write(w),
                Rule::Write {
                    address,
                    value,
                    equality,
                },
            ) => {
                spend(b, Stage::Linear, 3)?;
                graph
                    .write(site.before(), w, address, value, equality)
                    .map_err(|reason| E::Premise {
                        step: index,
                        reason,
                    })?;
                emit(block, Input::After(index))?;
            }
            (Claim::Jump(target), Rule::Jump) => emit(
                *target,
                Input::Arm {
                    step: index,
                    arm: 0,
                },
            )?,
            (Claim::Branch { arms, .. }, Rule::Branch) => {
                for (arm, &target) in arms.iter().enumerate() {
                    emit(
                        target,
                        Input::Arm {
                            step: index,
                            arm: arm as u8,
                        },
                    )?;
                }
            }
            (Claim::Return { .. }, Rule::Return) => (),
            _ => return Err(E::Rule(index)),
        }
    }
    if d.steps.len() != g.objectives.len() {
        return Err(E::Unexpected(g.objectives.len()));
    }
    if prefix {
        // Factory-only prefixes have no local writes. Hand off Entry itself.
        let last = d.steps.len().checked_sub(1);
        if live.remove(&g.entry) != Some(last.map_or(Input::Entry, Input::After)) {
            return Err(E::Input(last.unwrap_or(0)));
        }
    }
    if !live.is_empty() {
        return Err(E::Unsupported);
    }
    if let Some(index) = graph.0.iter().position(|x| !x.2) {
        return Err(E::Term {
            index,
            reason: Reason::Unused,
        });
    }
    spend(b, Stage::Finish, 1)?;
    Ok(Judgment {
        evidence: d.clone(),
        instructions: g.instructions,
        exits: g.exits,
        logic_steps: start - b.remaining(),
    })
}

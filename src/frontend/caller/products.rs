//! Direct, non-executable proofs for first-order resource products. This
//! grammar has no heap accesses, arithmetic, local implementations or loops.
//! Calls, explicit cleanup and both arms of a final split are checked here;
//! no opaque representation is synthesized for a proof-only runtime.
use super::*;
use crate::{
    predicate_logic::LogicBudget,
    session::protocol::{
        Relation, Report,
        relation::{
            Instantiation,
            product::{Product, Value},
        },
    },
};

const INVALID: Error = reject("expected a direct application of public resource products");
const BUDGET: Error = Error::ProtocolBudget;

#[derive(Clone)]
struct State {
    live: Product<String>,
    names: BTreeSet<String>,
    words: BTreeSet<String>,
    cleanup: bool,
}
struct Check<'a> {
    imports: BTreeMap<String, &'a Relation>,
    calls: Vec<ImportedCall>,
    proof: Vec<Instantiation>,
    budget: &'a mut LogicBudget,
}
fn literal(x: &AstExpression) -> bool {
    matches!(
        x.kind,
        X::Integer {
            explicit_usize: false,
            ..
        }
    )
}
impl Check<'_> {
    fn block(&mut self, block: &AstBlock, mut state: State, arm: Option<usize>) -> Result<()> {
        for (index, s) in block.statements.iter().enumerate() {
            self.budget
                .charge(1 + state.live.len())
                .map_err(|_| BUDGET)?;
            let last = index + 1 == block.statements.len();
            let bad = || {
                Error::Frontend(
                    s.span,
                    "missing, stale or mismatched linear resource at public call",
                )
            };
            match &s.kind {
                S::Let {
                    name: dest,
                    mutable: false,
                    annotation: None,
                    value,
                } if !state.cleanup => {
                    let X::Call { callee, arguments } = &value.kind else {
                        return Err(bad());
                    };
                    let r = *self.imports.get(callee).ok_or_else(bad)?;
                    let f = &r.signature;
                    if !state.names.insert(dest.clone())
                        || self.imports.contains_key(dest)
                        || f.parameters.len() != arguments.len()
                    {
                        return Err(bad());
                    }
                    self.budget.charge(r.cost()).map_err(|_| BUDGET)?;
                    let args = arguments
                        .iter()
                        .zip(&f.parameters)
                        .map(|(a, t)| match (&a.kind, t) {
                            (X::Bool(v), Ty::Bool) => Ok(Value::Bool(*v)),
                            (X::Name(n), Ty::Own(_) | Ty::Integer(crate::HirIntegerType::U64)) => {
                                Ok(Value::Place(n.clone()))
                            }
                            (
                                X::Borrow {
                                    place,
                                    mutable: true,
                                },
                                Ty::Reference {
                                    mutability: crate::HirMutability::Mutable,
                                    ..
                                },
                            ) if matches!(
                                place.projections.as_slice(),
                                [AstPlaceProjection::Dereference { .. }]
                            ) =>
                            {
                                Ok(Value::Place(place.base.clone()))
                            }
                            _ => Err(bad()),
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let step = state
                        .live
                        .apply(r, &args, dest.clone(), self.calls.len(), arm)
                        .ok_or_else(bad)?;
                    if matches!(f.result, Ty::Integer(crate::HirIntegerType::U64))
                        && !r.outcomes[step.outcome].ensures.iter().any(|a| {
                            a.position == crate::predicate_logic::protocol::Position::Result
                        })
                    {
                        state.words.insert(dest.clone());
                    }
                    self.calls.push(ImportedCall {
                        target: f.identity.clone(),
                        span: value.span,
                    });
                    self.proof.push(step);
                }
                S::Free { pointer } => {
                    state.live.release(pointer).ok_or_else(bad)?;
                    state.cleanup = true;
                }
                S::Return { value: Some(v) }
                    if last && (literal(v) || name(v).is_some_and(|x| state.words.contains(x))) =>
                {
                    return if state.live.len() == 0 && !self.calls.is_empty() {
                        Ok(())
                    } else {
                        Err(Error::OutstandingOwner(s.span))
                    };
                }
                S::If {
                    condition,
                    then_block,
                    else_block: Some(other),
                } if last && arm.is_none() && !state.cleanup => {
                    let X::Compare { left, right, .. } = &condition.kind else {
                        return Err(INVALID);
                    };
                    if !name(left).is_some_and(|x| state.words.contains(x)) || !literal(right) {
                        return Err(INVALID);
                    }
                    // No private scalar result is assumed. Even an arm the final
                    // link later rules out must discharge its own continuation.
                    self.budget
                        .charge(state.names.len() + state.live.len())
                        .map_err(|_| BUDGET)?;
                    self.block(then_block, state.clone(), Some(0))?;
                    return self.block(other, state, Some(1));
                }
                _ => return Err(INVALID),
            }
        }
        Err(INVALID)
    }
}

pub(crate) fn verify(
    input: &CompilationInput,
    path: &str,
    authorized: &BTreeMap<String, ImportAssumption>,
    b: &mut LogicBudget,
) -> Result<(CallerProof, Report)> {
    let start = b.remaining();
    let source = input.source();
    let tokens = lex(source);
    if !tokens.issues().is_empty()
        || tokens
            .tokens()
            .iter()
            .any(|t| t.kind() == TokenKind::Identifier && !t.raw(source).is_ascii())
    {
        return Err(INVALID);
    }
    let ast = parser::parse(source, tokens.tokens(), true)
        .map_err(frontend)?
        .ast;
    let [f] = ast.functions.as_slice() else {
        return Err(INVALID);
    };
    if authorized.len() != 1
        || ast.module_name() != Some(path)
        || !ast.enums.is_empty()
        || !ast.structs.is_empty()
        || ast.protocol.is_some()
        || !ast.deliveries.is_empty()
        || !ast.public.is_empty()
        || !ast.helpers.is_empty()
        || !ast.predicates.is_empty()
        || !f.generics.is_empty()
        || !f.parameters.is_empty()
        || !f.clauses.is_empty()
        || f.return_type != T::U64
        || input.entry() != Some(format!("{path}::{}", f.name).as_str())
    {
        return Err(INVALID);
    }
    let mut imports = BTreeMap::new();
    let mut relations = BTreeMap::new();
    for (qualified, _) in &ast.imports {
        let fail = || Error::Import(qualified.clone());
        let (module, local) = qualified.rsplit_once("::").ok_or_else(fail)?;
        let issued = authorized.get(module).ok_or_else(fail)?;
        let key = Key::Named {
            module: issued.summary.module().identity.clone(),
            name: local.into(),
        };
        let r = issued.relations.get(&key).ok_or_else(fail)?;
        if local == f.name || local == "len" || imports.insert(local.into(), r).is_some() {
            return Err(fail());
        }
        b.charge(r.cost()).map_err(|_| BUDGET)?;
        relations.insert(key, r.clone());
    }
    let mut check = Check {
        imports,
        calls: vec![],
        proof: vec![],
        budget: b,
    };
    check.block(
        &f.body,
        State {
            live: Product::empty(),
            names: BTreeSet::new(),
            words: BTreeSet::new(),
            cleanup: false,
        },
        None,
    )?;
    check.budget.charge(1).map_err(|_| BUDGET)?;
    let report = Report {
        relations,
        applications: check.proof,
        operations: BTreeMap::new(),
        calls: check.calls.len(),
        logic_steps: start - check.budget.remaining(),
    };
    Ok(((check.calls, Proof::Products, ast.imports), report))
}

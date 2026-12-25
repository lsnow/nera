//! Operation-scoped elimination of a conditional resource result. Patterns
//! have no independent constructors, layout or owner-producing expressions.
//! The proof-only caller and executable lowering share the pattern contract,
//! but not the discriminator: only the executable sees physical addresses.
use super::*;
use AstExpressionKind as X;
use AstStatementKind as S;
use std::collections::BTreeMap;

// Unspellable by the lexer. This marks the compiler-generated binding for
// HIR source attribution, not an alternate authority or a user intrinsic.
pub(super) const UNPACK: &str = "$conditional$unpack";

pub(super) struct Cases {
    pub source: String,
    pub answer: String,
    pub miss: AstBlock,
    pub hit: AstBlock,
    pub rest: (String, ByteSpan),
}

fn local(name: String, value: AstExpression) -> AstStatement {
    AstStatement {
        span: value.span,
        kind: S::Let {
            name,
            mutable: false,
            annotation: None,
            value,
        },
    }
}
fn read(name: &str, span: ByteSpan) -> AstExpression {
    AstExpression {
        kind: X::Name(name.into()),
        span,
    }
}

pub(super) fn cases(
    call: &AstExpression,
    arms: Vec<AstMatchArm>,
) -> Result<Cases, FrontendFailure> {
    let bad = FrontendFailure::elaboration;
    let X::Call { callee, arguments } = &call.kind else {
        return Err(bad(call.span, "expected a direct conditional operation"));
    };
    let [root, _] = arguments.as_slice() else {
        return Err(bad(call.span, "wrong conditional operation arity"));
    };
    let X::Name(source) = &root.kind else {
        return Err(bad(root.span, "expected a named conditional input"));
    };
    let answer = format!("$answer${}", call.span.start());
    let mut miss = None;
    let mut hit = None;
    for arm in arms {
        if let Some(guard) = arm.guard {
            return Err(bad(
                guard.span,
                "conditional result arms cannot have guards",
            ));
        }
        let site = arm.pattern.span;
        let AstPatternKind::Variant {
            enum_name,
            variant_name,
            payload: AstVariantPatternPayload::Tuple(fields),
        } = arm.pattern.kind
        else {
            return Err(bad(site, "expected Miss(owner) or Hit(remainder, member)"));
        };
        if enum_name != *callee {
            return Err(bad(site, "result pattern must name the matched operation"));
        }
        let bind = |p: &AstPattern| match &p.kind {
            AstPatternKind::Binding(name) if name != source => Ok((name.clone(), p.span)),
            _ => Err(bad(p.span, "expected a fresh owner binding")),
        };
        let mut body = arm.body;
        body.span = arm.span;
        match (variant_name.as_str(), fields.as_slice()) {
            ("Miss", [whole]) if miss.is_none() => {
                let (name, span) = bind(whole)?;
                body.statements.insert(0, local(name, read(&answer, span)));
                miss = Some(body);
            }
            ("Hit", [remaining, member]) if hit.is_none() => {
                let rest = bind(remaining)?;
                let (name, span) = bind(member)?;
                if name == rest.0 {
                    return Err(bad(span, "conditional owners must be distinct"));
                }
                body.statements.insert(0, local(name, read(&answer, span)));
                hit = Some((rest, body));
            }
            _ => {
                return Err(bad(
                    site,
                    "expected exactly one Miss(owner) and one Hit(remainder, member)",
                ));
            }
        }
    }
    let (Some(miss), Some((rest, hit))) = (miss, hit) else {
        return Err(bad(call.span, "conditional result requires both arms"));
    };
    Ok(Cases {
        source: source.clone(),
        answer,
        miss,
        hit,
        rest,
    })
}

fn operation_pattern(call: &AstExpression, arms: &[AstMatchArm]) -> bool {
    let X::Call { callee, .. } = &call.kind else {
        return false;
    };
    arms.iter().any(|arm|matches!(&arm.pattern.kind,AstPatternKind::Variant{enum_name,..} if enum_name==callee))
}

// Only the application entry can consume this boundary ABI. A regular enum
// match never uses the callee's own declaration as its pattern qualifier.
#[derive(Default)]
pub(super) struct Requests(BTreeMap<String, ByteSpan>);
impl Requests {
    pub(super) fn expand(
        &mut self,
        block: &mut AstBlock,
        graph: &modules::ModuleGraph,
    ) -> Result<(), FrontendFailure> {
        for mut statement in std::mem::take(&mut block.statements) {
            match &mut statement.kind {
                S::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.expand(then_block, graph)?;
                    if let Some(b) = else_block {
                        self.expand(b, graph)?;
                    }
                }
                S::Block { block } => self.expand(block, graph)?,
                S::Match { scrutinee, arms } if operation_pattern(scrutinee, arms) => {
                    let X::Call { callee, .. } = &scrutinee.kind else {
                        unreachable!()
                    };
                    let symbol = graph.key(graph.entry_module, callee);
                    if symbol == graph.declared_key(graph.entry_module, callee) {
                        return Err(FrontendFailure::unsupported(
                            scrutinee.span,
                            "conditional results require an imported public operation",
                        ));
                    }
                    self.0.entry(symbol).or_insert(scrutinee.span);
                    let mut parts = cases(scrutinee, std::mem::take(arms))?;
                    self.expand(&mut parts.miss, graph)?;
                    self.expand(&mut parts.hit, graph)?;
                    block
                        .statements
                        .extend(executable(scrutinee.clone(), parts, statement.span));
                    continue;
                }
                _ => {}
            }
            block.statements.push(statement);
        }
        Ok(())
    }

    // A matching signature, same-layout owner or some *other* extraction
    // elsewhere in the unit cannot supply this call's protocol. This is
    // admission only; CFG verification must still prove the callee and call.
    pub(super) fn check(
        &self,
        hir: &HirProgram,
        unit: &crate::VirUnit,
    ) -> Result<(), FrontendFailure> {
        use crate::vir::inductive_interface::{extraction_candidate, keyed_predicate};
        for (symbol, &span) in &self.0 {
            let valid = unit
                .runtime
                .functions
                .iter()
                .find(|f| &f.name == symbol)
                .is_some_and(|f| {
                    let Some(decl) = hir.function_by_id(HirFunctionId::new(f.id.get())) else {
                        return false;
                    };
                    let Some(HirTypeKind::Own { pointee }) =
                        hir.type_kind(decl.signature.return_type)
                    else {
                        return false;
                    };
                    decl.visibility == HirVisibility::Public
                        && hir
                            .type_definition(*pointee)
                            .is_some_and(|ty| ty.opaque == Some(decl.module))
                        && keyed_predicate(unit, f).is_some()
                        && extraction_candidate(unit, f)
                });
            if !valid {
                return Err(FrontendFailure::unsupported(
                    span,
                    "operation has no conditional owner result",
                ));
            }
        }
        Ok(())
    }
}

fn executable(call: AstExpression, parts: Cases, span: ByteSpan) -> [AstStatement; 4] {
    let Cases {
        source,
        answer,
        miss,
        mut hit,
        rest: (rest, binding),
    } = parts;
    let site = call.span;
    let saved = format!("$root${}", site.start());
    let observed = format!("$observed${}", site.start());
    let address = |base| AstExpression {
        span: site,
        kind: X::RawAddress {
            mutable: true,
            place: AstPlace {
                base,
                projections: vec![AstPlaceProjection::Dereference { span: site }],
                span: site,
            },
        },
    };
    let condition = AstExpression {
        span: site,
        kind: X::Compare {
            predicate: AstIntegerPredicate::Equal,
            left: Box::new(read(&observed, site)),
            right: Box::new(read(&saved, site)),
            operation_span: site,
        },
    };
    hit.statements.insert(
        0,
        local(
            rest,
            AstExpression {
                span: binding,
                kind: X::Call {
                    callee: UNPACK.into(),
                    arguments: vec![read(&answer, binding), read(&saved, binding)],
                },
            },
        ),
    );
    [
        local(saved, address(source)),
        local(answer.clone(), call),
        local(observed, address(answer)),
        AstStatement {
            span,
            kind: S::If {
                condition,
                then_block: miss,
                else_block: Some(hit),
            },
        },
    ]
}

//! Caller-only model of operations on a live sealed receiver and Copy values.
//! Neither a particular coordinate nor a relationship between two invocations
//! follows from a successful return. The linked program still runs the real ABI.
use super::*;
use crate::frontend::caller::protocol::data::{Comparison, Operand, OutputKind, Receiver};

fn requirement(c: &Comparison, span: ByteSpan) -> AstStatement {
    let operand = |arg: &Operand| AstExpression {
        span,
        kind: match arg {
            Operand::Argument(i) => X::Name(format!("$arg{i}")),
            Operand::Literal(k) => X::Integer {
                value: *k,
                explicit_u64: false,
                explicit_usize: true,
            },
        },
    };
    AstStatement {
        span,
        kind: S::Assert {
            expression: AstExpression {
                span,
                kind: X::Compare {
                    operation_span: span,
                    predicate: c.predicate,
                    left: Box::new(operand(&c.left)),
                    right: Box::new(operand(&c.right)),
                },
            },
        },
    }
}

impl Context<'_> {
    pub(super) fn data_binding(
        &mut self,
        value: &mut AstExpression,
        binding: &str,
        out: &mut Vec<AstStatement>,
    ) -> Result<bool> {
        let imported = |e: &AstExpression| matches!(&e.kind, X::Call {callee,..} if self.imports.data.operations.contains_key(callee));
        if imported(value) {
            self.data_call(value, Some(binding), out)?;
            return Ok(true);
        }
        // Preserve the actual order of both calls and the original addition.
        // Never lift through a guard, an unrelated expression or a local call.
        if let X::Add(terms) = &mut value.kind
            && terms.iter().all(imported)
            && !terms.is_empty()
        {
            for term in terms {
                self.data_call(term, None, out)?;
            }
            // The binding itself still needs ordinary expression lowering.
        }
        Ok(false)
    }

    fn data_call(
        &mut self,
        value: &mut AstExpression,
        binding: Option<&str>,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        let X::Call { callee, arguments } = &value.kind else {
            return Err(reject("expected a data operation"));
        };
        let op = &self.imports.data.operations[callee];
        let span = value.span;
        let idx = self.calls.len();
        self.calls.push(ImportedCall {
            target: op.target.clone(),
            span,
        });
        let Some((receiver, args)) = arguments
            .split_first()
            .filter(|(_, args)| args.len() == op.arguments.len())
        else {
            self.d.primary = Some(span);
            self.d.target(&op.target);
            return Err(reject("wrong data operation arity"));
        };
        let annotation = match &op.receiver {
            Receiver::Sealed(protocol) => {
                let base = self
                    .reborrow(receiver, *protocol, (span, Some(idx)))
                    .inspect_err(|_| {
                        self.d.target(&op.target);
                        self.d.primary = Some(receiver.span);
                    })?;
                if self.created.contains_key(&base) && !self.owned.contains(&base) {
                    self.d.target(&op.target);
                    self.d.primary = Some(receiver.span);
                    return Err(reject("data operation requires a live receiver"));
                }
                None
            }
            Receiver::Storage { ty, .. } => {
                if !matches!(&receiver.kind,X::Borrow{mutable:true,place} if place.projections.is_empty() && !self.tokens.contains_key(&place.base))
                {
                    self.d.target(&op.target);
                    self.d.primary = Some(receiver.span);
                    return Err(reject("expected a whole mutable record"));
                }
                self.plain(receiver)?;
                Some(T::Reference {
                    pointee: Box::new(ty.clone()),
                    mutable: true,
                })
            }
        };
        // Check the actual borrow, then every actual input, in one scope.
        // A copied address is data only. No read of the hidden storage is used
        // to manufacture either a selector, a return value or a permission.
        let mut statements = vec![AstStatement {
            span: receiver.span,
            kind: S::Let {
                name: "$receiver".into(),
                mutable: false,
                annotation,
                value: receiver.clone(),
            },
        }];
        for (i, (arg, ty)) in args.iter().zip(&op.arguments).enumerate() {
            if !matches!(
                arg.kind,
                X::Integer { .. } | X::Bool(_) | X::Name(_) | X::Place(_)
            ) {
                self.d.primary = Some(arg.span);
                self.d.target(&op.target);
                return Err(reject("expected a plain data argument"));
            }
            self.plain(arg)?;
            statements.push(AstStatement {
                span: arg.span,
                kind: S::Let {
                    name: format!("$arg{i}"),
                    mutable: false,
                    annotation: Some(ty.clone()),
                    value: arg.clone(),
                },
            });
        }
        if let Receiver::Storage { ty, requirements } = &op.receiver {
            statements.extend(requirements.iter().map(|c| requirement(c, span)));
            // The input must be readable before the call. Replace *all* content
            // with independent data, never preserve a private write implicitly.
            statements.push(AstStatement {
                span,
                kind: S::Let {
                    name: "$before".into(),
                    mutable: false,
                    annotation: Some(ty.clone()),
                    value: AstExpression {
                        span,
                        kind: X::Load {
                            pointer: "$receiver".into(),
                        },
                    },
                },
            });
            statements.push(AstStatement {
                span,
                kind: S::Store {
                    pointer: "$receiver".into(),
                    value: self.witness(ty.clone(), span)?,
                },
            });
        }
        out.push(AstStatement {
            span,
            kind: S::Block {
                block: AstBlock { span, statements },
            },
        });
        match &op.result {
            OutputKind::Value(ty) => {
                let result = self.witness(ty.clone(), span)?;
                if let Some(name) = binding {
                    out.push(AstStatement {
                        span,
                        kind: S::Let {
                            name: name.into(),
                            mutable: false,
                            annotation: None,
                            value: result,
                        },
                    });
                } else {
                    *value = result;
                }
            }
            OutputKind::View(limit) => {
                let dest = binding.ok_or(reject("a returned view requires a binding"))?;
                // Reuse the sealed view transfer with the proved maximum, not
                // a count derived from the coordinate or private layout.
                let upper = AstExpression {
                    span,
                    kind: X::Integer {
                        value: *limit,
                        explicit_u64: false,
                        explicit_usize: true,
                    },
                };
                let Receiver::Sealed(protocol) = op.receiver else {
                    return Err(reject("expected a sealed view"));
                };
                self.action(
                    protocol,
                    Action::View(*limit),
                    &[receiver.clone(), upper],
                    Some(dest.to_owned()),
                    span,
                    out,
                )?;
            }
        }
        Ok(())
    }
}

//! Eliminate a conditional owner in the proof-only caller. The physical
//! return slot may move but cannot be opened before discrimination. Neither the
//! selector nor a known provider implementation chooses the proof branch.
use super::*;

fn binding(s: &AstStatement) -> Result<(&str, &AstExpression)> {
    match &s.kind {
        S::Let {
            name,
            mutable: false,
            annotation: None,
            value,
        } => Ok((name, value)),
        _ => Err(reject("expected an immutable extraction binding")),
    }
}
fn address(value: &AstExpression) -> Option<&str> {
    let X::RawAddress {
        place,
        mutable: true,
    } = &value.kind
    else {
        return None;
    };
    matches!(place.projections.as_slice(), [P::Dereference { .. }]).then_some(place.base.as_str())
}

enum Unpack<'a> {
    Explicit(&'a str),
    Pattern(String, ByteSpan),
}

impl Context<'_> {
    fn bind_extraction<'s>(&mut self, s: &'s AstStatement) -> Result<(&'s str, &'s AstExpression)> {
        self.d.primary = Some(s.span);
        let (n, v) = binding(s)?;
        if !self.names.insert(n.into()) {
            return Err(reject("shadowed caller local"));
        }
        self.d.primary = Some(v.span);
        Ok((n, v))
    }

    pub(super) fn extraction(
        &mut self,
        saved: AstStatement,
        pending: &mut impl Iterator<Item = AstStatement>,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        let (old, raw) = self.bind_extraction(&saved)?;
        let source = address(raw).ok_or(reject("expected the original segment address"))?;
        let call = pending.next().ok_or(reject("missing extraction call"))?;
        let (answer, value) = self.bind_extraction(&call)?;
        let protocol = self.begin_extraction(Some(source), answer, value, call.span, out)?;
        self.discriminate(old, answer, protocol, pending, out)
    }

    // No provider body, saved address or actual key participates in choosing
    // the proof arm. The signed action determines both token products.
    pub(super) fn conditional(
        &mut self,
        call: &AstExpression,
        arms: Vec<AstMatchArm>,
        span: ByteSpan,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        self.d.primary = Some(call.span);
        let conditional::Cases {
            source: _,
            answer,
            mut miss,
            mut hit,
            rest: (rest, site),
        } = conditional::cases(call, arms).map_err(|e| {
            self.d.primary = Some(e.span);
            frontend(e)
        })?;
        let protocol = self.begin_extraction(None, &answer, call, call.span, out)?;
        let condition = self.witness(T::Bool, call.span)?;
        self.pay_arms(
            &mut miss,
            &mut hit,
            protocol,
            &answer,
            Unpack::Pattern(rest, site),
            span,
        )?;
        out.push(AstStatement {
            span,
            kind: S::If {
                condition,
                then_block: miss,
                else_block: Some(hit),
            },
        });
        Ok(())
    }

    fn begin_extraction(
        &mut self,
        saved: Option<&str>,
        answer: &str,
        value: &AstExpression,
        site: ByteSpan,
        out: &mut Vec<AstStatement>,
    ) -> Result<usize> {
        let X::Call { callee, arguments } = &value.kind else {
            return Err(reject("expected conditional segment operation"));
        };
        let Some((target, protocol, Action::SegmentExtract)) = self.imports.actions.get(callee)
        else {
            return Err(reject("expected conditional segment operation"));
        };
        let [root, key] = arguments.as_slice() else {
            return Err(reject("wrong extraction arity"));
        };
        let valid = name(root).is_some_and(|source| {
            saved.is_none_or(|original| source == original)
                && self.owned.contains(source)
                && self.tokens.get(source) == Some(protocol)
        });
        if !valid {
            self.d.target(target);
            self.d.primary = Some(root.span);
            return Err(reject(if saved.is_some() {
                "expected the saved live segment"
            } else {
                "expected a live segment of this protocol"
            }));
        }
        self.d.primary = Some(key.span);
        self.plain(key)?;
        let index = self.calls.len();
        self.calls.push(ImportedCall {
            target: target.clone(),
            span: value.span,
        });
        out.push(AstStatement {
            span: key.span,
            kind: S::Let {
                name: format!("$key${index}"),
                mutable: false,
                annotation: Some(T::U64),
                value: key.clone(),
            },
        });
        self.action(
            *protocol,
            Action::PackageMove(*protocol),
            std::slice::from_ref(root),
            Some(answer.into()),
            site,
            out,
        )?;
        Ok(*protocol)
    }

    // Move the unopened result as one token. Stop at the first non-move;
    // the consumer must still prove the discriminator or the exact detach.
    fn forward_result(
        &mut self,
        answer: &str,
        pending: &mut impl Iterator<Item = AstStatement>,
        out: &mut Vec<AstStatement>,
        missing: &'static str,
    ) -> Result<(String, AstStatement)> {
        let mut carrier = answer.to_owned();
        loop {
            let s = pending.next().ok_or(reject(missing))?;
            if !matches!(&s.kind, S::Let {value, ..} if name(value) == Some(carrier.as_str())) {
                return Ok((carrier, s));
            }
            let (dest, value) = self.bind_extraction(&s)?;
            self.move_token(&carrier, dest, value.span)?;
            carrier = dest.to_owned();
            out.push(s);
        }
    }

    fn discriminate(
        &mut self,
        old: &str,
        answer: &str,
        protocol: usize,
        pending: &mut impl Iterator<Item = AstStatement>,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        let (carrier, observed) =
            self.forward_result(answer, pending, out, "missing extraction result address")?;
        let answer = carrier.as_str();
        let (addr, v) = self.bind_extraction(&observed)?;
        if address(v) != Some(answer) {
            return Err(reject("expected the actual extraction result address"));
        }
        let mut branch = pending
            .next()
            .ok_or(reject("missing extraction discriminator"))?;
        self.d.primary = Some(branch.span);
        let S::If {
            condition,
            then_block,
            else_block: Some(other),
        } = &mut branch.kind
        else {
            return Err(reject("expected both extraction arms"));
        };
        self.d.primary = Some(condition.span);
        let X::Compare {
            predicate,
            left,
            right,
            ..
        } = &condition.kind
        else {
            return Err(reject("expected extraction address comparison"));
        };
        if !((name(left) == Some(old) && name(right) == Some(addr))
            || (name(left) == Some(addr) && name(right) == Some(old)))
            || !self.last_use(addr, condition.span)
        {
            return Err(reject("compare the result with its saved root"));
        }
        let (miss, hit) = match predicate {
            AstIntegerPredicate::Equal => (then_block, other),
            AstIntegerPredicate::NotEqual => (other, then_block),
            _ => return Err(reject("expected extraction address equality")),
        };
        *condition = self.witness(T::Bool, condition.span)?;
        // The miss arm must immediately move the original owner, not free it
        // as a detached item or observe some unrelated package first.
        let first = miss
            .statements
            .first()
            .ok_or(reject("missing miss disposition"))?;
        self.d.primary = Some(first.span);
        let (_, first_use) = binding(first)?;
        // Both a consuming call and a read-only return move the entire
        // segment first. The normal block lowering below still checks the
        // actual call, including its typed endpoints and limit expression.
        let moves_answer = match &first_use.kind {
            X::Call { callee, arguments } => {
                arguments.first().and_then(name) == Some(answer)
                    && matches!(self.imports.actions.get(callee),
                        Some((_, p, Action::SegmentRelease(_) | Action::SegmentReturn))
                            if *p == protocol)
            }
            _ => name(first_use) == Some(answer),
        };
        if !moves_answer {
            return Err(reject("miss must move the original segment"));
        }
        self.pay_arms(
            miss,
            hit,
            protocol,
            answer,
            Unpack::Explicit(old),
            branch.span,
        )?;
        out.push(branch);
        Ok(())
    }

    fn pay_arms(
        &mut self,
        miss: &mut AstBlock,
        hit: &mut AstBlock,
        protocol: usize,
        answer: &str,
        unpack: Unpack<'_>,
        span: ByteSpan,
    ) -> Result<()> {
        let incoming = self.owned.clone();
        self.unpack(hit, protocol, answer, unpack)?;
        let paid = std::mem::replace(&mut self.owned, incoming);
        self.block(miss)?;
        if self.owned != paid {
            return Err(self.outstanding(span, Some(&paid)));
        }
        self.d.primary = None;
        Ok(())
    }

    fn unpack(
        &mut self,
        hit: &mut AstBlock,
        protocol: usize,
        answer: &str,
        unpack: Unpack<'_>,
    ) -> Result<()> {
        let mut pending = std::mem::take(&mut hit.statements).into_iter();
        self.d.primary = Some(hit.span);
        let mut prefix = vec![];
        let mut member = answer.to_owned();
        let (rest, site) = match unpack {
            Unpack::Explicit(old) => {
                let (carrier, detach) = self.forward_result(
                    answer,
                    &mut pending,
                    &mut prefix,
                    "missing extraction unpack",
                )?;
                member = carrier;
                let (rest, v) = self.bind_extraction(&detach)?;
                if !matches!(&v.kind,X::Call{callee,arguments} if callee=="detach_owner" && matches!(arguments.as_slice(),[parent,root] if name(parent)==Some(member.as_str()) && name(root)==Some(old)))
                    || !self.last_use(old, v.span)
                {
                    return Err(reject("unpack the original root from the returned member"));
                }
                (rest.to_owned(), detach.span)
            }
            Unpack::Pattern(rest, site) => {
                self.d.primary = Some(site);
                if !self.names.insert(rest.clone()) {
                    return Err(reject("shadowed caller local"));
                }
                (rest, site)
            }
        };
        // As for a joint delivery, this second token models an existing resource,
        // not another runtime allocation. Neither token can pay for the other.
        self.action(
            protocol,
            Action::PackageCreate,
            &[],
            Some(rest),
            site,
            &mut prefix,
        )?;
        loop {
            let Some(s) = pending.next() else {
                return Err(self.outstanding(hit.span, None));
            };
            self.d.primary = Some(s.span);
            if let S::Free { pointer } = &s.kind {
                if *pointer != member || !self.owned.remove(pointer) {
                    return Err(reject("expected release of the detached member"));
                }
                prefix.push(s);
                break;
            }
            if matches!(s.kind, S::Return { .. }) {
                return Err(self.outstanding(s.span, None));
            }
            let (dest, expr) = self.bind_extraction(&s)?;
            if let X::Call { callee, arguments } = &expr.kind
                && let Some((target, ty, Action::SegmentInsert)) = self.imports.actions.get(callee)
            {
                self.d.target(target);
                let [chain, item] = arguments.as_slice() else {
                    return Err(reject("wrong insertion arity"));
                };
                // Both nominal types are identical. Only this exact, still
                // independent hit token may occupy the second argument.
                if *ty != protocol || name(item) != Some(&member) || name(chain) == Some(&member) {
                    self.d.primary = Some(item.span);
                    return Err(reject("expected the detached member of this protocol"));
                }
                self.calls.push(ImportedCall {
                    target: target.clone(),
                    span: expr.span,
                });
                self.product(
                    &[protocol, protocol],
                    arguments,
                    &[(protocol, dest.into())],
                    s.span,
                    &mut prefix,
                )?;
                break;
            }
            if name(expr) != Some(&member) {
                return Err(reject("expected a detached member move or release"));
            }
            self.move_token(&member, dest, expr.span)?;
            member = dest.into();
            prefix.push(s);
        }
        hit.statements = pending.collect();
        self.d.primary = None;
        self.block(hit)?;
        prefix.append(&mut hit.statements);
        hit.statements = prefix;
        Ok(())
    }
}

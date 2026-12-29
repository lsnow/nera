//! Eliminate admitted external actions at their call sites, not by adding
//! executable provider functions. The unnameable field is proof storage for
//! one outstanding view, not a representation of the provider's object.
use super::*;
use AstPlaceProjection as P;
mod data;
mod extraction;

const VIEW: &str = "$view";
type Params = BTreeMap<String, Vec<T>>;

pub(super) fn application(
    ast: &mut AstFile,
    entry: &str,
    imports: &Imports,
    calls: &mut Vec<ImportedCall>,
    identifiers: &BTreeMap<&[u8], Vec<usize>>,
    d: &mut ModuleDiagnostic,
) -> Result<()> {
    let mut signatures = Params::new();
    for f in &mut ast.functions {
        if !matches!(f.return_type, T::U64 | T::Bool | T::Usize | T::Unit) || f.name == "len" {
            return Err(reject("unsupported local caller signature"));
        }
        let mut required = BTreeSet::new();
        for p in &f.parameters {
            if let Some(index) = sealed(&p.ty, imports) {
                required.insert((index, false, p.name.clone()));
                required.insert((index, true, p.name.clone()));
            } else if !matches!(p.ty, T::U64 | T::Usize | T::Bool) && !imports.data.parameter(&p.ty)
            {
                return Err(reject("unsupported caller parameter"));
            }
        }
        let mut retained = vec![];
        for c in std::mem::take(&mut f.clauses) {
            if let Some((index, n)) =
                imports.protocols.iter().enumerate().find_map(|(i, p)| {
                    predicate_argument(&c, p.predicate.as_deref()?).map(|n| (i, n))
                })
            {
                if !required.remove(&(index, c.ensures, n.into())) {
                    d.reason = ModuleReason::PredicateResponsibility;
                    d.primary = Some(c.span);
                    d.target(&imports.protocols[index].key);
                    return Err(reject("unmatched sealed predicate"));
                }
            } else {
                if c.effect.is_some() || c.helper.is_some() {
                    return Err(reject("unsupported caller frame declaration"));
                }
                retained.push(c);
            }
        }
        if let Some((index, _, _)) = required.first() {
            d.reason = ModuleReason::PredicateResponsibility;
            d.primary = Some(f.span);
            d.target(&imports.protocols[*index].key);
            return Err(reject("missing sealed precondition or restoration"));
        }
        f.clauses = retained;
        if signatures
            .insert(
                f.name.clone(),
                f.parameters.iter().map(|p| p.ty.clone()).collect(),
            )
            .is_some()
        {
            return Err(reject("duplicate function"));
        }
    }
    // Thread independent universally quantified witnesses through each local
    // call occurrence. No sharing across calls, dynamic loops or recursion.
    let mut extras = Params::new();
    while extras.len() < ast.functions.len() {
        let before = extras.len();
        for f in &mut ast.functions {
            if extras.contains_key(&f.name) || !ready(&f.body, &signatures, &extras) {
                continue;
            }
            let mut context = Context {
                imports,
                entry: entry
                    .rsplit_once("::")
                    .is_some_and(|(_, name)| name == f.name),
                signatures: &signatures,
                identifiers,
                end: f.body.span.end(),
                extras: &extras,
                calls,
                parameters: vec![],
                views: BTreeMap::new(),
                expired: BTreeMap::new(),
                created: BTreeMap::new(),
                d,
                owned: BTreeSet::new(),
                tokens: BTreeMap::new(),
                products: BTreeMap::new(),
                names: BTreeSet::new(),
            };
            for p in &f.parameters {
                if !context.names.insert(p.name.clone()) {
                    return Err(reject("duplicate parameter"));
                }
                if let Some(index) = sealed(&p.ty, imports) {
                    context.tokens.insert(p.name.clone(), index);
                }
            }
            context.block(&mut f.body)?;
            if !context.owned.is_empty() {
                return Err(context.outstanding(f.span, None));
            }
            let params = context.parameters;
            extras.insert(
                f.name.clone(),
                params.iter().map(|p| p.ty.clone()).collect(),
            );
            f.parameters.extend(params);
        }
        if before == extras.len() {
            return Err(reject("recursive caller"));
        }
    }
    ast.imports.clear();
    ast.structs.extend(imports.data.records.values().cloned());
    ast.structs
        .extend(imports.protocols.iter().map(|protocol| AstStruct {
            opaque: false,
            name: protocol.ty.clone(),
            generics: vec![],
            fields: vec![AstStructField {
                name: VIEW.into(),
                ty: storage(imports),
                span: ast.span,
            }],
            span: ast.span,
        }));
    Ok(())
}
fn storage(i: &Imports) -> T {
    T::Array {
        element: Box::new(T::U64),
        length: i.capacity,
    }
}
fn sealed(t: &T, i: &Imports) -> Option<usize> {
    let T::Reference {
        pointee,
        mutable: true,
    } = t
    else {
        return None;
    };
    let T::Named(ty) = &**pointee else {
        return None;
    };
    i.protocols
        .iter()
        .position(|p| p.predicate.is_some() && p.ty == *ty)
}
fn ready(block: &AstBlock, locals: &Params, done: &Params) -> bool {
    block.statements.iter().all(|s|match &s.kind {
        S::Let{value,..}|S::Evaluate{expression:value}=>!matches!(&value.kind,X::Call{callee,..} if locals.contains_key(callee)&& !done.contains_key(callee)),
        S::If{then_block,else_block,..}=>ready(then_block,locals,done)&&else_block.as_ref().is_none_or(|b|ready(b,locals,done)),
        S::Match{arms,..}=>arms.iter().all(|arm|ready(&arm.body,locals,done)),
        S::Block{block}=>ready(block,locals,done),_=>true,
    })
}
struct Context<'a> {
    imports: &'a Imports,
    entry: bool,
    signatures: &'a Params,
    identifiers: &'a BTreeMap<&'a [u8], Vec<usize>>,
    end: usize,
    extras: &'a Params,
    calls: &'a mut Vec<ImportedCall>,
    parameters: Vec<AstParameter>,
    // Tokens retain their protocol even after consumption: plain expressions
    // must never regain access to private storage through a spent name.
    tokens: BTreeMap<String, usize>,
    // A returned product owns no third token. Each field names a distinct
    // non-source-spellable local which is moved independently exactly once.
    products: BTreeMap<String, usize>,
    owned: BTreeSet<String>,
    // A length is a scalar in VIR, but observing it through an old view
    // after reusing the sealed source is not an authorized source operation.
    views: BTreeMap<String, (String, usize)>,
    expired: BTreeMap<String, (ByteSpan, Option<usize>)>,
    created: BTreeMap<String, usize>,
    d: &'a mut ModuleDiagnostic,
    names: BTreeSet<String>,
}
impl Context<'_> {
    fn witness(&mut self, ty: T, span: ByteSpan) -> Result<AstExpression> {
        if self.parameters.len() >= 128 {
            return Err(reject("caller witness budget"));
        }
        let n = format!("$input{}", self.parameters.len());
        self.parameters.push(AstParameter {
            name: n.clone(),
            ty,
            span,
        });
        Ok(AstExpression {
            kind: X::Name(n),
            span,
        })
    }
    fn outstanding(&mut self, span: ByteSpan, other: Option<&BTreeSet<String>>) -> Error {
        for (name, &idx) in &self.created {
            if self.owned.contains(name) != other.is_some_and(|set| set.contains(name)) {
                let call = &self.calls[idx];
                self.d
                    .site(SiteRole::OwnerCreated, call.span, Some(call.target.clone()));
            }
        }
        Error::OutstandingOwner(span)
    }
    fn expired_use(&mut self, name: &str, span: ByteSpan) -> Error {
        let (base, idx) = &self.views[name];
        if let Some(&id) = self.created.get(base) {
            let owner = &self.calls[id];
            self.d.site(
                SiteRole::OwnerCreated,
                owner.span,
                Some(owner.target.clone()),
            );
        }
        let view = &self.calls[*idx];
        self.d
            .site(SiteRole::ViewCreated, view.span, Some(view.target.clone()));
        let (reuse, index) = self.expired[name];
        let target = index.map(|i| self.calls[i].target.clone());
        self.d.target(target.as_ref().unwrap_or(&view.target));
        self.d.site(SiteRole::SourceReused, reuse, target);
        Error::ExpiredView(span)
    }
    // First lexical observation only, not an execution path across branches.
    fn reuse(&mut self, source: &str, site: (ByteSpan, Option<usize>)) {
        for (n, (origin, _)) in &self.views {
            if origin == source {
                self.expired.entry(n.clone()).or_insert(site);
            }
        }
    }
    fn reborrow(
        &mut self,
        arg: &AstExpression,
        protocol: usize,
        site: (ByteSpan, Option<usize>),
    ) -> Result<String> {
        if let X::Borrow {
            place,
            mutable: true,
        } = &arg.kind
            && matches!(place.projections.as_slice(), [P::Dereference { .. }])
            && self.tokens.get(&place.base) == Some(&protocol)
        {
            self.reuse(&place.base, site);
            return Ok(place.base.clone());
        }
        Err(reject("expected exclusive reborrow of a sealed resource"))
    }
    fn plain(&mut self, e: &AstExpression) -> Result<()> {
        match &e.kind {
            X::Name(n) if self.expired.contains_key(n) => return Err(self.expired_use(n, e.span)),
            X::Name(n) if !self.tokens.contains_key(n) && !self.products.contains_key(n) => (),
            X::Bool(_) | X::Integer { .. } | X::Unit => (),
            X::Call { callee, arguments } if callee == "len" && arguments.len() == 1 => {
                self.plain(&arguments[0])?
            }
            X::Place(p) | X::Borrow { place: p, .. } => self.place(p)?,
            X::Struct { name, fields }
                if !self.imports.data.records.is_empty()
                    && !self.imports.protocols.iter().any(|p| &p.ty == name)
                    && self.imports.data.constructible(name) =>
            {
                for field in fields {
                    self.plain(&field.value)?;
                }
            }
            X::Compare { left, right, .. } => {
                self.plain(left)?;
                self.plain(right)?;
            }
            X::ArrayRepeat { value, .. } if !self.imports.data.records.is_empty() => {
                self.plain(value)?
            }
            X::Add(xs) | X::Array(xs) => {
                for x in xs {
                    self.plain(x)?;
                }
            }
            _ => return Err(reject("unsupported expression or private resource use")),
        }
        Ok(())
    }
    fn place(&mut self, p: &AstPlace) -> Result<()> {
        if self.expired.contains_key(&p.base) {
            return Err(self.expired_use(&p.base, p.span));
        }
        if self.tokens.contains_key(&p.base) || self.products.contains_key(&p.base) {
            return Err(reject("private sealed storage"));
        }
        for part in &p.projections {
            match part {
                P::Field { name, .. }
                    if !self.imports.data.records.is_empty()
                        && !self.imports.data.raw_field(name) => {}
                P::Index { index, .. } => self.plain(index)?,
                P::Slice { start, end, .. } => {
                    for e in [start, end].into_iter().flatten() {
                        self.plain(e)?;
                    }
                }
                _ => return Err(reject("unsupported place")),
            }
        }
        Ok(())
    }
    // Names cannot be shadowed in this profile. A lexical scope may be
    // shortened only if the binding's final occurrence is in the capture.
    fn last_use(&self, binding: &str, capture: ByteSpan) -> bool {
        let Some(positions) = self.identifiers.get(binding.as_bytes()) else {
            return false;
        };
        let end = positions.partition_point(|&p| p < self.end);
        positions[..end]
            .last()
            .is_some_and(|&p| capture.start() <= p && p < capture.end())
    }
    fn package_move(&mut self, value: &mut AstExpression, dest: &str) -> Result<bool> {
        let source = match &value.kind {
            X::Place(p) if self.products.contains_key(&p.base) => {
                let [P::Field { name, .. }] = p.projections.as_slice() else {
                    return Err(reject("expected a package field"));
                };
                let (_, parts) = &self.imports.products[self.products[&p.base]];
                let idx = parts
                    .iter()
                    .position(|(field, _)| field == name)
                    .ok_or_else(|| {
                        self.d.primary = Some(value.span);
                        reject("unknown package field")
                    })?;
                format!("$part{idx}${}", p.base)
            }
            X::Name(n)
                if self
                    .tokens
                    .get(n)
                    .is_some_and(|&i| self.imports.protocols[i].predicate.is_none()) =>
            {
                n.clone()
            }
            _ => return Ok(false),
        };
        self.move_token(&source, dest, value.span)?;
        value.kind = X::Name(source);
        Ok(true)
    }
    fn move_token(&mut self, source: &str, dest: &str, span: ByteSpan) -> Result<()> {
        if !self.owned.remove(source) {
            self.d.primary = Some(span);
            return Err(reject("package already moved"));
        }
        self.tokens.insert(dest.into(), self.tokens[source]);
        self.created.insert(dest.into(), self.created[source]);
        self.owned.insert(dest.into());
        Ok(())
    }
    fn block(&mut self, b: &mut AstBlock) -> Result<()> {
        let mut pending = std::mem::take(&mut b.statements).into_iter().peekable();
        while let Some(mut s) = pending.next() {
            let span = s.span;
            if let S::Match { scrutinee, arms } = s.kind {
                if !self.entry {
                    self.d.primary = Some(scrutinee.span);
                    return Err(reject("conditional results require the application entry"));
                }
                self.conditional(&scrutinee, arms, span, &mut b.statements)?;
                continue;
            }
            if matches!(&s.kind,S::Let{value,..} if matches!(value.kind,X::RawAddress{..})) {
                self.extraction(s, &mut pending, &mut b.statements)?;
                continue;
            }
            if let S::Let { name, .. } = &s.kind
                && !self.names.insert(name.clone())
            {
                return Err(reject("shadowed caller local"));
            }
            let binding = match &s.kind {
                S::Let {
                    annotation: Some(_),
                    ..
                } => return Err(reject("annotated local in sealed caller")),
                S::Let { name, .. } => Some(name.clone()),
                _ => None,
            };
            if let S::Let {
                value,
                name,
                mutable: false,
                ..
            } = &mut s.kind
                && self.data_binding(value, name, &mut b.statements)?
            {
                continue;
            }
            match &mut s.kind {
                S::Let { value, .. } | S::Evaluate { expression: value } => {
                    if let X::Call { callee, arguments } = &mut value.kind
                        && callee != "len"
                    {
                        if let Some((key, relation)) = self.imports.words.get(callee) {
                            // Never erase a computation, move, ill-typed argument
                            // or a guard not established by the caller.
                            use crate::HirIntegerType as I;
                            let invalid = reject("expected a bound word call with a u64 literal");
                            if binding.is_none() {
                                return Err(invalid);
                            }
                            let args = arguments
                                .iter()
                                .map(|a| match a.kind {
                                    X::Integer {
                                        value,
                                        explicit_usize,
                                        ..
                                    } => {
                                        Ok((if explicit_usize { I::Usize } else { I::U64 }, value))
                                    }
                                    _ => {
                                        Err(reject("expected a bound word call with a u64 literal"))
                                    }
                                })
                                .collect::<Result<Vec<_>>>()?;
                            let replacement = match relation {
                                Some(c) if c.accepts(&args) => AstExpression {
                                    span: value.span,
                                    kind: X::Integer {
                                        value: c.result,
                                        explicit_usize: false,
                                        explicit_u64: true,
                                    },
                                },
                                Some(_) => {
                                    return Err(reject("outside the issued computation domain"));
                                }
                                None if matches!(args.as_slice(), [(I::U64, _)]) => {
                                    self.witness(T::U64, value.span)?
                                }
                                None => return Err(invalid),
                            };
                            self.calls.push(ImportedCall {
                                target: key.clone(),
                                span: value.span,
                            });
                            *value = replacement;
                            b.statements.push(s);
                            continue;
                        }
                        if let Some((key, plan)) = self.imports.bindings.get(callee) {
                            self.calls.push(ImportedCall {
                                target: key.clone(),
                                span: value.span,
                            });
                            self.bind_product(plan, arguments, binding, span, &mut b.statements)?;
                            continue;
                        }
                        if let Some((key, protocol, op)) = self.imports.actions.get(callee) {
                            self.calls.push(ImportedCall {
                                target: key.clone(),
                                span: value.span,
                            });
                            let start = b.statements.len();
                            self.action(
                                *protocol,
                                *op,
                                arguments,
                                binding.clone(),
                                span,
                                &mut b.statements,
                            )?;
                            // A comparison can carry a scalar across a CFG edge
                            // without carrying the temporary loan. Keep the
                            // actual borrow and its use in one lexical scope.
                            if matches!(op, Action::View(_))
                                && let Some(next) = pending.peek()
                                && let S::Let {
                                    value: observed, ..
                                } = &next.kind
                                && matches!(observed.kind, X::Compare { .. })
                                && binding
                                    .as_ref()
                                    .is_some_and(|n| self.last_use(n, observed.span))
                            {
                                self.plain(observed)?;
                                let scope = ByteSpan::new(span.start(), next.span.end()).unwrap();
                                let temp = format!("$observation{}", self.parameters.len());
                                let mut body = b.statements.split_off(start);
                                body.push(AstStatement {
                                    span: next.span,
                                    kind: S::Assign {
                                        destination: AstPlace {
                                            base: temp.clone(),
                                            projections: vec![],
                                            span: next.span,
                                        },
                                        value: observed.clone(),
                                    },
                                });
                                b.statements.push(AstStatement {
                                    span,
                                    kind: S::Let {
                                        name: temp.clone(),
                                        mutable: true,
                                        annotation: None,
                                        value: AstExpression {
                                            span,
                                            kind: X::Bool(false),
                                        },
                                    },
                                });
                                b.statements.push(AstStatement {
                                    span: scope,
                                    kind: S::Block {
                                        block: AstBlock {
                                            span: scope,
                                            statements: body,
                                        },
                                    },
                                });
                                let mut capture = pending.next().unwrap();
                                let S::Let { value, name, .. } = &mut capture.kind else {
                                    unreachable!()
                                };
                                if !self.names.insert(name.clone()) {
                                    return Err(reject("shadowed caller local"));
                                }
                                value.kind = X::Name(temp);
                                b.statements.push(capture);
                            }
                            continue;
                        }
                        let params = self
                            .signatures
                            .get(callee)
                            .ok_or_else(|| Error::Import(callee.clone()))?;
                        if params.len() != arguments.len() {
                            return Err(reject("local arity"));
                        }
                        for (p, a) in params.iter().zip(arguments.iter()) {
                            if let Some(index) = sealed(p, self.imports) {
                                self.reborrow(a, index, (value.span, None))?;
                            } else {
                                self.plain(a)?;
                            }
                        }
                        for ty in &self.extras[callee] {
                            arguments.push(self.witness(ty.clone(), value.span)?);
                        }
                    } else {
                        if let Some(dest) = &binding
                            && self.package_move(value, dest)?
                        {
                            b.statements.push(s);
                            continue;
                        }
                        self.plain(value)?;
                        let source = match &value.kind {
                            X::Name(n) => Some(n),
                            X::Borrow { place, .. } => Some(&place.base),
                            _ => None,
                        };
                        if let Some(origin) = source.and_then(|n| self.views.get(n))
                            && let Some(alias) = binding
                        {
                            self.views.insert(alias, origin.clone());
                        }
                    }
                }
                S::Return { value } => {
                    if !self.owned.is_empty() {
                        return Err(self.outstanding(span, None));
                    }
                    if let Some(v) = value {
                        self.plain(v)?;
                    }
                }
                S::If {
                    condition,
                    then_block,
                    else_block,
                } => {
                    self.plain(condition)?;
                    let incoming = self.owned.clone();
                    self.block(then_block)?;
                    let left = std::mem::replace(&mut self.owned, incoming);
                    if let Some(b) = else_block {
                        self.block(b)?;
                    }
                    if self.owned != left {
                        return Err(self.outstanding(span, Some(&left)));
                    }
                }
                S::Block { block } => self.block(block)?,
                S::Assert { expression } => self.plain(expression)?,
                S::Assign { destination, value } => {
                    self.place(destination)?;
                    self.plain(value)?;
                    if matches!(&value.kind, X::Borrow { .. })
                        || name(value).is_some_and(|n| self.views.contains_key(n))
                    {
                        return Err(reject("reassigning a view is not supported"));
                    }
                }
                _ => return Err(reject("unsupported statement in sealed caller")),
            }
            b.statements.push(s);
        }
        Ok(())
    }
    fn bind_product(
        &mut self,
        plan: &protocol::migration::BindingPlan,
        args: &[AstExpression],
        binding: Option<String>,
        span: ByteSpan,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        use protocol::migration::ResultBinding;
        let Some(n) = binding else {
            return Err(reject("sealed operation signature mismatch"));
        };
        if plan.inputs.len() != args.len() {
            return Err(reject("sealed operation signature mismatch"));
        }
        match plan.result {
            ResultBinding::Single(dest) => {
                self.product(&plan.inputs, args, &[(dest, n)], span, out)
            }
            ResultBinding::Fields(product) => {
                let outputs = self.imports.products[product]
                    .1
                    .iter()
                    .enumerate()
                    .map(|(i, (_, part))| (*part, format!("$part{i}${n}")))
                    .collect::<Vec<_>>();
                self.product(&plan.inputs, args, &outputs, span, out)?;
                self.products.insert(n, product);
                Ok(())
            }
            ResultBinding::Word => {
                let [source] = plan.inputs.as_slice() else {
                    return Err(reject("expected one released group"));
                };
                self.action(*source, Action::PackageRelease, args, Some(n), span, out)
            }
        }
    }

    // The import projection has already fixed the joint domain and result
    // order. Consume each proof binding once. Additional/fewer proof tokens
    // do not model allocation/release by the callee.
    fn product(
        &mut self,
        inputs: &[usize],
        args: &[AstExpression],
        outputs: &[(usize, String)],
        span: ByteSpan,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        if inputs.len() != args.len()
            || args
                .iter()
                .any(|a| outputs.iter().any(|(_, n)| name(a) == Some(n)))
        {
            return Err(reject("unbound package argument"));
        }
        for (i, (dest, n)) in outputs.iter().enumerate() {
            if let Some(arg) = args.get(i) {
                self.action(
                    inputs[i],
                    Action::PackageMove(*dest),
                    std::slice::from_ref(arg),
                    Some(n.clone()),
                    span,
                    out,
                )?;
            } else {
                self.action(
                    *dest,
                    Action::PackageCreate,
                    &[],
                    Some(n.clone()),
                    span,
                    out,
                )?;
            }
        }
        for (arg, ty) in args.iter().zip(inputs).skip(outputs.len()) {
            let owner = name(arg).ok_or(reject("expected a named package"))?;
            if self.tokens.get(owner) != Some(ty) || !self.owned.remove(owner) {
                self.d.target(&self.calls.last().unwrap().target);
                self.d.primary = Some(arg.span);
                return Err(reject("expected a live package of the declared type"));
            }
            out.push(AstStatement {
                kind: S::Free {
                    pointer: owner.into(),
                },
                span,
            });
        }
        Ok(())
    }

    fn action(
        &mut self,
        protocol: usize,
        op: Action,
        args: &[AstExpression],
        binding: Option<String>,
        span: ByteSpan,
        out: &mut Vec<AstStatement>,
    ) -> Result<()> {
        let expr = |kind| AstExpression { kind, span };
        let statement = |kind| AstStatement { kind, span };
        let number = |value| {
            expr(X::Integer {
                value,
                explicit_u64: false,
                explicit_usize: true,
            })
        };
        let init = |name, value, mutable| {
            statement(S::Let {
                name,
                mutable,
                value,
                annotation: None,
            })
        };
        let place = |base: String| AstPlace {
            base,
            span,
            projections: vec![P::Field {
                name: VIEW.into(),
                span,
            }],
        };
        let assign = |destination, value| statement(S::Assign { destination, value });
        let capacity = self.imports.capacity;
        let empty = || {
            expr(X::ArrayRepeat {
                value: Box::new(expr(X::Integer {
                    value: 0,
                    explicit_u64: true,
                    explicit_usize: false,
                })),
                length: capacity,
            })
        };
        let idx = self.calls.len() - 1;
        let site = (self.calls[idx].span, Some(idx));
        // Replace models two distinct responsibilities, not a cast of the
        // old token. Never copy values or private layout into the new model.
        if let Action::Replace(dest) = op {
            if binding.is_none() {
                return Err(reject("missing replacement owner"));
            }
            self.action(protocol, Action::Consume, args, None, span, out)?;
            return self.action(dest, Action::Create, &[], binding, span, out);
        }
        match (op, args, binding) {
            (
                Action::SegmentRelease(_) | Action::SegmentReturn | Action::TreeReturn,
                [arg, rest @ ..],
                Some(n),
            ) => {
                let (coordinates, action) = match (op, rest) {
                    (Action::SegmentRelease(count), coordinates) if coordinates.len() == count => {
                        (coordinates, Action::PackageRelease)
                    }
                    (Action::SegmentReturn | Action::TreeReturn, words)
                        if words.len() == if op == Action::TreeReturn { 4 } else { 3 } =>
                    {
                        // The selector and limit are real expressions, not
                        // erased proof coordinates. Evaluate each once.
                        let (ends, scalars) = words.split_at(2);
                        for (i, value) in scalars.iter().enumerate() {
                            self.plain(value)?;
                            out.push(AstStatement {
                                span: value.span,
                                kind: S::Let {
                                    name: format!("$word${idx}${i}"),
                                    mutable: false,
                                    value: value.clone(),
                                    annotation: Some(T::U64),
                                },
                            });
                        }
                        (ends, Action::PackageMove(protocol))
                    }
                    (Action::TreeReturn, _) => {
                        self.d.target(&self.calls[idx].target);
                        self.d.primary = Some(self.calls[idx].span);
                        return Err(reject("wrong tree reader argument count"));
                    }
                    _ => return Err(reject("wrong segment argument count")),
                };
                for end in coordinates {
                    if !matches!(&end.kind,X::NullPointer{pointee:T::Named(ty)} if ty==&self.imports.protocols[protocol].ty)
                    {
                        self.d.target(&self.calls[idx].target);
                        self.d.primary = Some(end.span);
                        return Err(reject(if op == Action::TreeReturn {
                            "expected the tree's typed null boundary"
                        } else {
                            "expected the segment's typed null endpoint"
                        }));
                    }
                }
                self.action(
                    protocol,
                    action,
                    std::slice::from_ref(arg),
                    Some(n),
                    span,
                    out,
                )?;
            }
            (Action::PackageMove(_) | Action::PackageRelease, [arg], Some(n)) => {
                let owner = name(arg).ok_or(reject("expected a named package"))?;
                if self.tokens.get(owner) != Some(&protocol) || !self.owned.remove(owner) {
                    self.d.target(&self.calls[idx].target);
                    self.d.primary = Some(arg.span);
                    return Err(reject("expected a live package of the declared type"));
                }
                if let Action::PackageMove(dest) = op {
                    // Preserve the actual linear proof token across a checked
                    // permutation. Never model a relay as a fresh allocation.
                    self.tokens.insert(n.clone(), dest);
                    self.owned.insert(n.clone());
                    self.created.insert(n.clone(), idx);
                    out.push(init(n, arg.clone(), false));
                } else {
                    out.push(statement(S::Free {
                        pointer: owner.into(),
                    }));
                    // No private payload value or equality between invocations
                    // follows from the release proof.
                    out.push(init(n, self.witness(T::U64, span)?, false));
                }
            }
            (Action::Create | Action::PackageCreate, [], Some(n)) => {
                self.tokens.insert(n.clone(), protocol);
                self.owned.insert(n.clone());
                self.created.insert(n.clone(), idx);
                out.push(init(
                    n.clone(),
                    expr(X::Allocate {
                        element_type: T::Named(self.imports.protocols[protocol].ty.clone()),
                        count: 1,
                    }),
                    false,
                ));
                out.push(assign(place(n), empty()));
            }
            (Action::Consume, [arg], None)
                if name(arg).is_some_and(|n| {
                    self.tokens.get(n) == Some(&protocol) && self.created.contains_key(n)
                }) =>
            {
                let owner = name(arg).unwrap();
                self.reuse(owner, site);
                self.owned.remove(owner);
                out.push(statement(S::Free {
                    pointer: owner.into(),
                }))
            }
            (Action::Restore, [arg], None) => {
                self.reborrow(arg, protocol, site)?;
                let receiver = "$receiver".to_owned();
                out.push(statement(S::Block {
                    block: AstBlock {
                        span,
                        statements: vec![
                            init(receiver.clone(), arg.clone(), false),
                            assign(place(receiver), empty()),
                        ],
                    },
                }));
            }
            (Action::View(limit), [arg, count], Some(n)) => {
                let base = self.reborrow(arg, protocol, site)?;
                self.views.insert(n.clone(), (base.clone(), idx));
                if !matches!(
                    count.kind,
                    X::Name(_)
                        | X::Integer {
                            explicit_usize: true,
                            ..
                        }
                ) {
                    return Err(reject("expected atomic count"));
                }
                self.plain(count)?;
                let le = |left, right| {
                    expr(X::Compare {
                        predicate: AstIntegerPredicate::LessOrEqual,
                        left: Box::new(left),
                        right: Box::new(right),
                        operation_span: span,
                    })
                };
                out.push(statement(S::Assert {
                    expression: le(count.clone(), number(limit)),
                }));
                // Havoc the entire projection before each new loan. Every
                // length 0..=count is represented, even for identical calls.
                let data = self.witness(storage(self.imports), span)?;
                let k = self.witness(T::Usize, span)?;
                let len = format!("$length{}", self.parameters.len());
                out.push(init(len.clone(), number(0), true));
                out.push(statement(S::If {
                    condition: le(k.clone(), count.clone()),
                    then_block: AstBlock {
                        span,
                        statements: vec![assign(
                            AstPlace {
                                base: len.clone(),
                                projections: vec![],
                                span,
                            },
                            k,
                        )],
                    },
                    else_block: None,
                }));
                out.push(assign(place(base.clone()), data));
                let mut view = place(base);
                view.projections.push(P::Slice {
                    start: Some(Box::new(number(0))),
                    end: Some(Box::new(expr(X::Name(len)))),
                    span,
                });
                out.push(init(
                    n,
                    expr(X::Borrow {
                        place: view,
                        mutable: true,
                    }),
                    false,
                ));
            }
            (Action::SegmentInsert, _, _) => {
                return Err(reject("insertion requires a detached member"));
            }
            _ => return Err(reject("sealed operation signature mismatch")),
        }
        Ok(())
    }
}

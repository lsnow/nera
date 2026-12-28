//! Written syntax only, before instantiation and proof lowering.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SourceCost {
    pub functions: usize,
    pub statements: usize,
    pub asserts: usize,
    pub requires: usize,
    pub ensures: usize,
    pub frames: usize,
    pub invariants: usize,
    pub predicates: usize,
    pub witnesses: usize,
    pub actions: usize,
    pub folds: usize,
    pub unfolds: usize,
    pub helpers: usize,
    pub applications: usize,
    pub lifetimes: usize,
    pub code_lines: usize,
    pub annotation_lines: usize,
}
impl SourceCost {
    pub fn contracts(self) -> usize {
        self.requires + self.ensures + self.frames
    }
    /// Clauses per 100 runtime statements, not a percentage of statements.
    pub fn density(self) -> Option<f64> {
        (self.statements != 0).then(|| 100.0 * self.contracts() as f64 / self.statements as f64)
    }
    /// Syntax-only inventory for detached caller sources. Not an admission check.
    pub fn parse(source: &SourceFile, module: bool) -> Option<Self> {
        let tokens = lex(source);
        if !tokens.issues().is_empty() {
            return None;
        }
        let ast = parser::parse(source, tokens.tokens(), module).ok()?.ast;
        Some(Self::read(source, &ast, &tokens))
    }
    fn read(source: &SourceFile, ast: &AstFile, lexed: &Lexed) -> Self {
        let mut s = Self {
            functions: ast.functions.len(),
            helpers: ast.helpers.len(),
            predicates: ast.predicates.len(),
            ..Self::default()
        };
        let mut spans: Vec<_> = ast.helpers.iter().map(|h| h.span).collect();
        for d in &ast.deliveries {
            spans.push(d.span);
            s.ensures += d.equations.len();
        }
        if let Some(p) = &ast.protocol {
            spans.push(p.span);
            s.predicates += p.states.len();
            s.requires += p
                .operations
                .iter()
                .filter(|op| !op.requires.is_empty())
                .count();
            s.ensures += p.operations.len();
        }
        for p in &ast.predicates {
            spans.push(p.span);
            s.witnesses += match &p.body {
                AstPredicateBody::Finite(b) => b.witnesses.len(),
                AstPredicateBody::Inductive(c) => c.base.witnesses.len() + c.step.witnesses.len(),
            };
        }
        for f in &ast.functions {
            for c in &f.clauses {
                spans.push(c.span);
                if c.effect.is_some() {
                    s.frames += 1;
                } else if c.ensures {
                    s.ensures += 1;
                } else {
                    s.requires += 1;
                }
                s.applications += usize::from(c.helper.is_some());
            }
            s.block(&f.body, &mut spans);
        }
        // Each non-trivia token touches code; annotation lines are a subset,
        // including mixed lines. Whitespace/comments inside a clause do not count.
        spans.sort_by_key(|s| s.start());
        let mut spans = spans.into_iter().peekable();
        let mut end = 0;
        let mut cursor = 0;
        let mut line = 0;
        let mut last = None;
        let mut marked = None;
        for token in lexed
            .tokens()
            .iter()
            .filter(|t| !t.kind().is_trivia() && t.kind() != TokenKind::Eof)
        {
            let span = token.span();
            while let Some(s) = spans.next_if(|s| s.start() <= span.start()) {
                end = end.max(s.end());
            }
            let lifetime = token.kind() == TokenKind::Lifetime;
            s.lifetimes += usize::from(lifetime);
            for &b in &source.bytes()[cursor..span.end()] {
                if cursor >= span.start() && b != b'\n' && b != b'\r' {
                    if last != Some(line) {
                        s.code_lines += 1;
                        last = Some(line);
                    }
                    if (lifetime || cursor < end) && marked != Some(line) {
                        s.annotation_lines += 1;
                        marked = Some(line);
                    }
                }
                line += usize::from(b == b'\n');
                cursor += 1;
            }
        }
        s
    }
    fn block(&mut self, b: &AstBlock, spans: &mut Vec<ByteSpan>) {
        use AstStatementKind::*;
        for s in &b.statements {
            match &s.kind {
                Predicate {
                    operation,
                    witnesses,
                    helper,
                    ..
                } => {
                    spans.push(s.span);
                    self.actions += 1;
                    self.folds += usize::from(matches!(operation, AstPredicateOperation::Fold));
                    self.unfolds += usize::from(matches!(operation, AstPredicateOperation::Unfold));
                    self.witnesses += witnesses.len();
                    self.applications += usize::from(helper.is_some());
                    continue;
                }
                Block { block } => {
                    self.block(block, spans);
                    continue;
                }
                If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.block(then_block, spans);
                    if let Some(b) = else_block {
                        self.block(b, spans);
                    }
                }
                While {
                    invariants, body, ..
                }
                | For {
                    invariants, body, ..
                } => {
                    spans.extend(invariants.iter().map(|i| i.span));
                    self.invariants += invariants.len();
                    self.applications += invariants.iter().filter(|i| i.helper.is_some()).count();
                    self.block(body, spans);
                }
                Match { arms, .. } => {
                    for arm in arms {
                        self.block(&arm.body, spans);
                    }
                }
                Assert { .. } => self.asserts += 1,
                Declare { .. }
                | Let { .. }
                | Assign { .. }
                | Store { .. }
                | Free { .. }
                | Return { .. }
                | Break
                | Continue
                | Evaluate { .. } => {}
            }
            self.statements += 1;
        }
    }
}
impl crate::session::SourceAnalysis {
    /// All parsed input files, keyed by logical path. No guessed layer roles.
    pub fn source_costs(&self) -> Option<BTreeMap<&str, SourceCost>> {
        let db = self.input().sources();
        let files = self.frontend().files();
        if files.is_empty() {
            return None;
        }
        files
            .iter()
            .map(|file| {
                let mapped = self.locate_file_span(file.source, ByteSpan::empty())?;
                let input = db.entry(mapped.source)?;
                Some((
                    input.logical_name(),
                    SourceCost::read(input.file(), &file.ast, &file.lexed),
                ))
            })
            .collect()
    }
}

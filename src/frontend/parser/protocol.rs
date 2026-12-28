use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::frontend) struct Declaration {
    pub name: String,
    pub ty: String,
    pub field: String,
    pub states: [String; 2],
    pub words: [u64; 2],
    pub fragment: String,
    pub operations: Vec<Operation>,
    pub span: ByteSpan,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::frontend) struct Operation {
    pub name: String,
    pub requires: Vec<(String, String)>,
    pub ensures: Vec<(String, String)>,
    pub span: ByteSpan,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::frontend) struct Delivery {
    pub function: String,
    pub equations: Vec<(Vec<String>, String, String)>,
    pub span: ByteSpan,
}
impl Parser<'_, '_> {
    pub(super) fn parse_delivery(&mut self) -> Result<Delivery, FrontendFailure> {
        use Punctuation::*;
        let start = self.bump().span().start();
        let function = self.protocol_identifier()?;
        self.expect_punctuation(LeftBrace, "expected delivery equations")?;
        let mut equations = vec![];
        while !self.at_punctuation(RightBrace) {
            if equations.len() == crate::predicate_logic::MAX_PREDICATE_PARAMETERS {
                return Err(FrontendFailure::unsupported(
                    self.current().span(),
                    "too many delivery equations",
                ));
            }
            self.expect(TokenKind::Keyword(Keyword::Result), "expected result path")?;
            self.expect_punctuation(Dot, "expected result field")?;
            let mut output = vec![self.protocol_identifier()?];
            if self.at_punctuation(Dot) {
                self.bump();
                output.push(self.protocol_identifier()?);
            }
            self.expect_punctuation(EqualEqual, "expected `==` between owner paths")?;
            let input = self.protocol_identifier()?;
            self.expect_punctuation(Dot, "expected input field")?;
            let field = self.protocol_identifier()?;
            self.expect_punctuation(Semicolon, "expected `;` after delivery equation")?;
            equations.push((output, input, field));
        }
        Ok(Delivery {
            function,
            equations,
            span: span(start, self.bump().span().end()),
        })
    }

    fn protocol_identifier(&mut self) -> Result<String, FrontendFailure> {
        let tok = self.expect(TokenKind::Identifier, "expected protocol identifier")?;
        Ok(self.identifier_text(tok))
    }
    fn product(&mut self) -> Result<Vec<(String, String)>, FrontendFailure> {
        let mut items = vec![];
        loop {
            let name = self.protocol_identifier()?;
            self.expect_punctuation(Punctuation::LeftParen, "expected resource position")?;
            let place = if self.current().kind() == TokenKind::Keyword(Keyword::Result) {
                self.bump();
                "result".into()
            } else {
                self.protocol_identifier()?
            };
            self.expect_punctuation(Punctuation::RightParen, "expected `)`")?;
            items.push((name, place));
            if !self.at_punctuation(Punctuation::Star) {
                break;
            }
            self.bump();
        }
        self.expect_punctuation(
            Punctuation::Semicolon,
            "expected `;` after resource product",
        )?;
        Ok(items)
    }
    pub(super) fn parse_protocol(&mut self) -> Result<Declaration, FrontendFailure> {
        use Punctuation::*;
        let start = self.bump().span().start();
        let name = self.protocol_identifier()?;
        self.expect_punctuation(LeftParen, "expected protocol binder")?;
        let root = self.protocol_identifier()?;
        self.expect_punctuation(Colon, "expected `:`")?;
        let ty = self.protocol_identifier()?;
        self.expect_punctuation(RightParen, "expected `)`")?;
        self.expect_punctuation(LeftBrace, "expected protocol body")?;
        let mut states = [String::new(), String::new()];
        let mut words = [0; 2];
        let mut field = String::new();
        let mut fragment = String::new();
        for i in 0..2 {
            if self.current().raw(self.source) != b"predicate" {
                return Err(FrontendFailure::syntax(
                    self.current().span(),
                    "expected representation predicate",
                ));
            }
            self.bump();
            states[i] = self.protocol_identifier()?;
            if i == 1 {
                self.expect_punctuation(LeftParen, "expected fragment binder")?;
                fragment = self.protocol_identifier()?;
                self.expect_punctuation(RightParen, "expected `)`")?;
            }
            self.expect_punctuation(LeftBrace, "expected representation body")?;
            let at = self.current().span();
            if self.protocol_identifier()? != root {
                return Err(FrontendFailure::elaboration(
                    at,
                    "unknown representation binder",
                ));
            }
            self.expect_punctuation(Dot, "expected representation field")?;
            let f = self.protocol_identifier()?;
            if i == 1 && f != field {
                return Err(FrontendFailure::unsupported(
                    at,
                    "both states must encode the same field",
                ));
            }
            field = f;
            self.expect_punctuation(EqualEqual, "expected `==`")?;
            let token = self.expect(TokenKind::IntegerLiteral, "expected u64 state value")?;
            words[i] = parse_core_integer(token.raw(self.source))
                .map_err(|_| FrontendFailure::syntax(token.span(), "expected u64 state value"))?
                .0;
            self.expect_punctuation(Semicolon, "expected `;`")?;
            self.expect_punctuation(RightBrace, "expected `}`")?;
        }
        let mut operations = vec![];
        while !self.at_punctuation(RightBrace) {
            let begin = self
                .expect(
                    TokenKind::Keyword(Keyword::Fn),
                    "expected operation contract",
                )?
                .span()
                .start();
            let name = self.protocol_identifier()?;
            self.expect_punctuation(LeftBrace, "expected contract body")?;
            let requires = if self.current().kind() == TokenKind::Keyword(Keyword::Requires) {
                self.bump();
                self.product()?
            } else {
                vec![]
            };
            self.expect(TokenKind::Keyword(Keyword::Ensures), "expected `ensures`")?;
            let ensures = self.product()?;
            let end = self
                .expect_punctuation(RightBrace, "expected `}`")?
                .span()
                .end();
            operations.push(Operation {
                name,
                requires,
                ensures,
                span: span(begin, end),
            });
        }
        let end = self.bump().span().end();
        Ok(Declaration {
            name,
            ty,
            field,
            states,
            words,
            fragment,
            operations,
            span: span(start, end),
        })
    }
}

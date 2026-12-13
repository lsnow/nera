//! Declaration-only helper syntax; no runtime proof statement is admitted.
use super::*;
use crate::frontend::{AstHelper, AstHelperUse};
use crate::predicate_logic::auxiliary::{MAX_DEPENDENCIES, MAX_PARAMETERS};

impl Parser<'_, '_> {
    pub(super) fn parse_helper(&mut self) -> Result<AstHelper, FrontendFailure> {
        let start = self.bump().span().start();
        let name = self.expect(
            TokenKind::Identifier,
            "expected auxiliary specification name",
        )?;
        self.expect_punctuation(Punctuation::LeftParen, "expected helper parameters")?;
        let parameters = self.parse_parameters()?;
        self.expect_punctuation(Punctuation::LeftBrace, "expected declaration body")?;
        self.expect(
            TokenKind::Keyword(Keyword::Requires),
            "expected one helper premise",
        )?;
        let premise = self.parse_logical_expression()?;
        self.expect_punctuation(Punctuation::Semicolon, "expected `;` after premise")?;
        self.expect(
            TokenKind::Keyword(Keyword::Ensures),
            "expected one helper conclusion",
        )?;
        let conclusion = self.parse_logical_expression()?;
        self.expect_punctuation(Punctuation::Semicolon, "expected `;` after conclusion")?;
        let induction = if self.current().kind() == TokenKind::Identifier
            && self.current().raw(self.source) == b"induction"
        {
            self.bump();
            let parameter = self.expect(TokenKind::Identifier, "expected induction parameter")?;
            self.expect_punctuation(
                Punctuation::Semicolon,
                "expected `;` after induction parameter",
            )?;
            Some(self.identifier_text(parameter))
        } else {
            None
        };
        let mut dependencies = Vec::new();
        while self.current().kind() == TokenKind::Identifier
            && self.current().raw(self.source) == b"using"
        {
            self.bump();
            let dependency = self.expect(TokenKind::Identifier, "expected helper dependency")?;
            dependencies.push(self.identifier_text(dependency));
            if dependencies.len() > MAX_DEPENDENCIES {
                return Err(FrontendFailure::unsupported(
                    dependency.span(),
                    "helper dependency budget exceeded",
                ));
            }
            self.expect_punctuation(Punctuation::Semicolon, "expected `;` after dependency")?;
        }
        let end = self
            .expect_punctuation(
                Punctuation::RightBrace,
                "expected end of auxiliary declaration; proof bodies are not supported",
            )?
            .span()
            .end();
        Ok(AstHelper {
            name: self.identifier_text(name),
            parameters,
            premise,
            conclusion,
            dependencies,
            induction,
            span: span(start, end),
        })
    }

    pub(super) fn parse_helper_use(&mut self) -> Result<Option<AstHelperUse>, FrontendFailure> {
        if self.current().kind() != TokenKind::Identifier
            || self.current().raw(self.source) != b"using"
        {
            return Ok(None);
        }
        let start = self.bump().span().start();
        // `using (actuals)` requests bounded selection, without reserving a
        // new identifier or falling back from a misspelled explicit name.
        let name = if self.at_punctuation(Punctuation::LeftParen) {
            String::new()
        } else {
            let token = self.expect(TokenKind::Identifier, "expected auxiliary candidate")?;
            self.identifier_text(token)
        };
        self.expect_punctuation(Punctuation::LeftParen, "expected helper actuals")?;
        let mut arguments = Vec::new();
        while !self.at_punctuation(Punctuation::RightParen) {
            let argument = self.expect(
                TokenKind::Identifier,
                "helper actuals must be direct parameters",
            )?;
            arguments.push(self.identifier_text(argument));
            if arguments.len() > MAX_PARAMETERS {
                return Err(FrontendFailure::unsupported(
                    argument.span(),
                    "helper argument budget exceeded",
                ));
            }
            if !self.at_punctuation(Punctuation::Comma) {
                break;
            }
            self.bump();
        }
        let end = self
            .expect_punctuation(Punctuation::RightParen, "expected `)` after helper actuals")?
            .span()
            .end();
        Ok(Some(AstHelperUse {
            name,
            arguments,
            span: span(start, end),
        }))
    }
}

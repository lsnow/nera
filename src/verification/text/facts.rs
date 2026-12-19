//! Explanations use only the current immutable preview. Keep expansion bounded
//! separately from verifier limits; truncated output is never evidence of absence.
use super::*;
use crate::verification::facts::FactKey;
use std::collections::BTreeSet;

impl Renderer<'_> {
    pub(super) fn fact_context(
        &mut self,
        d: &crate::VerifierDiagnostic,
        shown: &mut BTreeSet<(VirFunctionId, FactKey)>,
    ) {
        if let Some(id) = d.checked_clause()
            && let Some(unit) = self.preview.validated_unit().map(|u| u.as_unit())
            && let Some(c) = unit.specs.clause(id)
        {
            writeln!(
                self.out,
                "  checked declaration: {:?} {:?}",
                c.owner, c.origin
            )
            .unwrap();
            if let Some(pos) = unit.source_map.source_span_for_origin(c.origin.origin()) {
                self.position(pos);
            }
        }
        let mut groups = d.fact_sources().peekable();
        if groups.peek().is_none() {
            writeln!(self.out, "  no recorded query or provenance sources").unwrap();
        }
        for group in groups.by_ref().take(3) {
            writeln!(
                self.out,
                "  candidate sources (not premises): case={} {:?}{}",
                group.case,
                group.scope,
                if group.truncated {
                    " [sources truncated]"
                } else {
                    ""
                }
            )
            .unwrap();
            for candidate in group.candidates.iter().take(3) {
                self.position(candidate.source_position());
            }
            if group.candidates.is_empty() {
                writeln!(self.out, "    no candidate recorded").unwrap();
            }
            if group.candidates.len() > 3 {
                writeln!(self.out, "    [candidate display truncated]").unwrap();
            }
        }
        if groups.next().is_some() {
            writeln!(self.out, "  [source group display truncated]").unwrap();
        }
        let Some(key) = d.fact_key() else { return };
        self.show_fact(d, key, shown);
    }
    pub(super) fn resource_context(
        &mut self,
        index: usize,
        d: &crate::VerifierDiagnostic,
        shown: &mut BTreeSet<(VirFunctionId, FactKey)>,
    ) {
        use crate::verification::facts::ResourceRelation;
        let Some(context) = self.preview.resource_context(index) else {
            return;
        };
        for site in context.sites {
            writeln!(
                self.out,
                "  related resource (not proof of conflict): {:?}",
                site.relation
            )
            .unwrap();
            if let Some(pos) = site.position {
                self.position(pos);
            }
            if let ResourceRelation::SameAllocationLoan { loan, .. } = site.relation {
                self.show_fact(d, FactKey::Loan(loan), shown);
            }
        }
        if context.truncated {
            writeln!(self.out, "  [resource context truncated]").unwrap();
        }
    }
    fn show_fact(
        &mut self,
        d: &crate::VerifierDiagnostic,
        key: FactKey,
        shown: &mut BTreeSet<(VirFunctionId, FactKey)>,
    ) {
        let subject = (d.function(), key);
        if shown.contains(&subject) {
            writeln!(self.out, "  see preceding fact trace for {subject:?}").unwrap();
            return;
        }
        if shown.len() >= 8 {
            writeln!(self.out, "  [fact trace display truncated]").unwrap();
            return;
        }
        shown.insert(subject);
        let Some(trace) = self.preview.fact_trace(d.function(), key) else {
            return;
        };
        writeln!(
            self.out,
            "  fact trace for {subject:?} (block-local observations, not execution order):"
        )
        .unwrap();
        if trace.events.is_empty() {
            writeln!(self.out, "    no retained observation").unwrap();
        }
        for event in trace.events.iter().take(12) {
            writeln!(
                self.out,
                "    {:?} {:?}: {:?} -> {:?}{}{}",
                event.location,
                event.change,
                event.before,
                event.after,
                if event.loop_block { " [loop]" } else { "" },
                if event.last_operand_in_block {
                    " [last operand in block]"
                } else {
                    ""
                }
            )
            .unwrap();
            if let Some(position) = event.position {
                self.position(position);
            }
        }
        if trace.truncated || trace.events.len() > 12 {
            writeln!(self.out, "    [fact trace truncated]").unwrap();
        }
    }
}

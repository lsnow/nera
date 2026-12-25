//! Optional, current-thread engineering measurements. No verifier inputs or
//! handles are stored here. A nested measurement is included in its parent.
use super::{
    ObligationStatus,
    relation::difference::{DifferenceEvidence, DifferenceStop},
};
use std::{
    cell::RefCell,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Work {
    pub cfg_attempts: u64,
    pub block_visits: u64,
    pub refinement_passes: u64,
    pub refinement_visits: u64,
    pub link_rounds: u64,
    pub accepted_rounds: u64,
    pub candidate_attempts: u64,
    pub failed_candidates: u64,
    pub candidate_errors: u64,
    pub journal_queries: u64,
    pub difference_queries: u64,
    pub difference_unknown: u64,
    pub difference_refuted: u64,
    pub difference_budget: u64,
    pub difference_inconsistent: u64,
    pub difference_invalid: u64,
    pub difference_overflow: u64,
    pub difference_steps: u64,
    pub completed_branches: u64,
}
/// Source IDs are local to one invocation of verify_program (1-based).
#[derive(Clone, Debug, Default)]
pub struct Measurement {
    pub work: Work,
    pub elapsed: Duration,
    /// Wall time inside the bounded difference solver on this thread only.
    /// Included in `elapsed`; not a cost of all relation queries or evidence replay.
    pub difference_elapsed: Duration,
    pub programs: u64,
    pub layers: std::collections::BTreeMap<(u64, crate::VirSourceId), Work>,
    /// Global phases, unmapped bodies, or work after the layer limit.
    pub unattributed: Work,
    pub truncated: bool,
}
#[derive(Default)]
struct Frame {
    sample: Measurement,
    active: Option<crate::VirSourceId>,
}
thread_local! {
    static SCOPES: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
}
// The optional observer must never make ordinary verification depend on TLS
// availability, including calls during thread-local destruction.
#[inline]
fn with_frames(f: impl FnOnce(&mut [Frame])) {
    let _ = SCOPES.try_with(|s| {
        if let Ok(mut frames) = s.try_borrow_mut()
            && !frames.is_empty()
        {
            f(&mut frames);
        }
    });
}
pub(super) fn program() {
    with_frames(|frames| {
        for f in frames {
            f.sample.programs = f.sample.programs.saturating_add(1);
        }
    });
}
pub(super) struct Body;
impl Drop for Body {
    fn drop(&mut self) {
        with_frames(|frames| {
            for f in frames {
                f.active = None;
            }
        });
    }
}
/// analyze_one is non-recursive: SCC iterations and link rounds call it serially.
pub(super) fn body(unit: &crate::ResolvedVirUnit<'_>, function: crate::VirFunctionId) -> Body {
    with_frames(|frames| {
        let source = unit
            .as_unit()
            .source_map
            .source_span(crate::VirLocation::FunctionEntry { function })
            .map(|s| s.source);
        for frame in frames {
            frame.active = source;
        }
    });
    Body
}
struct Scope;
impl Drop for Scope {
    fn drop(&mut self) {
        SCOPES.with_borrow_mut(|s| {
            s.pop();
        });
    }
}
/// Execute exactly once. Counts all work on this thread during the closure,
/// including abandoned attempts and mandatory replay, not child threads.
pub fn measure<T>(run: impl FnOnce() -> T) -> (T, Measurement) {
    SCOPES.with_borrow_mut(|s| s.push(Frame::default()));
    let _scope = Scope;
    let start = Instant::now();
    let result = run();
    let elapsed = start.elapsed();
    let mut sample = SCOPES.with_borrow_mut(|s| std::mem::take(&mut s.last_mut().unwrap().sample));
    sample.elapsed = elapsed;
    (result, sample)
}
#[inline]
pub(super) fn count(mut observe: impl FnMut(&mut Work)) {
    with_frames(|scopes| {
        for frame in scopes {
            let s = &mut frame.sample;
            observe(&mut s.work);
            if let Some(id) = frame.active {
                let key = (s.programs, id);
                if s.layers.len() < 4096 || s.layers.contains_key(&key) {
                    observe(s.layers.entry(key).or_default());
                    continue;
                }
                s.truncated = true;
            }
            observe(&mut s.unattributed);
        }
    });
}
// Keep clocks out of ordinary verification and out of deterministic Work.
#[inline]
pub(super) fn difference(run: impl FnOnce() -> DifferenceEvidence) -> DifferenceEvidence {
    let mut start = None;
    with_frames(|_| start = Some(Instant::now()));
    let evidence = run();
    if let Some(start) = start {
        let elapsed = start.elapsed();
        with_frames(|frames| {
            for frame in frames {
                frame.sample.difference_elapsed =
                    frame.sample.difference_elapsed.saturating_add(elapsed);
            }
        });
        record_difference(&evidence);
    }
    evidence
}
fn record_difference(e: &DifferenceEvidence) {
    count(|w| {
        w.difference_queries = w.difference_queries.saturating_add(1);
        w.difference_steps = w.difference_steps.saturating_add(e.steps as u64);
        w.completed_branches = w.completed_branches.saturating_add(e.branches.len() as u64);
        w.difference_unknown = w
            .difference_unknown
            .saturating_add(u64::from(e.status == ObligationStatus::Unknown));
        w.difference_refuted = w
            .difference_refuted
            .saturating_add(u64::from(e.status == ObligationStatus::Refuted));
        let slot = match e.stop {
            DifferenceStop::Complete => return,
            DifferenceStop::Budget => &mut w.difference_budget,
            DifferenceStop::Inconsistent => &mut w.difference_inconsistent,
            DifferenceStop::InvalidInput => &mut w.difference_invalid,
            DifferenceStop::ArithmeticOverflow => &mut w.difference_overflow,
        };
        *slot = slot.saturating_add(1);
    });
}

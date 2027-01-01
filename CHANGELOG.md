# Changelog

All notable changes to the public Nera preview are documented here.

## Unreleased

- Added `protocol` declarations for single-use claims. Verification checks
  operation bodies, branches, loop back edges and cleanup on normal exits.
- Added `pub protocol` for opaque providers. Direct clients can transfer live
  claims using only issued public contracts. Linking rechecks the selected
  implementation, its call sites and each resource transfer.
- Added private `delivery` equations for finite owner packages. Issuing a
  split or merge now requires a mapping from result fields to original owners.
  Linking checks that mapping again against the selected implementation.
- Extended delivery checks to recursive list removal, reinsertion and subtree
  transfers. Paths that share a return block still need separate proofs.
  Linking checks the original owners, their permissions and the unchanged
  parts of each structure against the selected implementation.
- Allowed consecutive `fold` operations to regroup connected sets of owners
  in any output order. This does not change the public package field order.
- Closed programs can select interior nodes by unsigned order or move tree
  branches in either direction. V4 imports still require equality selection
  and first-to-second tree transfers. A forwarding call alone cannot reissue
  a structured delivery contract.
- Check each original owner's type and initialization when regrouping linked
  packages. Creation, rearrangement and destruction now account for caller
  storage separately from the objects it holds.
- Preserve individual call results before control-flow joins. A list search
  can cover several key intervals at one call site. Each hit must deliver the
  correct member, even when several hits use the same return instruction.
- Allow an intact search result to move through immutable local bindings
  before unpacking. A key comparison may be computed before the tail check,
  but it cannot select the tail. Verification checks the actual branch,
  recursive result, link writes and returned permissions on every path.
- Allow a list search to compute several comparisons and reread preserved
  links after recursion while holding the relevant owner. Only the comparison
  used to select a node determines the search policy.
- Replay recursive removal paths before issuing or linking a provider. Check
  each child result against its parent path and derive optional sequence
  guarantees from observed links and original nodes, not exit names.
- Check recursive list results against the original nodes and replay both
  reinsertion paths before issuing or linking a provider. Reinsertion consumes
  the detached member's permission and receipt exactly once.
- Track the intact result through each branch and jump, including empty
  blocks. Unpacking rebuilds the list from the records removed at the call
  rather than installing a predicted result.
- Check ownership transfers across blocks using the actual arguments. A
  sealed permission passed twice can no longer reopen a package through the
  first destination. List and tree proofs reject omitted live permissions
  before projecting the destination state.
- Preserve the root binding and hidden nodes of each untouched list while
  the caller handles a search result.
- Derive recursive list steps from the predicate declaration and check every
  child argument, including the last node of a segment when specified.
- Check the order and grouping of original list nodes at removal, unpacking
  and reinsertion. Forwarding an intact result does not unpack it.
- Match each package predicate in `requires` and `ensures` to a complete
  sealed group. Correct individual fields alone are not sufficient.
- Replay all four subtree transfer cases and check hidden descendants at the
  call boundary. Closed programs may return the two roots in a different
  order. V4 still requires parameter order on every path.
- Restored compatibility with Rust 1.88. Updated HIR to v71, VIR to v75,
  public summaries to V4 and resource summaries to v264. Providers must be
  reissued. The runtime ABI is unchanged.

- Added optional `verifier::proof` APIs for checking typed derivations,
  physical resource transfers, single-use claims and inductive lemmas against
  verified programs. Added examples of claim transfer and repeated segment
  concatenation. These checks do not issue module authorizations.

- Added loop induction for a restricted pool of dynamically allocated nodes
  and checks for replacing several disjoint list ranges in one edit.
- Added symbolic set, sequence, map and tree proofs, with examples of AVL
  repair, bucket migration, LRU ordering and single-threaded reference counting.
- Added `CompilerSession::verify_provider_protocol` for selected scalar
  guarantees. Direct callers use checked resource flows, and linking rechecks
  the implementation, call cases and supported resource transfers.
- Added `check-stage9rii-matrix` and a stable channel deinterleaving example.

- Added optional resource conservation checks for finite package operations,
  subtree transfers and objects with multiple link groups. Added examples that
  distinguish verified memory access from stronger data structure properties.

- Extended list and tree owner transfer inference to track the original loads
  through named comparisons, reordered guards and unrelated literal bindings.
- Added optional Rust checks for resource steps, finite owner sets, ticket
  access, list ranges, strong graph links and multiple link groups per object.
  Added an experimental predicate restoration pass that rechecks its candidate.
- Added public protocol replay for direct applications and a
  `check-stage9r-matrix` selection, including an unequal-range queue exchange.
- Updated resource summaries to v211. HIR V68, VIR V73, runtime dump v29 and
  relation kernel v174 are unchanged.

- Extended independent caller verification to pool tickets, buddy blocks and
  whole mutable pages. Provider checks now distinguish initialized return
  storage from the original mutable loan on every normal return.
- Inferred paired owner transfers for a guarded subtree move. Kept explicit
  transfers for protocols where the compiler cannot determine both roles.
- Added optional Rust API checks for first interior match, order-preserving
  removal and reinsertion after the root. These checks neither authorize calls
  nor change memory safety results.
- Added `check-intrusive-matrix`, `check-stage9-matrix`, verification cost and
  replay regressions, and executable C, Rust and Nera comparisons.
- Updated HIR to V68. VIR V73, runtime dump v29, resource summaries v210 and
  relation kernel v174 are unchanged.

- Added position-based ownership for recursive predicates with multiple
  children. The verifier checks each child independently, including empty
  positions, non-owning parent links and the original subtree permissions.
- Added inferred owner transfers for supported list and tree operations.
  Opaque list clients can match `take::Miss` and `take::Hit` directly.
- Added parent-linked tree examples with single-root delivery, read-only
  traversal, early returns and recursive destruction. Separate public operations
  can return two newly constructed trees or transfer a branch between two
  existing trees and return both original roots.
- Updated HIR to V67, VIR to V73, the runtime dump to v29, resource summaries
  to v210 and the relation kernel to v174.
- Retained regression cases for the original single-slot limit and comparisons
  between explicit transfers in source and transfers executed at runtime.

- Added independent caller verification for opaque lists, including splitting
  and merging finite owner groups, traversing linked segments and destroying
  a whole segment from one root.
- Added conditional removal by key and reinsertion of the original member
  into the same or another list. On a miss, the caller can pass the intact
  list directly to a read-only traversal.
- Updated HIR to V66, VIR to V72 and resource summaries to v201. The runtime
  dump remains v28 and the relation kernel remains v173.

- Added examples of lists held across calls, invalidated membership tokens,
  and temporary edits that must restore every borrowed link.
- Added verification of recursive removal from a sealed segment and reinsertion
  into the same or another list. The verifier checks the original owner, the
  new membership and cleanup of both lists in a closed program.
- Updated resource summaries to v194. HIR V65, VIR V71, runtime dump v28
  and relation kernel v173 are unchanged.

- Added checked read-only traversal, single-node consumption and successor
  returns for linked segments. A separate consuming loop verifies destruction
  of an arbitrary finite segment from one owner and attached child permissions.
- Added restricted `attach_owner` and `detach_owner` forms. The interpreter
  tracks the original permission tokens; native code erases permission operations
  but retains field loads, control flow and deallocation.
- Updated HIR to V65, VIR to V71, the runtime dump to v28 and resource
  summaries to v188. The relation kernel remains v173.

- Added dynamic window, block, matrix and scatter/gather examples, plus
  `pool::swap` for exchanging two distinct live payloads.
- Summary profile v182 and relation kernel v173 preserve pairwise index
  facts across repeated SSA arguments and retain exact refinements of
  unchanged memory observations in postconditions.

- Added a raw cyclic graph with verified traversal, edge replacement and
  cleanup, plus a separate example of stale handles after pool slot reuse.
- Summary profile v181 supports exact singleton packages across loop edges
  and checked replacement of one address observation with a fresh instance.

- Added intrusive queue examples for head, middle and tail removal, live node
  transfer between lists, and checking a borrowed successor's back link.
- Added independent verification for restricted word-only calls with no
  external memory effects. Summary profile v180 keeps pointer comparisons
  out of integer guards while retaining all return worlds.

- Added a two-level buddy allocator with checks for splitting, coalescing,
  generation exhaustion, alignment and separation from heap metadata.
- Fixed joins when one call returns different slices of the same array.
  Summary profile v179 keeps the loan site separate from the permissions
  for each returned slice.

- Added a two-slot object pool with generation checks, partial initialization
  and free-list verification across all legal shapes for this capacity.
- Distinguished caller-provided indirect result buffers from input parameters
  and fresh allocations in verified module effects.

- Added a bump arena that grows once from four to eight slots. Tests cover
  disjoint reservations, exhaustion, retry, expired views, and native cleanup.
- Extended independent verification to calls that consume one sealed owner
  and return a fresh owner of another opaque type, including direct forwarding.

- Fixed resource summary reuse across distinct generic instances whose
  arguments disappear from runtime instructions. Summary profile v178 binds
  normalized type and constant arguments to their generated functions.
- Fixed location lookup for predicate actions that share a runtime instruction
  or have no separate occurrence. `verify --explain` can now show recorded
  bounds for an unknown assertion without changing the verification result.
- Added `cargo run -p xtask -- check-stage8-matrix` to run named regressions
  for contracts, ownership, module verification, diagnostics and replay.

- Extended `verify --explain` with typed failure reasons, fact and loan traces,
  static bounds conflicts, and explicitly unchecked suggestions. Independent
  caller diagnostics use public interfaces and caller locations only.
- Added Rust APIs for measuring source annotations, retained checks, and
  actual verification work separately. Reporting does not rerun verification.
- Reduced repeated analysis for some automatically inferred loop invariants.
  Explicit, local-prefix, and inferred proofs of the same buffer initialization
  preserve the interpreter result and native cleanup.

- Added public V2 module descriptions and in-process provider and caller
  verification for sealed resource interfaces. A description alone cannot
  authorize an import.
- Added caller proof reuse checks and dependency replay against the actual
  implementations before admitting a closed application for execution.
- Checked two arena implementations across two capacities and five entries,
  including native allocation and release order. Summary v177 introduced
  entry-context binding; HIR V64, VIR V70 and the erased runtime format v27
  are unchanged.

- Added checked local insertion and removal in doubly linked segments and
  acyclic forwarding of unchanged sealed owners.
- Verified the three-module relinking example using per-call raw link checks
  and actual owner transfers. These checks do not authorize summary imports.
- Fixed loan checks when moving owners, including owners inside aggregates.
  V1 interface projection now rejects opaque types instead of exposing fields.
- Updated the resource summary profile to v176. HIR V64, VIR V70 and the
  erased runtime format v27 are unchanged.

- Made resource transitions atomic and added specific failure reasons for
  predicate actions, calls, and aggregate payload checks.
- Corrected the capability manifest to match HIR V64 and VIR V70. Separated
  public interface shape, implementation identity, and local verification
  evidence. No new proof import mechanism or runtime ABI change.
- Reduced repeated summary audit formatting while retaining exact evidence
  checks. Added local and multi-module node relinking regression cases.

- Added checked module-private `lemma` declarations, bounded candidate matching,
  and proof replay for segment concatenation and witnessed splitting.
- Added two-segment preconditions for unchanged-owner calls, call audit witnesses,
  and scalar helper checks on loop entry and back edges.
- Updated HIR to V64, VIR to V70, and resource summaries to v171. The erased
  runtime format remains v27.

- Added bounded linear inductive predicates, single-step fold/unfold, historical
  field bindings, and independent definition/action/interface validation.
- Added sealed owner and mutable-borrow leaf-call interfaces, closed-package
  branches, and stable opaque-package loops with explicit invariants.
- Added resource-authorized raw-address borrows and nested child access with
  checked restoration. Fixed interior borrow ranges and preserved sanitized
  pointer facts across raw-field storage without creating permissions.
- Updated regression cases and public documentation; resource summary profile
  advanced to v164. General list algorithms remain unsupported.

- Added typed raw-pointer links and null values, node storage and call support.
- Added finite, nonrecursive resource predicates with typed logical parameters,
  scoped existential witnesses, and opaque module representations.
- Added aggregate reference-field transfers, checked resource handoffs, and
  lifecycle cleanup across calls, branches, and loops.
- Added a three-module opaque arena example and regression coverage for static
  verification, interpreter execution, and native allocation/release behavior.

- Changed `assert` to evaluate ordinary boolean expressions at runtime. A false
  condition reports an interpreter error or aborts a native executable.
- Removed the source-level static assertion entrypoint without adding a `prove`
  statement. Contracts, loop invariants, and internal Spec verification remain.
- Updated assertion tests, examples, and the public language reference.

## 0.0.1

- Added an experimental systems-language frontend with structs, enums, arrays,
  slices, control flow, modules, and bounded type/const generics.
- Added ownership, implicit borrow relationships, reborrowing, raw addresses,
  allocation, explicit release, partial initialization, and partial moves.
- Added fail-closed, path-sensitive memory-safety verification across functions,
  loops, branches, and recursive call groups.
- Added source-oriented diagnostics and deterministic verification reports.
- Added an interpreter and direct x86_64 Linux assembly, object, and executable
  output through system tools.
- Added deterministic regression and fuzz test suites.

This release does not provide a formally proved compiler or verified native
artifacts.

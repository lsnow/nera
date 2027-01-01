# Nera Language Reference

Version: 0.0.1 preview

Status: experimental, implementation-defined where noted

This document describes the source language accepted by Nera 0.0.1. It is a
user-facing reference, not a compiler architecture document. Features that are
reserved for future versions are identified explicitly.

## 1. Language model

Nera is a systems programming language with explicit control over allocation,
ownership, borrowing, and raw addresses. A program can be parsed and executed
without being accepted as memory-safe. Static verification is a separate,
fail-closed operation.

The following commands have distinct meanings:

- `nera frontend` checks syntax, names, types, and supported source features.
- `nera verify` attempts to prove every generated memory-safety condition and
  supported contracts and loop invariants.
- `nera run` executes the program with the interpreter and reports it as
  unverified.
- `nera build` emits assembly, an object file, or an executable and reports the
  artifact as unverified.

A `Checked` verification result means that all obligations were proven under
the reported capability profile and trust boundary. It is not a proof of the
compiler or native backend.

## 2. Source files

Source files use UTF-8. The current parser accepts ASCII identifiers. Identifiers
are case-sensitive and have this form:

```text
identifier = (ASCII letter | "_") (ASCII letter | digit | "_")* ;
```

The single underscore `_` is a wildcard or discard token, not an identifier.

A source file may declare one module, followed by imports and items:

```nera
module app;

use math::sum;

pub fn main() -> u64 {
    return sum(20, 22);
}
```

The module declaration is optional for a single-file program. In a multi-file
program, files are supplied explicitly with `--module NAME=PATH`. Imports name
one item; wildcard and grouped imports are not supported.

Only functions, structs, and enums are source items in this preview. Prefix an
item with `pub` to make it available to another supplied module.

## 3. Whitespace and comments

Spaces, tabs, LF, and CRLF separate tokens but do not end statements or define
blocks. Blocks always use braces, and simple statements always end with a
semicolon.

```nera
// line comment

/* block comment */

/* block comments may be
   /* nested */
*/
```

An unterminated block comment is an error.

## 4. Names and reserved words

The following words are reserved and cannot be used as identifiers:

```text
as assert break const continue decreases else enum ensures exists extern false
fn for forall ghost if in invariant let match module move mut null proof ptr pub
raw reads region requires result return self spawn static struct theorem true
trusted type use where while writes
```

Some reserved words do not yet have an accepted source construct. Reserving them
prevents future language additions from changing tokenization.

## 5. Literals

The accepted value literals are unsigned integer literals and booleans:

```nera
0
42
1_000
0xff
0o755
0b1010
42u64
4usize
true
false
```

Digit separators must occur between digits. Decimal literals other than zero do
not begin with `0`.

The lexer recognizes floating-point, character, byte, and string literal forms,
but they are not accepted as program expressions in version 0.0.1.

## 6. Types

### 6.1 Scalar and unit types

The accepted scalar source types are:

```text
u64
usize
bool
```

The unit type is written `()`.

### 6.2 Tuples, arrays, and slices

```nera
(u64, bool)      // tuple
(u64,)           // one-element tuple
[u64; 4]         // fixed-size array
[u64]            // slice type; used behind a reference
```

Array lengths are unsuffixed constants or checked additions of constant
parameters and literals.

### 6.3 References

```nera
&u64
&mut u64
&[u64]
&mut [u64]
```

`&T` is a shared reference and `&mut T` is an exclusive reference. Named
lifetime parameters are intentionally absent from ordinary Nera source. The
compiler infers which input borrow or local storage a reference depends on.

### 6.4 Owning and raw pointers

```nera
Own<u64>
ptr<u64>
```

`Own<u64>` carries ownership of an allocation and is move-only. `ptr<u64>` is a
non-owning raw pointer. Supported bounded aggregate pointees are also available,
including `Own<Node>` and `ptr<Node>`. Raw links may form recursive type graphs
without recursively embedding the pointee layout. Recursive by-value layouts
remain unsupported.

### 6.5 Named and generic types

A struct or enum name introduces a nominal type. Type and const arguments use
angle brackets:

```nera
Buffer<u64, 4>
```

## 7. Structs and enums

Struct fields are comma-terminated:

```nera
struct Pair {
    left: u64,
    right: u64,
}

fn make_pair() -> Pair {
    return Pair { left: 20, right: 22 };
}
```

Enums support unit, tuple, and named-field variants:

```nera
enum Message {
    Empty,
    Number(u64),
    Pair { left: u64, right: u64, },
}
```

Generic declarations may bind types and `usize` constants:

```nera
struct Buffer<T, const N: usize> {
    values: [T; N],
}
```

Trait bounds, default arguments, and named lifetime binders are not supported.

## 8. Functions

Functions use `fn`, typed parameters, an optional return type, and a braced
body:

```nera
fn add(left: u64, right: u64) -> u64 {
    return left + right;
}

fn do_nothing() {
    return;
}
```

Generic functions use type and const parameters:

```nera
fn repeat<T, const N: usize>(value: T) -> [T; N] {
    return [value; N];
}
```

Version 0.0.1 checks concrete generic instances reachable from the selected
entry point. It does not claim validity for every possible substitution.

Calls are direct and may include explicit generic arguments:

```nera
let pair = add(20, 22);
let values = repeat<u64, 4>(7);
```

Methods, closures, function pointers, overloads, and traits are not supported.

## 9. Bindings and assignment

Immutable and mutable locals are declared with `let`:

```nera
let answer = 42;
let mut count: u64 = 0;
count = count + 1;
```

An uninitialized local must be mutable and must have an explicit type:

```nera
let mut pending: u64;
pending = 42;
return pending;
```

Reading `pending` before the assignment is rejected by verification. Structs,
tuples, arrays, and enums may be initialized or moved by component when the
remaining component state is unambiguous.

Assignments target places such as locals, fields, tuple positions, indexed
elements, and dereferenced pointers:

```nera
pair.left = 20;
values[1] = 22;
*pointer = 42;
```

## 10. Expressions

Version 0.0.1 accepts the following expression families:

- integer and boolean literals;
- local names and place expressions;
- tuple, array, struct, and enum construction;
- direct calls and explicit generic calls;
- dereference with `*name`;
- shared, mutable, and raw address expressions;
- addition;
- one comparison using `==`, `!=`, `<`, `<=`, `>`, or `>=`.

Examples:

```nera
let tuple = (20, true);
let values = [10, 20, 30, 40];
let repeated = [7; 4];
let total = values[0] + values[1];
let in_range = index < 4;
```

Comparisons do not chain. Subtraction, multiplication, division, logical
operators, casts, and general unary operators are reserved but not accepted as
source expressions in this preview.

## 11. Places and projections

A place denotes storage rather than merely a computed value:

```text
name
place.field
place.0
place[index]
place[start..end]
*name
```

Field and tuple projections select a fixed component. Index and range
projections use a runtime value. Slice ranges are half-open: `start..end`
contains `start` and excludes `end`.

Every index or range access must be proven inside the storage from which it was
derived. Empty one-past-the-end slices are allowed; one-past-the-end element
access is not.

## 12. Borrowing

Create shared and exclusive references with `&` and `&mut`:

```nera
let shared = &value;
let exclusive = &mut value;
let field = &pair.left;
let middle = &values[1..3];
```

Shared borrows may coexist when they refer to compatible storage. An exclusive
borrow prevents conflicting access for as long as that borrow remains live.
The compiler determines a borrow's last relevant use and restores access to the
parent storage afterward.

Reborrowing is expressed with the same syntax:

```nera
let first = &mut value;
let second = &mut *first;
*second = 42;
```

References returned from functions retain their dependency on input storage.
If a function may return one of several inputs, branch conditions are considered
when checking later uses.

## 13. Raw addresses

Raw address expressions do not create ordinary borrow exclusivity:

```nera
let read_address = &raw value;
let write_address = &raw mut value;
let field_address = &raw pair.left;
let pointee_address = &raw *pointer;
```

A raw address does not own storage and does not keep an allocation alive. Static
verification still tracks the address origin, allocation identity, bounds, and
access permissions. Converting an address into permission to access unrelated
or expired storage is rejected.

Typed null values use `null<T>()`, for example `null<Node>()`. They construct
raw pointers only, never references or owners. Raw pointers can be stored in
supported aggregate fields and passed to or returned from functions; copying an
address does not copy resource authority. Equality compares addresses but grants
no permission. A node's fields are initialized and modified through its owner or
an authorized reference. Dropping a node does not free its raw-linked neighbors.
See [`raw-node.nera`](../spec/cases/verify/raw-node.nera).

Checked `&*address` and `&mut *address` are supported for a named raw pointer
when there is a unique in-scope owner candidate with the same pointee type and
actual resource authority. Type matching alone does not authorize access.
Same-allocation borrows check the actual pointer offset, bounds, initialization,
alignment, and conflicting loans; a broad static range does not enlarge the
owner's permission. Exact known raw addresses stored in fields retain established
type, alignment, and nonsymbolic pointer-domain facts, but never permissions.
Null and known live interior addresses can be distinguished; unknown, dangling,
and one-past addresses remain conservative.

Cross-allocation child borrows additionally require responsibility derived from
an opened inductive package, a proven nonempty guard, and valid ancestor
openings and loans. Mutable child access requires a complete field snapshot and
restoration before returning the child. Missing or ambiguous carriers, arbitrary
raw dereferences, projected raw borrows, and escaping references remain rejected.
See [inductive resources](#174-linear-inductive-resource-predicates).

## 14. Allocation and release

The preview provides built-in allocation for scalar and supported bounded
aggregate layouts:

```nera
let pointer = alloc<u64>(1);
*pointer = 42;
let value = *pointer;
free(pointer);
```

`alloc<u64>(N)` creates a fresh owning pointer. The count is currently an
integer literal. For example, `alloc<Node>(1)` allocates an uninitialized node.
Newly allocated elements are uninitialized. `free(pointer)`
consumes an owning pointer; freeing it twice or using it afterward is rejected.

Owning values that remain live at the end of their scope are dropped. Moving an
owner transfers that responsibility to the destination or callee.

A supported single-object aggregate may contain `Own<Node>` fields. Their
pointees are restricted to `u64` or finite structs, tuples, and fixed arrays of
unit, Boolean, `u64`, `usize`, and raw-pointer leaves; nested owners, references,
and tagged payloads in those pointees remain unsupported. Field transfers move
actual ownership, and partial initialization preserves cleanup responsibility.
See [`own-node-carrier.nera`](../spec/cases/verify/own-node-carrier.nera).

## 15. Control flow

### 15.1 Conditional statements

```nera
if condition {
    then_call();
} else if other {
    other_call();
} else {
    fallback();
}
```

Conditions have type `bool`. Each reachable branch is checked with the facts
established by its condition.

### 15.2 While loops

```nera
while index < end {
    index = index + 1;
}
```

Loop checking must reach a stable safe state within the configured analysis
limits. If it cannot, verification fails with an unknown or unsupported result.
Explicit invariants and checked automatic candidates can provide an inductive
summary instead of relying only on repeated loop analysis (see 15.6).

### 15.3 Range loops

```nera
for index in 0..4 {
    sum = sum + values[index];
}
```

Only half-open numeric ranges are supported. General iterator loops and
inclusive ranges are not supported.

### 15.4 Break and continue

`break;` and `continue;` are valid only inside `while` and `for` loops.

### 15.5 Match

`match` is a statement whose arms contain blocks and end with commas:

```nera
match message {
    Message::Empty => { return 0; },
    Message::Number(value) => { return value; },
    _ => { return 1; },
}
```

Patterns may be wildcards, bindings, integer or boolean literals, and enum
variants with tuple or named payloads. Match guards use `if` before `=>`.
Tuple and array destructuring patterns are not supported.

### 15.6 Loop invariants

Place zero or more `invariant` clauses at the beginning of a `while` or `for`
body, before executable statements:

```nera
let mut i = 0usize;
while i < n {
    invariant i <= n;
    i = i + 1usize;
}
```

The entry state must establish every explicit clause. Every path that repeats
the loop, including `continue`, must preserve the clauses and the actual
ownership, borrow, and initialization state. A `break` or `return` is checked
using its own outgoing state, not an assumed normal loop exit. Nested loops
must satisfy the same checks. Range-loop bounds are evaluated once; supported
immutable bound values can be used in invariants without reevaluating them.

The current profile supports scalar comparisons and conjunctions, plus separate
resource clauses such as `alive(p.region)`, `initialized(p, begin..end)`,
`readable(p, begin..end)`, and `writable(p, begin..end)`. Resource clauses observe
existing authority; they do not create permissions. For supported raw array
storage, a clause such as `initialized(p, 0usize..i)` describes the initialized
prefix while the remaining storage may still be uninitialized. Each iteration
must perform the required writes before extending that prefix.

For common counting and prefix-initialization loops, the verifier tries a
bounded set of automatic candidates. Each candidate must pass the same entry
and preservation checks as an explicit clause. Failed candidates are discarded;
ordinary analysis still has to prove safety. Explicit clauses are never silently
discarded. This does not guarantee inference for arbitrary safe loops.

When widening first loses precision, the verifier can pause ordinary analysis
and try induction from the original entry. An unsuccessful search resumes the
saved analysis without resetting its budget. This changes scheduling, not the
proof obligations or the runtime behavior of a loop.

The verifier can retain separate ownership states across loop iterations and
use a bounded set of comparison constants to preserve relevant numeric facts.
This supports some nested loops with conditional release. Before accepting a
loop, it rechecks the final inferred states against the actual entry, repeating
paths, and exits. Missing coverage or exhausted audit budgets prevent success.

Conditional resource invariants use a pure Boolean expression followed by
`||` and one supported resource observation:

```nera
let p = alloc<u64>(1);
let mut i = 0;
while i < 3 {
    invariant i != 0 || alive(p.region);
    if i == 0 { free(p); }
    i = i + 1;
}
```

This clause requires p to be alive whenever i is zero. Supported observations
are `alive`, `initialized`, `readable`, and `writable`, using the forms above.
The Boolean expression may use loop-head scalar values, literals, comparisons,
and `!`, `&&`, and `||`. These conditional clauses are currently loop-only.

When a loop contains a conditional resource clause, all its invariants are
checked against the actual inferred entry and repeating-path states. Clauses
do not restore consumed permissions or create initialized storage. An
undetermined condition remains unproved. Unconditional stable-resource
invariants retain the existing induction support described above.

Calls compose with checked contracts and actual memory effects, but effectful
calls can lose content precision. New allocations across iterations, evolving
borrow ranges, arbitrary dynamic ranges, heap snapshots, `old` in loop clauses,
general resource disjunctions, and quantified invariants remain outside the
supported induction profile or may remain unproved. Combining conditional
ownership changes with prefix-initialization induction is also limited.
Unsupported reasoning and exhausted budgets do not count as successful
verification.

Invariants are static only and are erased by `run` and `build`. They do not
prove termination or the correctness of the compiler or generated executable.

## 16. Moves, copies, and initialization

Scalar integers, booleans, shared references, and aggregates containing only
copyable fields can be copied. Owning pointers, mutable references, and
aggregates containing them are move-only.

After a move, the source cannot be read, freed, or moved again until its missing
component is initialized again where that operation is supported.

The verifier tracks initialization separately for fields and fixed aggregate
elements. Reading an uninitialized or moved component is rejected even if other
components are initialized.

## 17. Verification behavior

Verification covers memory safety, supported contracts, loop invariants, and
finite and bounded inductive resource predicates. It is not an unrestricted functional-correctness
prover. The current memory checks include:

- allocation liveness and single ownership;
- use-after-free and double-free prevention;
- initialized reads and valid stores;
- shared and exclusive borrow compatibility;
- reference escape and returned-reference dependencies;
- pointer origin and allocation identity;
- field, element, slice, and strided-range bounds;
- non-overlap where simultaneous mutable access requires it;
- consistency of resource state at control-flow joins and loops;
- memory effects that cross function calls, including recursive call groups
  within configured limits.

The verifier has three logical outcomes for an individual condition: proven,
refuted, or unknown. Only proven conditions contribute to a successful
`Checked` result. Unsupported source constructs and exceeded budgets fail
closed.

The language does not require explicit contracts for ordinary safe code in this
release. Runtime assertions, bounded function contracts, and resource predicates
are described below. Proof blocks remain reserved and unsupported.

#### Reading verification evidence

`verify --explain` reports the stage and reason separately from the status of
an individual check. An analysis that stops before producing a report has no
final obligation count. `Unknown` does not by itself mean the caller needs a
stronger precondition. A static bounds conflict uses intervals from the failed
check; it does not establish that an execution reaches that instruction.

Fact traces describe recorded states, not a single execution path. Losing a
fact at a merge is different from moving or releasing a resource. A loan of the
same allocation can cover a disjoint range. Related query failures, candidate
sources, and truncated traces do not establish a unique cause.

For an unknown assertion immediately following the comparison that defines its
condition, `VerificationPreview::assertion_bounds` can show both difference
bounds recorded in one state before the comparison. The comparison may not
have used those facts. This observation neither runs the solver nor changes the
verdict. Predicate actions retain their own identities and source origins even
when several actions have the same runtime location.

Suggestions are unchecked. The Rust API can compare an unproved single-file
preview with a separately checked revision using
`VerificationPreview::checked_invariant_insertion`. It recognizes one explicit
loop invariant inserted in the failing function, with matching file identity
and configuration, unchanged surrounding source, and no trust entries. It
neither edits the program nor changes the original verdict.

`SourceAnalysis::source_costs()` counts written annotations before generic
expansion. `VerificationPreview::verification_costs()` describes the retained
report by source. Use `nera::verification::costs::measure` around the operation
to include work from discarded attempts on the current thread. Do not add
historical checks or candidate attempts to the final obligation count. Timing
is not part of verification evidence.

### 17.1 Runtime assertions

```nera
fn main() -> u64 {
    let mut value = 1;
    assert value == 1;
    value = 2;
    assert value < 4;
    let p = alloc<u64>(1);
    *p = value;
    assert *p == 2;
    free(p);
    return value;
}
```

`assert expression;` evaluates an ordinary `bool` expression once at that
statement. A false condition reports `CheckFailed` with the statement's source
location in the interpreter; a native executable calls `abort`. Both `run` and
`build` retain these checks, including in unverified programs.

The expression follows the normal runtime rules: calls returning `bool`, scalar
comparisons, and memory reads are supported. Reads, calls, and borrows participate
in normal memory-safety analysis and borrow lifetime planning. Runtime `!`, `&&`,
and `||` are not yet supported; use separate assertions or explicit control flow.

The verifier retains the underlying runtime `Check` instruction's `CheckTrue`
obligation. A condition that is false or cannot be proved prevents a `Checked`
result. On the successful continuation, the verifier may use the condition as
true. This does not remove the runtime check from `run` or `build`.

The former source-level static assertion entrypoint is removed, with no `prove`
statement or keyword. `alive` and `initialized` are logical resource queries, not
runtime assertion builtins. They remain available in their supported contract and
loop-invariant contexts. Internal Spec HIR/VIR proof representations and their
validation remain available; source `assert` no longer creates a Spec Prove.

Assertions, contracts, and supported loop invariants can occur in closed
multi-file programs and concrete generic instances. `proof`/`ghost` and source
quantifiers remain unsupported. `run` and `build` remain unverified, and the
compiler and verifier remain part of the trust boundary.

### 17.2 Function contracts and frames

Clauses appear between a function signature and its body, each ending in `;`:

```nera
fn successor(value: u64) -> u64
requires value <= 41;
ensures result == old(value) + 1;
reads ();
writes ();
{
    return value + 1;
}
```

Every caller must establish `requires` for the actual arguments. The body must
establish `ensures` at every reachable normal return before callers may rely
on it. Repeated clauses are conjunctive. An entry function cannot assume an
arbitrary precondition without a caller. Allocation failure does not establish
a normal-return guarantee.

Pure clauses support `bool`, `u64`, and 64-bit `usize`. Parameter names in a
postcondition denote entry values; `result` denotes the returned value and
`old(parameter)` explicitly denotes its entry value. Parameters are immutable;
use a local variable for updates. Importing preconditions is limited to
supported boolean conditions and conjunctions of parameter/constant comparisons.
General disjunctive preconditions are not supported.

Bounded scalar memory observations include supported dereferences, fields and
indices, with `old` referring to the entry observation. `len` observes slice
length. These observations require real access authority and tracked contents;
they are not a general logical heap or unrestricted pointer-valued snapshot.

Resource clauses use `readable(p, begin..end)` or `writable(p, begin..end)`
over half-open element ranges. They check and transfer existing resources,
never manufacture permission. Conflicting exclusive claims cannot be combined.
Return resources must agree with the actual result and inferred borrow source;
contracts cannot authorize a dangling reference or upgrade a shared borrow.

`reads` and `writes` bound observable effects independently. Supported targets
include scalar dereferences and bounded parameter-relative ranges. `reads ();`
and `writes ();` explicitly declare empty footprints. Omitting a clause instead
uses inferred effects; it is not equivalent to an empty declaration. A frame
does not itself grant permission to access or free memory. Range checks and
old observations bind to entry state, not arbitrary post-call heap identities.

Recursive functions may use checked contracts within the bounded recursive
analysis. All affected bodies and recursive calls must pass before guarantees
are published. This is not a termination proof and does not support arbitrary
input/output relations. Contracts are not standalone proof artifacts. The CLI
requires a closed source set; the session API below also supports a restricted
form of independent caller verification.

The finite predicate interface below supports an opaque arena with checked
cursor updates and returned slices. It does not support arbitrary heap-cursor
contracts. In particular, the historical `contract-arena-target.nera` explicit
contract remains unsupported; successful automatic memory verification of other
arena examples is not a proof of that contract.

Contracts are erased by `run` and `build`; runtime assertions are retained. Native artifacts
remain unverified. A `Checked` result does not formally prove the compiler.

### 17.3 Finite resource predicates and opaque modules

A `predicate` declaration packages existing resources with bounded logical facts.
The flat-body predicates in this section are finite and nonrecursive; section
17.4 describes the separate inductive profile. Resource parameters may be interleaved
with `u64`, `usize`, and `bool` logical parameters. Existential witnesses have
instance-local identities and may have defaults evaluated at the fold point:

```nera
struct Cell { value:u64, }
predicate Ready(p:ptr<Cell>,limit:usize) {
    exists used:usize = limit;
    owns(p);
    initialized(p.value,0usize..1usize);
    used <= limit;
}
```

`fold Ready(p,limit);` checks and packages the required resources and facts.
`fold Ready(p,limit) with (used = expression);` supplies an explicit witness.
`unfold Ready(p,limit) as (saved);` opens the representation and names its scoped
witness; the `as` clause is optional. Refolding or leaving the scope invalidates
opened names. `finish Ready(p,limit);` discharges an opened predicate's cleanup
responsibility after its resources have been disposed of. These operations do
not create storage or permission from a logical assertion.

Predicates can appear in `requires` and `ensures`. Calls check the actual callee
body, resource identity, logical argument substitution, and returned ownership or
borrow responsibility. A predicate cannot be duplicated to obtain a second
exclusive permission. Aggregate reference fields support bounded struct, tuple,
and fixed-array paths, including transfers between stored fields and ordinary
reference results. All members of a borrowed resource group must be accounted
for before the parent's responsibility is restored.

`pub opaque struct` hides representation fields from other modules. A public
predicate exposes the interface while its representation remains private;
clients call the public functions rather than unfolding private state. See the
[`arena implementation`](../spec/cases/modules/arena/arena.nera),
[`forwarding module`](../spec/cases/modules/arena/forward.nera), and
[`client`](../spec/cases/modules/arena/app.nera).

The arena initializes its slots during construction and tracks the allocated
prefix with a cursor. Live conflicting borrows prevent reset or destruction.
Normal scope cleanup, moves, overwrites, and control-flow exits preserve resource
responsibility; abort does not promise unwinding or cleanup.

The supported logical profile includes bounded typed Boolean and linear integer
reasoning, checked arithmetic, entry/current values, and scoped existential
witnesses. Analysis and expansion budgets remain enforced; exhaustion cannot
create permissions or a successful proof. Arbitrary recursive predicates,
unrestricted quantifiers, nonlinear theorem proving, user-defined destructors, and automatic
destruction of raw pointer graphs are not provided. Runtime `assert` retains its
ordinary Boolean semantics, and there is no source `prove` statement.

#### Independent verification through the Rust API

`CompilerSession::verify_provider` checks the provider and its full source
dependency closure without an application entry. Only a successful check can
issue an authorized provider view. Neither a V1 source-bound projection nor a
detached V4 public description grants import rights. Independent providers
require concrete declarations. Registered entry assumptions, even unused ones,
are not accepted for provider verification or final application linking.

`verify_caller` takes one caller source and authorized imports. The supported
profile covers direct forwarding and the sealed owner protocol used by the
arena: creation, mutable slice borrowing, restoration, consumption, and
replacement. Clients
must check the returned length before indexing. `len(result) <= count` allows
an empty result; it does not promise a successful reservation.

For a sealed replacement `Own<A> → Own<B>`, the caller must supply the
input predicate and receives the result predicate. Each opaque type is paired
with one imported unary predicate by qualified identity. In every normal return
world, the provider must release the old allocation and return a distinct live
allocation with a writable, freeable owner permission covering the entire
object. A possible release effect alone is insufficient. Direct forwarding
must repeat the input and output responsibilities on the correct binders.

In the [bump arena](../spec/cases/modules/bump/bump.nera), `grow` preserves
the cursor but invalidates views of the old region. A reservation that returns
an empty slice does not advance the cursor. This is distinct from allocation
failure, which aborts. The independent client cannot assume that a request
succeeds or that migration preserves individual element values.

For indirect aggregate returns, `EffectTarget::ResultBuffer(i)` identifies
caller-provided storage for logical result `i`. The validated ABI binds this
effect to the buffer's pointer slot, not its permission slot. The buffer is
neither a fresh allocation nor a source parameter. An effect that releases
this storage is rejected.

The [object pool](../spec/cases/modules/pool/pool.nera) returns a `Ticket`
by value. Its raw address is used only for comparison, never as access
authority. A ticket is scoped to a live pool; it does not establish identity
after destruction and address reuse. An independent application can explicitly
import this record, copy it, pass it back and compare its public scalars. It
cannot construct a raw-bearing record or extract its raw coordinate. The
receiver must be a separate live resource with the required mutable borrow.

This import profile accepts nonempty, nominally matching `Copy` records with
trivial drop and restricted fields: `bool`, `u64`, `usize`, fixed `u64` arrays
of length 1 through 64, and `ptr<u64>` coordinates. A local record may group
imported coordinates. For an indirect copy result, every normal return world
must establish complete initialization and validity of the result storage and
restore the original mutable loan. The two permissions occupy different ABI
slots. A write effect alone proves neither. Each call supplies an independent
unknown value unless the supported public protocol guarantees more.

`pool::swap` checks both tickets against the same pool before taking two
mutable element borrows. The verifier separately checks initialization,
bounds and distinct slots. The operation preserves the free-list head,
links, generation counters and initialized length.

The [dynamic region examples](../spec/cases/modules/regions/regions.nera)
use index relations and the actual layout to prove that simultaneous mutable
borrows cover disjoint half-open byte ranges. Adjacent windows are allowed.
Distinct starting indices alone do not prove that wider windows are disjoint.
For three single-element destinations, the program checks all three pairs
before writing. The examples use fixed dimensions and runtime indices, not
arbitrary-length index sets.

An independent application can pass a whole local `Page` by mutable borrow.
It must establish the imported `usize` comparisons on the actual arguments
and show that the whole record is readable. The provider must restore fully
readable storage on every normal exit. The caller conservatively forgets the
old contents, including the tag. This rule does not accept a field projection
or forward arbitrary record operations through another module.

The [buddy allocator](../spec/cases/modules/buddy/buddy.nera) uses a similar
by-value `Block` protocol. A mutable view requires a borrow of the live heap.
For a checked `ArraySlice` return, different outcomes of one call may select
different subranges of the same parent loan. The parent range bounds the loan
site; it does not grant access to the entire range. Joining two possible
slices cannot turn their enclosing interval into a writable permission.
An independent `Block` client may use the upper bound across the supported
exact-length alternatives. It must still check for an empty view before
indexing and end the view before returning the block.

The [queue example](../spec/cases/modules/intrusive/queue.nera) keeps its
inductive resources local. A separate import profile accepts a bound call
with one `u64` literal, a `u64` result, no preconditions or resource protocol,
and verified empty external effects. Each result is an independent arbitrary
word in the caller proof; the model does not assume the provider's postconditions.

`CompilerSession::verify_provider_protocol` can additionally verify one
public computation against the provider's implementation. The supported
cases are a pool loop with `u64` inputs, an indexed query with two `usize`
inputs (a fixed capacity and a query in a closed interval), and a shared
read with no arguments. All return `u64` and have no external resource
effects. A direct application must bind the result and supply literal
arguments of the right types in the verified domain. Only the proved result
is substituted in the independent caller model. The real program executes
the call. No owner, loan or reference-counting credential crosses this ABI.
These guarantees are not inferred from an ordinary provider signature or
forwarded through relays.

`VerifiedCaller::check_reuse` compares all direct dependencies. Issued
computation relations must match exactly. It accepts
exact matches and restricted changes such as relaxing an unsigned count bound,
adding pure guarantees, or narrowing visible effects. Unknown implications are
rejected. A changed implementation still needs its own provider verification.

`link_application` checks every dependency against the selected sources,
replays the proofs and verifies the actual closed program. Only that program,
not the independent proof model, is executable. `LinkedApplication::replay`
repeats verification; this is not a persistent cache or binary linker.

### 17.4 Linear inductive resource predicates

An inductive predicate uses a specification-only `if (guard) { base } else
{ step }` body. Both branches and the parentheses are required. The base owns
no node; the step owns one initialized node and a single, disjoint, strictly
smaller recursive tail:

```nera
struct Node { value:u64, next:ptr<Node>, }
predicate Chain(root:ptr<Node>,end:ptr<Node>,limit:u64) {
    if (root == end) { }
    else {
        exists next:ptr<Node> = root.next;
        owns(root);
        initialized(root,0usize..1usize);
        Chain(next,end,limit);
    }
}
```

This describes finite resources under a least-fixed-point interpretation. Raw
back-links are value relationships, not extra ownership. An empty segment grants
no access to its endpoint. Self recursion must be positive and structurally
decreasing. Segments have one recursive child. The separate branching profile
below permits several disjoint recursive children. Mutual recursion, shared
recursive ownership, nested specification branches and mixed flat/branch bodies
are rejected. The two branches share limits of 32 existential binders and 96 clauses.
Supported terms include typed raw addresses, null, direct head fields, and bounded
`u64`, `usize`, and Boolean expressions. Defaults do not establish initialization
or access permissions.

`fold` consumes the actual node and matching tail responsibility; `unfold`
restores the head and preserves the tail as a closed resource. Every action
checks guards, current fields, permissions, separation, and resource identity.
Failure leaves the ledger unchanged. `finish` discharges a local opening after
its resources have been disposed of; it does not free a linked graph.

In straight-line local actions, `unfold P(...) as (name,...)` names the selected
branch's witnesses. `fold P(...) with (binder=name)` can restore that same
package's current witness. These names cannot escape, cross calls/control flow,
or be used by runtime expressions; refold and finish invalidate them. See the
[local-action example](../spec/cases/verify/inductive-local.nera).

The executable profile accepts a no-argument `u64` entry with local actions and
calls to verified functions. Inductive declarations used only in
checked spatial lemmas need no local actions. Finite and inductive actions cannot currently be mixed. Restoring leaf
interfaces support either one owner returned as the same package or one mutable
reference whose permission is returned implicitly with a `u64` result. Extra
raw/scalar arguments are direct parameters, and predicate arguments remain
unchanged apart from replacing the owner root with `result`. Calls require a
published summary checked against the body and each exit, not merely a declared
contract. An [owner relay](../spec/cases/verify/inductive-relay.nera) may make
one call in a single block and directly return the same sealed package. It
cannot open, concatenate, borrow, or modify the package. Each relay retains
the downstream effects, including temporary writes that were restored.
Borrowed calls remain direct leaf calls; recursion is not supported here.
See [owner calls](../spec/cases/verify/inductive-call.nera),
[package moves](../spec/cases/verify/inductive-move.nera), and
[borrowed calls](../spec/cases/verify/inductive-borrow-call.nera).

A nonempty guard permits opening an opaque owner package. Supported flat node
layouts of at most 64 Boolean, `u64`, `usize`, or raw-pointer fields can retain
complete historical snapshots for temporary mutation followed by exact
restoration. Equal unknown ranges are not proof of the original value. With
complete snapshots and evaluable witness defaults, opening also exposes a
closed child responsibility anchored to that parent opening. The child can be
transferred through a temporary local node and must be returned before refold.
It cannot escape or be freed independently.

Existing child responsibility can authorize a local raw-address borrow. A shared
reference can read the child; an exclusive reference can temporarily write and,
within this profile, explicitly open and refold it. Nested access keeps all
ancestor openings and loans valid and returns descendants before ancestors.
Shared-reference unfolding and unfolding a borrowed function parameter remain
unsupported. See [child access](../spec/cases/verify/inductive-child-open.nera),
[deep borrowing](../spec/cases/verify/inductive-deep-borrow.nera), and
[field restoration](../spec/cases/verify/inductive-write-restore.nera).

Closed packages can cross branches if both paths retain the same identity,
parameters, and responsibility. Owner leaf functions also support `while` loops
with explicit invariants that preserve the same closed opaque package at entry
and on backedges. Borrowed leaf functions remain straight-line. Open-package
joins, active-loan joins, arbitrary constructor merges and dynamic construction
are outside this stable-package profile. See
[branch closure](../spec/cases/verify/inductive-branch-close.nera) and
[stable-package loops](../spec/cases/verify/inductive-loop.nera).

In a restoring interface an opaque owner cannot be directly finished or freed,
or use `as`/`with`; the function must return the original responsibility. A sealed whole-package borrow permits root
address observation only, and must end before the owner moves or unfolds.
General shared package borrows, reborrows, reference storage/returns, and arbitrary
resource interfaces remain unsupported. Complete list, tree, or graph algorithms
are not provided.

Definitions and proof actions are erased before execution. Actual checked borrows
and accesses still execute; the interpreter checks runtime liveness, ranges, and
loan conflicts, while package membership requires static verification. Runtime
execution alone is not a resource proof. The resource summary profile is v264;
providers issued under earlier profiles must be reissued. The public summary
format is V4 and the relation kernel is v174. HIR is V71, VIR is V75, and the
runtime dump is `runtime-vir-v29`.

A resource transition publishes its new state only after all required checks
succeed. A failed transition does not undo earlier program writes, refund proof
budget, or remove failed obligations. A raw address never supplies ownership.
Moving an owner into a call requires compatibility with outstanding loans,
including loans on allocations owned by fields of a moved aggregate.

In a [local doubly linked segment](../spec/cases/verify/node-relink-replace.nera),
consecutive folds can replace an opened decomposition in one basic block.
After inserting X between A and B, fold B, X, then A. After removing X, restore
A and B's links, set both links of X to null and fold B, then A. The verifier
checks membership, writes, ownership and the new links together. X is then
independently owned; its cleanup obligation cannot reopen the old tail.
A [fresh insertion](../spec/cases/verify/intrusive-transfer.nera) can consume
that obligation only with the exact live owner and a newly checked window.
An ordinary refold still requires the original parameters. The
[segment example](../spec/cases/verify/node-window.nera) rejoins and splits the
whole after each edit. Concatenation requires a checked constructor path on
the left; a sealed, opaque prefix alone does not supply one.

In the [cyclic graph](../spec/cases/modules/graph/graph.nera), each closed
package owns one node above an empty base. Neither outgoing edge owns its
target. A loop may carry such concrete packages with concrete address arguments
and witnesses if every back edge restores the same packages, permissions and
complete node allocations. This does not admit a changing chain of owners.

A top-level singleton may replace one address observation when its descent
field still points to the unchanged endpoint and the child takes the root in
place of that observation. The verifier checks the original opening, exclusive
owner and exact empty child, then validates a fresh fold against current memory.
Success retires the old instance. Address equality alone never authorizes access.

An [opened successor](../spec/cases/verify/intrusive-step.nera) can establish
that its back link equals the predecessor address while the checked loan,
parent and field snapshot remain valid. Equality does not grant access through
the raw link. One step does not establish a loop invariant for traversal.

[Read-only traversal](../spec/cases/verify/intrusive-walk.nera) advances a
cursor through the actual recursive field of the same sealed segment. Every
iteration ends the temporary borrow. Early returns preserve the original owner.

A [consuming leaf](../spec/cases/verify/intrusive-consume.nera) can instead
free the moved head. It must open the input and prove deallocation in every
normal return world. A missing postcondition or a possible free is insufficient.
The caller retains the original suffix. A [returned successor](../spec/cases/verify/intrusive-successor.nera)
is only the address loaded before release; it conveys no permission.

[Whole-segment consumption](../spec/cases/verify/intrusive-destroy.nera)
requires each nonempty child to have its own complete permission attached to
its exact parent. `attach_owner(parent,child);` moves that token into the
parent's single segment slot. It does not update the raw link. In the explicit
consuming loop, the block that recovers the token must end like this:

```nera
let rest=detach_owner(root,saved);
free(root);
return destroy(rest,end,address,last);
```

The tail call must target the same function. Lowering emits a jump to its
entry. The verifier checks the loaded successor, the detached token, the old
head's death and the complete recursive argument tuple. The next segment is
the original direct child, strictly shorter by one node. Normal returns require
an exhausted segment. A directly supplied empty segment consumes a separately
moved endpoint owner; reaching an empty suffix does not free a raw endpoint.
The caller checks each attached permission and retires the corresponding
allocations. This protocol is not available for independent summary imports.

The [double list](../spec/cases/modules/intrusive/double.nera) omits the explicit
transfers. Folds in the same block can establish which child to attach when
delivering a complete segment. A guarded recursive call on a directly loaded
successor can recover its permission before the explicit head release. The
comparison may use an immutable binding such as `let present=end!=saved;`.
Unrelated immutable integer or Boolean literal bindings may intervene; they
still execute. Inference does not skip calls, aliases or borrows. The verifier still
checks the actual owner, field, permission and recursive arguments. A fold by
itself does not move a permission. A call that consumes only the head does not
receive the whole suffix. The compiler never infers `free` from these rules.

A [local recovery](../spec/cases/verify/intrusive-recover.nera) can instead
retain the parent. Reading its recursive link and recovering the direct child's
actual permission are separate checks. The recovered child remains reserved
by the sealed segment until the corresponding `unfold`. A [borrowed window](../spec/cases/verify/intrusive-window.nera)
does not transfer ownership. Each view must restore its own original contents,
even if a write changed the link used to reach the next node.

[Recursive extraction](../spec/cases/verify/intrusive-reinsert.nera) takes one
root owner and a target address. It checks a nonempty, null-terminated segment
with both link directions, all child permissions attached, an empty final slot
and no outstanding loans. The endpoints are never removed. Each recursive call
moves only the direct child's permission and preserves the target. The
predicate's recursive application determines that child and all its arguments.
A declared last-node parameter must remain unchanged even when the search
has not reached the end. A nonempty suffix alone is not evidence of what
follows its head. The caller must distinguish two results by comparing the returned address with the saved
root address:

- A miss returns the original root with the segment intact.
- A hit returns the original member with both links cleared. Its permission
  slot carries the shortened list's root, not a raw link. The caller must
  recover that root with `detach_owner` before using the two owners separately.

Neither branch may perform predicate actions before its first required move
or recovery. Other sealed segments retained by the caller must survive this
transition with their permissions and instance identities intact. The removed
member must be freed or reinserted. Reinsertion checks the four link updates,
the same allocation and permission, and a fresh construction through both
neighbors to the original suffix. A saved address or previous membership is
not sufficient. Recursive search is checked by descent on the segment, but
insertion still requires a concrete local window. These rules apply only in a
closed program and do not authorize independent imports.

A separate [opaque list protocol](../examples/README.md#opaque-lists-across-modules)
supports independent caller verification. A finite package can carry several
owners as a unit or split into two independently movable components. A recursive
segment instead carries a root and its attached descendants. A read-only walk
returns the original segment on both early exit and completion. The two typed
null arguments denote the end and the predecessor of the root, not the tail.

[Removal by key](../spec/cases/modules/intrusive/search.nera) selects the first
interior node with a matching `u64` field. An application entry can directly match an
imported conditional operation, as in the [found client](../spec/cases/modules/intrusive/found.nera).
Both unguarded arms are required: `take::Miss(intact)` binds the original list;
`take::Hit(rest,item)` binds the shortened list and the detached member. Bindings
must be fresh and distinct. This is not a general enum or a way to create owners.

The verifier distinguishes five implementation paths: no successor, a final
successor, a local hit, a recursive miss and a recursive hit. Recursion must
pass the original selector to the direct child segment and retain the parent.
When a node has several initialized words, the controlling comparison, not
load order, identifies the selected field. A provider may compute
`let found=item.key==key;` before testing whether `item.next` is null. The
read still requires permission and initialization. If this is the last node,
the provider must restore the list without using `found` to select that node.
Several comparisons may be computed, but only one may control selection.
An unused ordering comparison does not change an equality search.

The verifier checks each observed link against the recursive predicate's
step or base case. An unread successor is not evidence of a null link. Each
applicable question needs both answers, and each path must discharge all
its obligations. For example, if the child passed to recursion already has
a known successor, the single-node case cannot apply. Every remaining child
result must match exactly one parent continuation. The verifier replays
recursive removal from the original entry and checks the recorded states
before publication, issuance and linking. Exit names do not establish coverage.

After recursion the provider may reread the retained root's unchanged `next`.
That address does not restore the child permission. On a miss the returned
owner is the child. On a hit the provider must first recover the shortened
child segment from the returned member with `detach_owner`. Only while
holding that child may the provider read its preserved `prev` link. The
predecessor address does not confer ownership of the parent. The verifier
identifies the original nodes from the actual call arguments, observed links
and attached permissions, not fixed node numbers. On a hit, the old name for
the hidden suffix cannot be reused to access it. The returned member is an
existing node, not a fresh allocation.

A call may have several incoming states. Within one state, the verifier can
split an uncertain word selector into disjoint intervals that cover its entire
range. Every comparison used to select a member must be decidable in its
interval. An unknown answer is not a miss. Separate intervals can produce
identical misses or different members through the same provider exit. Each
result must be checked before merging states. This analysis does not execute
the call more than once. A word returned by a segment destructor must match
its actual return value on each path; it is not evidence of deallocation.

A closed implementation can also select the first interior node satisfying
`<`, `<=`, `>` or `>=` on unsigned words. That does not prove sorting or
uniqueness. Neither V4 `SegmentExtracted` issuance nor the optional first-equal
sequence check accepts this policy, even if a particular call picks the same
node. Address selection is limited to equality.

Lowering evaluates the call once, compares its result with the saved root and
recovers the remaining list on a hit. The explicit form uses `detach_owner`
for that recovery. The explicit form may move the intact owner through
consecutive immutable `let` bindings before taking its address, or on a hit
before detaching the saved root. Each move consumes the old binding. Moving
between the address read and the branch is not supported. Independent
verification checks both arms without consulting private keys. A miss can
go directly to a matching walk or destroy operation.

Until unpacking, each executed branch or jump must pass the current result
permission exactly once, even through a block with no instructions. Other
live permissions must also be preserved. Equal addresses or identical values
at the destination do not justify changing the source binding. The first
root move on a miss, or the first root detach on a hit, rebuilds the closed
list from the records withdrawn at the call. The predicted state is used only
for comparison. A hit also produces a single-use receipt for the member.
For example, if the input is `A · X · B` and the selected node is `X`, the
caller receives `A · B` and the separate owner of `X`. The verifier checks
both the order of the remaining nodes and the separation of `X`. A hidden
node cannot have a second usable permission. Forwarding an intact result
does not release the reserved root.

Across a control-flow edge, a required binding must have exactly one destination
among the actual block arguments. An ordinary scalar can be passed more than
once. Passing a sealed permission twice does not let either destination reopen
the package. A spent permission left by an earlier move cannot stand in for
the current binding, even if their abstract values are identical.

For example, while the caller handles `take(left,key)`, a separate closed
`right` list keeps both its root pointer binding and its reserved permission.
Neither may be dropped or duplicated on the way to the next block. The hidden
nodes remain attached and cannot be used independently. Copying an address
does not copy the permission.

The detached member must be freed or passed to matching insertion before an
unrelated call. A key is neither a membership token nor a guarantee of uniqueness.

[Insertion](../spec/cases/modules/intrusive/relocate.nera) accepts two `Own<T>`
arguments with different roles: a complete nonempty destination and the current
detached member. It returns the destination root with that member immediately
after it, preserving the original suffix. If the destination had only one node,
the inserted node becomes the tail. No node is allocated or freed. Linking
checks the actual permissions and the new membership, not just the node address
or the public type. The provider's private predicate and layout stay hidden.

The two insertion paths may share the final attach and return. Each path must
prove its own permission chain and link writes. Issuance and linking replay
both paths from the provider's entry, checking each intermediate state. The
call must consume the detached member's permission and receipt exactly once. The verifier recovers the
insertion position from the returned owner and attached permissions, then
checks that removing the inserted member from the result would restore the
original sequence of owners and permissions. The current proof exposes only
the root and the start of its suffix. It cannot insert deeper into that suffix.
A changed predecessor or child construction requires a new construction
identity; unaffected descendants retain theirs. This does not allocate nodes.

`CompilerSession::verify_provider_sequence` optionally checks a verified
implementation in its original provider session. `SequenceSpec::first_internal`
selects the first matching interior node, excluding both endpoints. A miss
preserves the sequence; a hit removes that exact node and preserves the order
of the others. `SequenceSpec::after_root` checks insertion immediately after
the destination root. The checker derives the input sequence from the links
actually read, any separate input member, the selection decision and the
recursive result. It checks the output against the returned owner and current
links, not against an order inferred from exit names. A mismatch or exhausted logic budget
leaves the safety result unchanged. A `SequenceReport` grants no call rights.

A [branching predicate](../spec/cases/verify/intrusive-compose.nera) assigns
one position to each positive recursive child in declaration order. Each
position must correspond to a distinct descent field. An occupied position
requires a complete, exclusive child package with the correct parent and
current instance. An empty position requires a proof of the base case.
A raw parent link is a checked address, not an owning edge. The old
[single-slot tree program](../tests/support/parent-tree.nera) remains invalid.

For an [imported construction](../spec/cases/verify/intrusive-tree-factory.nera),
`unfold Tree(first,nil,nil) as (branch,sibling);` binds the direct children.
A `_` in place of a binding requires that position to be empty. The verifier
checks the current load and the permission attached at that position. Moving
a root does not move its allocation. Rebuilding a subtree retires its old
membership. An [independent empty tree](../spec/cases/verify/intrusive-tree-empty.nera)
is a separate base obligation on an exact null result in a closed program,
not a nullable `Own<T>` or a node to free.

The [public tree protocol](../spec/cases/modules/intrusive/forest.nera) hides
the predicate and layout. `TreeCreated` delivers a complete nonempty tree.
`TreeReturned` preserves it without writes or releases. Every traversal back
edge must follow a direct child read through the current view. Early exits
return the same tree. `TreeReleased` requires each occupied child to be
consumed recursively before freeing its parent. The proof covers every direct
occupancy combination rather than unrolling to a particular height.

Two operations can return a public product with two `Own<T>` fields. Each
field can be moved out once; an unprojected field still needs cleanup. The
indirect result buffer supplies storage, not a third tree.

- [TreePairCreated](../spec/cases/modules/intrusive/orchard.nera) takes no
  logical inputs and delivers two disjoint roots covering all new nodes.
- [TreeTransferred](../spec/cases/modules/intrusive/nursery.nera) moves in two
  disjoint nonempty trees and returns their original roots in parameter order.
  A branch moves only if the selected source child exists and the destination
  position is empty. The implementation detaches the original child, clears
  the old edge and parent link, installs the new parent and edge, then attaches
  the same subtree. The other three cases preserve both trees. No node is
  allocated or freed. The result fields do not indicate which case occurred.

The four occupancy cases remain distinct even if they end at the same return.
The actual loads identify the positions; detaching and reattaching the same
child permission establishes the direction. Closed implementations may move
a branch in reverse or choose opposite directions on mutually exclusive paths.
Closed implementations may also return the original roots in either order.
For example, `Roots{remaining:target,joined:source}` puts the original target
in `remaining`, regardless of which root received a subtree. Each return
must deliver both original roots and their permissions exactly once.

V4 `TreeTransferred` permits only a move from the first root to the second
and requires the original roots in parameter order on **every** path. A
reversed result on a path that a particular client never takes still prevents
issuance. Verification replays the actual reads, branches, writes and owner
transfers for all four cases. At a call, it checks the declared parent
arguments, empty positions, unchanged siblings and hidden descendants against
the sealed trees before and after the transfer.

For the supported pair of nested guards and four ordered link writes, the
compiler infers a detach before clearing the source edge and an attach after
installing the destination edge. The two guards without `else` may appear in
either order. Comparisons may exchange operands or use immutable names for
their results. Unrelated immutable integer or Boolean literal bindings do not
change the required write order. Recursive destruction may read a sibling
early, but the guard, recovered permission and recursive argument must refer
to the same child load. A raw address does not authorize a write.
`attach_owner` and `detach_owner` remain available for explicit protocols;
inference does not complete a partially written transfer.

The transfer rule covers direct positions on two roots, not arbitrary path
edits. Neither the traversal nor transfer protocol guarantees key ordering
or a successful search. Linking still checks the concrete forest and may
exhaust the resource budget even when both modules verify independently.

The [three-module example](../spec/cases/modules/relink/app.nera) passes typed
raw-address equalities through owner and aggregate calls. In each return world,
a link can designate null or the base of a named live owner. It supplies no
permission or initialization fact. For a closed, acyclic program with one
parameterless entry, all functions reachable, one return block per function
and no explicit contracts or predicate interfaces, the verifier can propose
common entry facts from the actual callers. It rechecks every function and
call site before accepting them. Assertions are not assumptions. Reported
`closed-program link requirements` are not independently usable contracts.

The compiler distinguishes the public shape of an interface from the complete
implementation and its verification evidence. Equal public shapes do not make
proofs interchangeable. V1 rejects explicit public contracts and opaque type
declarations rather than publishing partial contracts or private fields. It
does not authorize independent summary imports. Repeated audit checks can
reuse diagnostic byte counts from the same verified report, but must still
compare the evidence.

The optional Rust APIs for [resource steps](../src/verifier/cfg/resource_steps.rs)
and [finite owner sets](../src/verifier/resource/owner_sets.rs) check additional
claims against an already verified program. A link, ticket or membership record
cannot grant access. The [restoration experiment](../src/verification/restoration.rs)
proposes ordinary `fold` and `unfold` actions for a restricted single resource.
The resulting unit must pass verification again. It cannot sign a source module.

The [pool loop](../tests/support/pool-loop.nera) uses one forward link and a
physical sentinel even when the logical pool is empty. Verification checks
entry and each back edge against an arbitrary closed suffix. Detaching the
head requires the actual stored permission; a non-null link or membership
fact is not enough. The consuming call must account for the remaining nodes
and sentinel. This is not an induction rule for arbitrary graphs.

The [resource algebra](../src/verifier/resource/algebra.rs) distinguishes
physical permissions from linear field responsibilities and reusable observations.
`algebra::calls` checks uniquely paired package transfers against actual input
and output slots, including hidden subtree identities. `algebra::hooks` checks
field changes and cleanup against the original instructions. Disjoint field
groups can coexist without duplicating the owner. An overlapping write invalidates
a link observation even if the value is unchanged. `algebra::borrowed` inspects
actual loans at a local instruction boundary; it does not authorize a move.
None of these reports can be used as a permission or a signed module.

The optional Rust [proof API](../src/verifier/cfg/proof.rs) checks editable
candidate derivations against goals reconstructed from a verified program and
the requested specification. Checking does not search for missing steps.
`proof::physical` checks selected transfers and unchanged resources.
`proof::linear` tracks finite registrations and their current holders. Moving
a claim invalidates the old binding; closing an empty manager returns the
original owner but does not free it.

`proof::lemma` checks typed substitutions and premises for both equations and
resource transformations. Structural induction is limited to strict children.
A segment concatenation must establish the actual inputs, boundary and unchanged
resources at every use. Pure model facts cannot supply a missing permission.
These local checks add no source syntax, runtime operations or import rights.

For a simultaneous list edit, the [linear context](../src/verifier/resource/owner_sets/chains/multi/context.rs)
checks disjoint intervals in the original order, consumes each interval once
and matches the actual boundary writes. Reordering within a queue may
invalidate observations without changing membership. Optional [model checks](../src/predicate_logic/models.rs)
for sequences, maps, arithmetic and trees do not create permissions.

Direct applications use import actions reconstructed from public resource
flows. These must agree with the original type, effect and exit checks.
A direct call requires a closed structural proof bound to the actual function
and ABI. An ordinary owner summary cannot replace it. A relay cannot reissue
these structured deliveries just by forwarding a call. Linking rechecks
physical conservation for supported package creation, rearrangement and
destruction, recursive removal and reinsertion, and subtree transfers.
It checks actual arguments, results, effects and untouched owners rather
than trusting a recorded list of members. For an issued computation it checks the actual
arguments and every reachable private result against the public guarantee.
`VerifiedCaller::replay_protocols` and `LinkedApplication::replay_protocols`
provide an additional comparison. Reports do not authorize calls or replace
provider verification. They are not independently checked certificates.

In closed generic programs, resource summaries bind each generated function to
its definition and normalized type and constant arguments, even when those
arguments do not affect runtime code. Revalidating raw VIR cannot reconstruct
the source instance mapping. Matching a recorded memory trace alone does not
establish a specification proof. Replay runs the Rust verifier again; it is not
an independent certificate checker.

#### Finite package delivery

A private `delivery` declaration in an explicit module names a public function
in that module. It is required to issue a supported package split or merge
and optional for a one-package permutation. For example, in [splice](../spec/cases/modules/intrusive/splice.nera):

```nera
delivery remove {
    result.rest.head == q.head;
    result.rest.last == q.last;
    result.item.node == q.first;
}
```

Each equation identifies the same original `Own` object on both sides, not
an equal payload. The left side names a result package field, optionally under
one public product field. The right side names an input package field of the
same type. Each result and input leaf must occur exactly once. Equation order
does not change the public result order.

Each predicate application in `requires` or `ensures` must match one complete
sealed group with the same declaration and the same ordered, typed storage
locations. The order of independent applications does not determine the order
of result fields. Covering each field exactly once is not enough if the
implementation groups those fields under the wrong predicate. These checks
also apply after creation and before destruction.

The provider must prove the equations on every return, including the separate
return of permissions for argument storage and the result buffer. The client
sees only the issued public contract. Linking repeats the proof on the selected
program. The equations add no runtime instructions or trusted assumptions;
checking a closed program alone does not issue an import authorization.

Consecutive local `fold` operations at one program point can regroup up to
32 original owners of compatible, directly linked packages. Outputs sharing
an input group, directly or transitively, form a connected component. Each
component must be contiguous, cover its inputs exactly once and reestablish
all representations. At least one original holder must remain. Each reused
holder keeps its own first owner, and new holders must be free. The verifier
commits each component separately after checking the untouched resources.
Output order within a component is independent of the V4 split or merge order.
Each owner must match the declared type, layout and initialization of its
own destination. Equal size is not enough. Resealing a single group under the
same holder can preserve partial initialization but cannot make unwritten
fields readable. Regrouping across packages requires full initialization.

For an indirectly passed package, the caller owns the argument and result
buffers separately from the objects stored in them. The provider must return
write access to the buffers, even after moving out the contents. A factory
must establish new owners on every return, and a destructor must release each
original object, not the storage supplied by the caller. A one-package
permutation must preserve all original owners and all unrelated resources.

Linking checks the results actually installed for each incoming state, not
just the states left after a control-flow join. Too many original results can
prevent linking even when identical successors fit the ordinary state limit.
Conversely, distinct ownership states may prevent the join itself. Neither
case permits dropping a result or substituting a different path's owner.

#### Source-declared resource protocols

`protocol` is contextual at the top level. Unlike the optional Rust proof
examples, a declaration in the source must pass verification. It introduces
no runtime type or instruction. The [local example](../tests/support/source-protocol.nera)
uses two predicates on one direct `u64` field. Distinct constants encode
whether a claim is outstanding. The field value does not identify its holder.

```nera
protocol Gate(cell:Entity) {
    predicate Idle { cell.busy == 0; }
    predicate Active(Claim) { cell.busy == 1; }
    fn create   { requires owns(x); ensures Idle(result); }
    fn issue    { requires Idle(m); ensures Active(m) * Claim(result); }
    fn transfer { requires Claim(t); ensures Claim(result); }
    fn redeem   { requires Active(m) * Claim(t); ensures Idle(m); }
    fn close    { requires Idle(x); ensures owns(result); }
}
```

Each `fn` clause refers to a real function. `*` requires separate resources.
Issuing a claim creates a fresh registration. Transferring it invalidates
its previous binding, even when the returned word is unchanged. Redeeming
requires the current binding and its original issuer. Closing returns the
original owner; it does not free it. All implementation exits must satisfy
their clauses. In [local loops](../tests/support/protocol-loop.nera), each
incoming edge must restore the live resources required at the loop head.

An explicit module can instead declare `pub protocol` on a `pub opaque struct`.
The [provider](../tests/support/gate.nera) adds `fn make { ensures owns(result); }`.
Only a parameterless factory returning a freshly allocated, initialized owner
in the empty state may omit `requires`. The provider must prove a usable path
from creation through registration and discharge back to the original owner.
The public contract exposes predicate names, typed positions, guards, fresh
bindings and effects, not private field names, offsets or encodings.

Independent verification currently supports one such provider, one type,
one registration per instance and direct calls in a parameterless `u64`
entry. The caller binds results directly, can split on an ordinary word
receipt, and must discharge both terminal branches. It cannot inspect the
representation or treat a copied word as a claim. The independent caller
proof is not executable. A new implementation with identical public contracts
can reuse it only after separate provider verification and a fresh link.

### 17.5 Auxiliary lemmas

A `lemma` is a module-private specification, not a runtime function or an
axiom. Every declaration must be proved, even when unused. Dependencies must
be acyclic. The finite rules include scalar equality, equivalent initialized
footprints for a single owned node, and the empty-segment base case.

```nera
lemma reverse(a:u64,b:u64) { requires a == b; ensures b == a; }
```

In a [loop](../spec/cases/verify/auxiliary-loop.nera), `invariant j == i using reverse(i,j);`
checks the premise and goal at entry and on every back edge. Only retained
`u64` and `bool` locals are supported here. The premise is not an assumption.

For linear segments, `induction` checks the base case and a step using only
the strict child from that step. A [concatenation](../spec/cases/verify/auxiliary-concat-apply.nera)
requires separated packages and an endpoint outside the entire left footprint.
A [split](../spec/cases/verify/auxiliary-split-apply.nera) requires a `decomposes`
witness along an authenticated constructor path. A raw address alone cannot
establish membership. Local `fold` and `unfold` applications require a nonempty
concrete prefix and leave the transformed packages closed.

At an [unchanged-owner call](../spec/cases/verify/auxiliary-concat-call.nera),
`requires Path(head,end) using join(head,mid,end);` checks two actual packages
in a temporary combined view. Only an unchanged return restores the original
decomposition. This does not support arbitrary multiple owner results.

`using (actuals)` requests a unique match among at most 32 same-module
candidates of the given arity. An explicit name never falls back to search.
Ambiguity and exhausted budgets fail closed. Lemmas and applications are erased
before execution and do not change the physical ABI.

## 18. Compact grammar

This grammar describes the core runtime subset; predicate and opaque-module
extensions and auxiliary lemmas are described in sections 17.3–17.5. Lexical precedence and diagnostic
recovery are implementation-defined in the preview.

```text
file          = [ module-decl ] { use-decl } { item } ;
module-decl   = "module" path ";" ;
use-decl      = "use" path ";" ;
path          = identifier { "::" identifier } ;

item          = [ "pub" ] ( struct | enum | function ) ;
struct        = "struct" identifier [ generics ]
                "{" { identifier ":" type "," } "}" ;
enum          = "enum" identifier [ generics ]
                "{" variant { variant } "}" ;
variant       = identifier
                [ "(" [ type { "," type } [ "," ] ] ")"
                | "{" { identifier ":" type "," } "}" ] "," ;

function      = "fn" identifier [ generics ]
                "(" [ parameter { "," parameter } [ "," ] ] ")"
                [ "->" type ] { contract-clause } block ;
contract-clause = ( "requires" | "ensures" ) contract-expression ";"
                | ( "reads" | "writes" ) footprint ";" ;
contract-expression = logical-expression | resource-claim ;
resource-claim = ( "readable" | "writable" ) "(" identifier ","
                 logical-expression ".." logical-expression ")" ;
footprint     = "(" ")" | place | place "[" logical-expression ".."
                logical-expression "]" ;
parameter     = identifier ":" type ;
generics      = "<" generic { "," generic } ">" ;
generic       = identifier | "const" identifier ":" "usize" ;

type          = "u64" | "usize" | "bool" | "()"
              | "&" [ "mut" ] type
              | "Own" "<" type ">"
              | "ptr" "<" type ">"
              | identifier [ "<" arguments ">" ]
              | "(" type "," [ type { "," type } [ "," ] ] ")"
              | "[" type ( "]" | ";" const-expr "]" ) ;

block         = "{" { statement } "}" ;
statement     = let-statement | assignment | call ";" | free-statement
              | return-statement | if-statement | while-statement
              | for-statement | match-statement | "break" ";"
              | "continue" ";" | assert-statement | block ;
assert-statement = "assert" expression ";" ;
let-statement = "let" [ "mut" ] identifier [ ":" type ]
                [ "=" expression ] ";" ;
return-statement = "return" [ expression ] ";" ;
if-statement  = "if" expression block
                [ "else" ( if-statement | block ) ] ;
while-statement = "while" expression loop-block ;
for-statement = "for" identifier "in" expression ".." expression loop-block ;
loop-block    = "{" { invariant-clause } { statement } "}" ;
invariant-clause = "invariant" logical-expression ";" ;

expression    = primary [ comparison primary ] ;
primary       = atom { "+" atom } ;
comparison    = "==" | "!=" | "<" | "<=" | ">" | ">=" ;
logical-expression = pure-logical-expression | resource-observation ;
(* Bounded logical expressions are described in sections 15.3 and 17.2-17.3. *)
```

## 19. Preview limits

The following are outside the version 0.0.1 accepted source language:

- named lifetime syntax;
- signed integers and floating-point expressions;
- general arithmetic and bitwise expressions;
- traits, methods, closures, and operator overloading;
- package discovery, independent compilation, and dynamic linking;
- concurrency, atomics, exceptions, and unwinding;
- FFI, inline assembly, MMIO, and device-memory semantics;
- arbitrary allocator specifications and unbounded pointer/aggregate layouts;
- a stable ABI or standard library;
- verified native executable artifacts;
- a formal proof of compiler correctness.

These limits are part of the preview contract: an implementation must reject an
unsupported construct rather than infer that it is safe.

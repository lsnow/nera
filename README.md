# Nera

Nera is an experimental systems programming language that combines low-level
memory control with compile-time memory-safety verification. Its syntax is
deliberately familiar to C and Rust programmers, while ordinary code does not
expose named lifetime parameters.

Version 0.0.1 is a technology preview. It is useful for exploring the language,
the verifier, and the direct x86_64 Linux backend, but it is not production-ready.

## Highlights

- Ownership, moves, shared borrows, mutable borrows, and reborrows.
- Inferred borrow relationships; source code uses `&T` and `&mut T` without
  spelling lifetime names.
- Path-sensitive checks across branches and loops.
- Runtime assertions that evaluate ordinary boolean expressions and stop
  execution when the condition is false.
- Function preconditions, postconditions, bounded memory observations, and
  explicit read/write frames, checked together with inferred borrow permissions.
- Loop invariants for bounded scalar and memory-initialization reasoning, with
  checked automatic candidates for common counting and initialization loops.
- Detection of use-after-free, double free, conflicting aliases,
  uninitialized access, out-of-bounds access, and invalid pointer use.
- Partial initialization and partial moves for structs, tuples, arrays, and
  enums.
- Fixed arrays, slices, structs, enums, pattern matching, and bounded
  type/const generics.
- Finite resource predicates, scoped logical witnesses, and opaque module
  representations, including a checked arena interface.
- Linear inductive resource predicates with checked single-step fold/unfold,
  sealed owner forwarding, and resource-authorized raw-address borrows.
- Checked module-private lemmas for segment concatenation, splitting, and
  scalar loop invariants.
- Typed raw-pointer node links and null values without implicit ownership.
- Closed multi-file programs with explicit module mappings, plus independent
  verification of sealed arena clients through the Rust session API.
- An interpreter and a direct x86_64 Linux backend using the system assembler
  and linker.

## How verification works

The compiler first parses and type-checks the complete program. The verifier
then tracks ownership, active borrows, initialization, allocation identity,
pointer origin, and accessed memory ranges along every reachable control-flow
path. Numeric facts are used to prove bounds and non-overlap. Function results
and memory effects are summarized so callers can be checked without treating a
function call as an opaque operation.

Every memory operation creates a safety condition. Verification succeeds only
when all conditions are proven. A contradiction, an unsupported construct, an
analysis limit, or an unknown result is rejected rather than silently accepted.

`nera verify` reports a result relative to the compiler's stated capability
profile and trust boundary. The compiler and native backend are not formally
proved, and native executables are currently reported as **unverified**.

Use `nera verify --explain <SOURCE>` to see the failed condition, where
relevant facts came from, and which checks the verifier could not finish.
[Reading a failure report](examples/README.md#reading-a-failure-report) shows
how to distinguish a static contradiction from an unchecked suggestion and why
an assertion can remain unproved even when the report shows related bounds.

## Examples

See the [stage 1–8 walkthrough](examples/README.md) for eight standalone
examples, expected verification results, and interpreter/native commands.
The use-after-free example is intentionally rejected.

### Function contracts

```nera
fn successor(value: u64) -> u64
requires value <= 41;
ensures result == old(value) + 1;
{
    return value + 1;
}

fn main() -> u64 {
    return successor(41);
}
```

Callers prove the precondition; the implementation proves the postcondition
on each normal return. Contracts do not create memory permissions. Explicit
`reads ();` or `writes ();` restricts that effect to an empty footprint;
omitting a frame lets the compiler infer the corresponding effects.
Recursive and multi-file contracts are supported within the bounded profile,
not as independently importable proofs.

See `spec/cases/verify/contract-arena.nera` for two disjoint reservations from
one backing array, capacity failure, and borrow restoration on function return.
It uses separate scalar reservation checks and slice transfers.

The newer [`opaque arena example`](spec/cases/modules/arena/arena.nera) hides its
representation behind a finite `Ready` predicate. Its
[`client`](spec/cases/modules/arena/app.nera) uses a forwarding module to reserve
slices, reset the arena, and release it. Verify or execute the complete program:

```sh
cargo run --bin nera -- verify --module arena=spec/cases/modules/arena/arena.nera --module forward=spec/cases/modules/arena/forward.nera --module app=spec/cases/modules/arena/app.nera --entry app::main
cargo run --bin nera -- run --module arena=spec/cases/modules/arena/arena.nera --module forward=spec/cases/modules/arena/forward.nera --module app=spec/cases/modules/arena/app.nera --entry app::main
```

The interpreter returns 49. The arena initializes all slots during construction;
its cursor tracks the allocated prefix. This example does not provide recursive
list/tree/graph predicates or prove arbitrary allocator contracts.

The Rust API can verify the forwarding module and client without loading the
arena implementation into either caller session. The same caller proofs work
with two separately verified implementations. Linking still needs every actual
source file and rechecks the closed program. Try the [proof reuse walkthrough](examples/README.md#independent-arena-verification).

The [growing bump arena](examples/README.md#growing-a-bump-arena) moves from
four to eight `u64` slots. Growth consumes the original owner, so old views
cannot be used to access the new storage. The verifier checks alignment,
disjoint reservations, and cursor preservation. It does not prove that every
copied element equals its original value.

The [two-slot object pool](examples/README.md#reusing-object-pool-slots) reuses
storage without reallocating it. It checks pool identity, slot occupancy and
generation before reading or returning a slot. The example covers partial
initialization, stale tickets and free-list integrity.

The [two-level buddy allocator](examples/README.md#splitting-and-merging-buddy-blocks)
splits one 32-byte payload into two 16-byte blocks and merges them on return.
Clients borrow one mutable slice at a time, without access to the heap header.

The [independent client examples](examples/README.md#checking-data-clients-independently)
cover pool tickets, buddy blocks and mutable pages. The verifier checks the
client against a verified public interface without loading the implementation.
Copying a ticket or block never grants access. Linking still requires the
actual provider source.

### Inductive resources

The preview supports a bounded inductive predicate profile: an empty base case
and one owned node with a disjoint recursive tail. A function can receive an
abstract tail without enumerating its nodes, temporarily open authorized nodes,
and return the same resource responsibility.

See the [leaf-call example](spec/cases/verify/inductive-call.nera),
[checked raw borrow](spec/cases/verify/inductive-raw-borrow.nera), and
[stable-package loop](spec/cases/verify/inductive-loop.nera):

```sh
cargo run --bin nera -- verify spec/cases/verify/inductive-raw-borrow.nera
cargo run --bin nera -- run spec/cases/verify/inductive-raw-borrow.nera
```

The interpreter returns 42. Borrowing from a raw address requires existing
resource authority; the address alone grants no permission. General recursive
resource calls and dynamic list construction remain unsupported.

The [intrusive queue examples](examples/README.md#intrusive-queue-operations)
cover removal from a three-member queue, moving a live node between lists,
and borrowing one successor on a segment of unknown length. The verifier also
checks [read-only traversal](spec/cases/verify/intrusive-walk.nera) with early
returns and [destruction of a finite segment](spec/cases/verify/intrusive-destroy.nera)
from one owner. Each child permission must travel with its parent. In the
[double example](spec/cases/modules/intrusive/double.nera), the compiler infers
these transfers from the folds and the consuming call.

The [list membership examples](examples/README.md#list-membership-and-reinsertion)
keep a list across calls and invalidate stale member tokens. A separate
[recursive example](spec/cases/verify/intrusive-reinsert.nera) moves a node
between two lists. Searching for its unchanged address then misses in the old
list and returns the original owner in the new one. Verification requires the
complete program, not just an imported list interface.

The [opaque list examples](examples/README.md#opaque-lists-across-modules)
use a separate public protocol. A client can hold two lists, remove an
interior node by key and insert that same node into the other list. The
session API can verify the client without the provider's source. Linking
then checks the actual implementation and the identity of each moved node.
Clients match `Miss(intact)` or `Hit(rest,item)` without comparing raw addresses.
The verifier follows the actual link reads, branches and recursive results
on all five removal paths and both insertion paths, even when they share a
`return`. A provider can compare several fields. The branch that selects the
node determines which comparison matters.
An [optional Rust API check](tests/intrusive/sequence.rs) verifies which node
was removed and how reinsertion affects the order of the remaining nodes.
It does not add guarantees to the imported interface.

The [parent-linked tree examples](examples/README.md#parent-linked-trees)
check read-only descent, early returns and recursive destruction. A client can
also pass two existing trees to `graft` and get both original roots back. If
the source branch exists and the destination is empty, the entire branch moves.
Otherwise both trees stay unchanged. The compiler infers the paired owner
transfers for this guarded edit. Parent links never confer ownership.
The verifier checks where the subtree goes separately from which root each
result field holds. The public contract requires both roots in parameter
order on every path.

The [cyclic graph examples](examples/README.md#cyclic-graphs) separate raw
edges from ownership. The verifier checks any number of laps around a fixed
three-node graph, then checks both incoming edge updates before deletion.

The [queue exchange example](examples/README.md#exchanging-unequal-ranges)
swaps two jobs for one without changing a separate age queue. Optional Rust
checks distinguish ownership, membership and link order. They do not change
what a plain `nera verify` result guarantees.

The [pool loop](tests/support/pool-loop.nera) allocates multiple live nodes at
one site. The verifier checks a loop iteration against an arbitrary remaining
chain and verifies that the final drain consumes it. The [composition examples](examples/README.md#resource-composition)
show how separate checks establish tree balance, cache order and reference
counts. Selected providers can export a verified scalar result without
exporting the underlying resources.

The [local proof examples](examples/README.md#local-resource-proofs) show why
copying a ticket does not duplicate a claim, and why applying the same lemma
twice requires checking the resources at each call. These Rust proofs are optional.

By contrast, `nera verify` checks [source-declared resource protocols](examples/README.md#source-declared-resource-protocols)
whenever they are present. A client can hold claims across a loop or transfer
a claim between calls without seeing an opaque library's internal fields.
The module example uses two claims with the same numeric value that cannot
be returned to each other's issuer.

The [package delivery example](examples/README.md#finite-package-delivery)
shows how a library proves which original node it hands to a client. Provider
issuance and linking check the mapping even when two nodes store equal values.
Each declared group must also match a complete sealed package, not just a
collection of occupied fields.
The [local regrouping example](tests/support/fold-components.nera) shows how
consecutive `fold` operations can exchange owners between packages while
leaving an unrelated owner untouched. The order of these proof steps does
not determine which owners the library must return.

In [binder and reader](examples/README.md#finite-package-delivery), two pages
store identical values. The library must still swap the original pages, keep
its header and release all three objects without freeing the caller's storage.
For [recursive list removal](examples/README.md#opaque-lists-across-modules),
several keys can lead to the same return instruction. The verifier checks
which node each path delivers before merging the results. It also follows
ownership through every branch and jump until the client unpacks the result.
Each recursive call must follow the direct child declared by the list predicate.
The destination list stays sealed throughout the search. The verifier tracks
its original root and reserved permission separately from the search result.
Unpacking checks that the original nodes are in the right order and that only
the selected node is separate. Reinsertion consumes its permission exactly once.

The [dynamic region examples](examples/README.md#dynamic-regions) borrow
multiple parts of the same allocation for writing. They cover adjacent or
separated slices, blocks, matrix rows and columns, three-way scatter/gather,
and swapping two live object-pool slots.

### What node relinking verifies

The [local example](spec/cases/verify/node-relink.nera) inserts a third node,
checks the links, detaches the node, and frees all three allocations.

```sh
cargo run --bin nera -- verify spec/cases/verify/node-relink.nera
cargo run --bin nera -- run spec/cases/verify/node-relink.nera
```

Expect `Checked` and a return value of 42. The [three-module version](spec/cases/modules/relink/app.nera)
also verifies: the implementation checks the links, and the client checks that
removal returns the node it inserted. The verifier checks every call in this
closed program, not an independently imported contract. See the
[walkthrough](examples/README.md#node-relinking-across-modules) for both commands.

The [segment example](spec/cases/verify/node-window.nera) isolates the two
neighbors, inserts and removes a node, and rejoins the segments after each
edit. The traversal and destruction examples use separate rules; a read-only
cursor cannot relink or free nodes.

### Auxiliary lemmas

A module-private `lemma` must be proved before use. The [two-segment call](spec/cases/verify/auxiliary-concat-call.nera)
checks both segments at the call site and restores their original separation
when the callee returns the same resource unchanged.

```sh
cargo run --bin nera -- verify spec/cases/verify/auxiliary-concat-call.nera
cargo run --bin nera -- run spec/cases/verify/auxiliary-concat-call.nera
```

The interpreter returns 42. See the [language reference](docs/language-spec.md#175-auxiliary-lemmas)
for splitting, loop checks, and bounded candidate selection.

### Ownership and explicit allocation

```nera
fn main() -> u64 {
    let value = alloc<u64>(1);
    *value = 42;
    let loaded = *value;
    free(value);
    return loaded;
}
```

The owning pointer is consumed by `free`. Reading it afterward would be
rejected as a use-after-free.

### Borrow inference

```nera
fn choose(flag: bool, left: &u64, right: &u64) -> &u64 {
    if flag {
        return left;
    } else {
        return right;
    }
}
```

The returned reference is tied to the selected input automatically. No named
lifetime syntax is required.

### Arrays, slices, and checked indexing

```nera
fn main() -> u64 {
    let values = [10, 20, 30, 40];
    let view = &values[1..3];
    return view[0] + view[1];
}
```

Verification proves that both the slice range and subsequent indexes remain
inside the original array.

### Enums and pattern matching

```nera
enum Message {
    Empty,
    Number(u64),
}

fn main() -> u64 {
    let message = Message::Number(42);
    match message {
        Message::Empty => { return 0; },
        Message::Number(value) => { return value; },
    }
}
```

More complete examples are available in
[`examples/demo`](examples/demo) and [`spec/cases`](spec/cases).

### Runtime assertions

```nera
fn main() -> u64 {
    let value = 42;
    assert value < 64;
    assert value + 1 == 43;
    let p = alloc<u64>(1);
    *p = value;
    assert *p == 42;
    free(p);
    return value;
}
```

Conditions use the ordinary runtime expression profile, including calls and
memory reads. `assert false;` stops execution. Logical resource queries such as
`alive` and `initialized` belong in supported contracts or loop invariants, not
runtime assertions. There is no separate source-level static assertion syntax.
See [the local arena example](spec/cases/verify/spec-arena-local.nera) for two
dynamic slice cuts, borrow restoration, and local assertions over one backing array.

## Requirements

- x86_64 Linux.
- Rust 1.88 or newer.
- GNU `as` and a C compiler capable of linking PIE executables for native
  output.

No Lean installation, LLVM, or Cranelift is required.

## Build

```sh
cargo build --release --bin nera
./target/release/nera --version
```

Expected output:

```text
nera 0.0.1
```

## Verify and run the demo

```sh
./target/release/nera verify \
  --module app=examples/demo/app.nera \
  --module values=examples/demo/values.nera \
  --module borrow=examples/demo/borrow.nera \
  --module ownership=examples/demo/ownership.nera \
  --entry app::main

./target/release/nera run \
  --module app=examples/demo/app.nera \
  --module values=examples/demo/values.nera \
  --module borrow=examples/demo/borrow.nera \
  --module ownership=examples/demo/ownership.nera \
  --entry app::main
```

Verification should report `Checked`; execution should report `return: 42`.

To build a native executable:

```sh
./target/release/nera build \
  --module app=examples/demo/app.nera \
  --module values=examples/demo/values.nera \
  --module borrow=examples/demo/borrow.nera \
  --module ownership=examples/demo/ownership.nera \
  --entry app::main \
  --emit exe -o nera-demo

./nera-demo
printf 'exit=%s\n' "$?"
```

The expected exit status is 42.

## Test

Run the Rust test suite:

```sh
cargo test --workspace
```

Run the complete release gate, including formatting, tests, deterministic
frontend and verifier fuzzing, Clippy, documentation checks, native differential
tests, and checked-in snapshot validation:

```sh
cargo run -p xtask -- check-rust
```

The complete gate requires x86_64 Linux.

For the focused local-assertion and memory-proof regression suite:

```sh
cargo run -p xtask -- check-spec-local
cargo run -p xtask -- check-contracts
cargo run -p xtask -- check-loops
```

This runs the related tests, native checks, formatting, snapshots, compilation,
and Clippy. It does not replace the full release gate.
`check-contracts` includes the local-assertion suite and the function-contract
regressions; running both is unnecessary when testing all these features.
`check-loops` includes both suites and the loop regressions in one deduplicated
run; use it alone when checking the combined verification features.

To run a smaller cross-section of verification and native tests on x86_64 Linux:

```sh
cargo run -p xtask -- check-stage8-matrix
cargo run -p xtask -- check-intrusive-matrix
cargo run -p xtask -- check-stage9-matrix
cargo run -p xtask -- check-stage9r-matrix
cargo run -p xtask -- check-stage9rii-matrix
```

The [contract](tools/xtask/src/stage8_matrix.txt), [list and tree](tools/xtask/src/intrusive_matrix.txt),
[cross-library](tools/xtask/src/stage9_matrix.txt), [resource verification](tools/xtask/src/stage9r_matrix.txt)
and [composition](tools/xtask/src/stage9rii_matrix.txt) selections check exact
Cargo targets and test names. Missing, duplicate or ignored tests fail the check. These
samples do not replace `check-rust` or independently certify the verifier.
Direct application linking now checks [resource conservation](src/verifier/resource/algebra.rs)
for supported package operations, list removal and reinsertion, and subtree
transfers. Separate Rust APIs
also check local edits to multiple link groups. Neither a report nor a raw
link grants access. See [examples and limits](examples/README.md#resource-conservation).

See also the [C, Rust and Nera comparison](examples/README.md#comparing-the-same-operations-in-c-rust-and-nera).

## Command-line interface

```text
nera frontend <SOURCE>
nera verify [--explain] <SOURCE>
nera run <SOURCE>
nera build --emit <asm|obj|exe> <SOURCE> -o <OUTPUT>
nera <frontend|verify|run|build> --module NAME=PATH ... --entry MODULE::FUNCTION
```

`frontend` checks that a source program is accepted and type-correct; it is not
a memory-safety verdict. `verify` performs static verification without executing
the program. `run` uses the interpreter, and `build` emits native artifacts.

## Current limitations

- Only `u64`, `usize`, and `bool` are available as scalar source types.
- Pointer and aggregate layouts remain bounded; raw links do not confer access
  permission or recursively own their targets.
- Runtime arithmetic is intentionally small: addition and comparisons are
  supported. Runtime assertions use this same profile; `!`, `&&`, and `||` are
  not yet supported in runtime expressions. Contract and invariant expressions
  retain their bounded logical and checked arithmetic rules.
- Function contracts support a bounded scalar/resource/frame profile. General
  heap relations, unrestricted recursive predicates, proof blocks, ghost code,
  and arbitrary source quantifiers are unavailable. Finite opaque predicates,
  bounded linear inductive predicates, and bounded loop invariants are supported.
- The CLI and executable programs require a closed source set. Session proof
  linking does not provide package discovery or separate object-file linking.
- Generic code is checked through concrete instances; traits are not available.
- Concurrency, exception unwinding, FFI, MMIO, floating-point expressions, and
  general-purpose optimization are not implemented.
- The compiler, verifier, interpreter, and backend are not formally proved.

The accepted source language is documented in the
[`Nera Language Reference`](docs/language-spec.md).

## License

Nera is available under the MIT License. See [`LICENSE`](LICENSE).

# Stage 1–8 examples

These small programs illustrate the implementation milestones using the **current
compiler**. They are not historical toolchain snapshots or a claim that every
planned feature in a stage is available. Each file is standalone.

| Stage | Example | What it demonstrates | Expected `verify` result |
| --- | --- | --- | --- |
| 1 — Memory model | [memory.nera](memory.nera) | Allocate, initialize, read, and free one cell. | `Checked` |
| 2 — Frontend | [frontend.nera](frontend.nera) | Comments, identifiers, literals, expressions, and source analysis. | `Checked` |
| 3 — Frozen frontend prototype | [core-subset.nera](core-subset.nera) | A straight-line program in the prototype's source subset. | `Checked` by the current verifier, **not** historical certification |
| 4 — Execution and native backend | [execution.nera](execution.nera) | Pointer byte offsets, two initialized cells, interpreter/native execution. | `Checked` |
| 5 — Resource verifier | [use-after-free.nera](use-after-free.nera) | Deliberately read an allocation after freeing it. | **`Unproved`, exit 1** |
| 6 — Structured data and control flow | [structured-data.nera](structured-data.nera) | Structs, arrays, enums, function calls, and pattern matching. | `Checked` |
| 7 — Ordinary safe code | [inferred-borrows.nera](inferred-borrows.nera) | A local mutable borrow, a returned shared slice, inferred dependencies, and last-use restoration. | `Checked` |
| 8 — Explicit proof annotations | [loop-contracts.nera](loop-contracts.nera) | Preconditions and invariants for a growing initialized prefix. | `Checked` |

All seven positive examples return **42**. Stage 5 is an intentional negative
example, not a broken installation. Stage 1 illustrates the memory lifecycle,
not all faults in the model. Stages 1 and 3 originally involved Lean prototypes;
these commands neither run Lean nor certify those historical proofs. No Lean
installation is required. The stage 8 example demonstrates contracts and loop
invariants. Finite and bounded inductive resource predicates have separate
[conformance examples](../README.md#inductive-resources). The [two-segment call](../spec/cases/verify/auxiliary-concat-call.nera)
and [scalar loop](../spec/cases/verify/auxiliary-loop.nera) demonstrate checked
auxiliary lemmas. The [arena walkthrough](#independent-arena-verification)
uses the Rust API for independent verification, not detached proof files.

## Build and inspect

Run all commands from the repository root. Rust 1.88 or newer is required.

```sh
cargo build --bin nera
./target/debug/nera frontend examples/frontend.nera
```

`frontend` reports accepted source and compiler representations. It is useful
for inspecting stages 2–4, but frontend acceptance alone does not establish
memory safety: even the stage 5 negative example passes this command.

## Verify and interpret

```sh
./target/debug/nera verify examples/loop-contracts.nera
./target/debug/nera run examples/loop-contracts.nera
```

Expect `Checked` from `verify` and `return: 42` from `run`. Substitute any positive
file from the table to try another stage. The interpreter command exits with 0
on successful execution; the program's returned value is printed, not used as
the command's exit status.

To inspect the negative example:

```sh
./target/debug/nera verify --explain examples/use-after-free.nera
printf 'verifier exit=%s\n' "$?"
```

Expect `Unproved`, failed safety conditions at the read after `free`, and exit
status 1. Do not build and execute this deliberately invalid source natively.

`run` and `build` are unverified execution paths; they do not first enforce a
successful `verify`. Invariants are erased; runtime assertions are retained and
stop execution when their condition is false.
Verification is relative to the current supported model and trust boundary; it
is not a proof of compiler correctness, native code correctness, or termination.

## Reading a failure report

For the use-after-free example above, start at the failing read. Look at the
recorded permission and allocation states before the read. Related observations
can help locate a change, but they are not necessarily its cause.

For a bounds example, run these commands from the repository root:

```sh
sample=$(mktemp --suffix=.nera)
printf '%s\n' 'fn main()->u64 { let a=[42]; let i=2usize; return a[i]; }' > "$sample"
./target/debug/nera verify --explain "$sample"
rm -f "$sample"
```

The verifier rejects the access. Look for `status=Refuted reason=Bounds` and
`required [2, 2] < [1, 1]`: index 2 is outside an array of length 1. This is a
static conflict, not a recorded execution. A `suggestion[unchecked/Local]`
line is a direction to investigate. Correct the index or handle the out-of-range
case and verify the new source separately.

For a different kind of failure, try this branch merge:

```sh
sample=$(mktemp --suffix=.nera)
cat > "$sample" <<'NERA'
fn main()->u64 {return choose(true,3);}
fn choose(flag:bool,x:u64)->u64 requires x<=3; ensures result==old(x); {
    let mut y=0; if flag {y=x;} else {y=x;} assert y==x; return y;
}
NERA
./target/debug/nera verify --explain "$sample" || test "$?" -eq 1
./target/debug/nera run "$sample"
rm -f "$sample"
```

Both branches copy `x` into `y`. The report shows two zero difference bounds
marked `observation only`, but the runtime comparison rule does not use them.
The assertion remains `Unknown` and verification exits with status 1. The
interpreter returns 3 for this input; that run does not discharge the assertion.

To compare three ways of proving the same initialization loop, run:

```sh
cargo test --test loop_burden explicit_local_prefix_and_inference_prove_the_same_read -- --nocapture
```

All three versions return 58. The inferred version needs no written loop
invariants, but its candidate search still costs work.

## Build a native executable

On x86_64 Linux, install GNU `as` and a C compiler/linker capable of producing
PIE executables. No LLVM or Cranelift is required.

```sh
./target/debug/nera verify examples/execution.nera
./target/debug/nera build examples/execution.nera \
  --emit exe -o target/execution-example
./target/execution-example
printf 'native exit=%s\n' "$?"
```

Expect native exit status **42**, which is the program's result. A shell running
with `set -e` treats this nonzero status as failure; disable it for the execution
line or explicitly capture the status. The build still labels its artifact
unverified even after a separate successful verification.

## Independent arena verification

Run the [arena matrix](../tests/support/arena_matrix.rs) from the repository root:

```sh
cargo test --test opaque_arena independent_proofs_link -- --nocapture
cargo test --test opaque_arena reuse::
cargo test --test opaque_arena invalidation::
cargo test --test opaque_arena link::
```

The first test verifies [the provider](../spec/cases/modules/arena/arena.nera),
[the forwarding layer](../spec/cases/modules/arena/forward.nera), and
[the client](../spec/cases/modules/arena/app.nera) in separate sessions. For
each capacity (6 or 8) and entry point it reuses the same caller proofs with
two implementations. Only the link session receives all three sources.
All 20 combinations replay successfully and return 49. The other tests show
why a stale provider proof or incompatible dependency must be rejected.

On x86-64 Linux with `cc`, check the actual native allocation and release order:

```sh
cargo test --test native_acceptance opaque_arena_modules_preserve -- --nocapture
```

The loop-based constructor releases its temporary buffer before the owner.
The direct initializer allocates only the owner. Both produce the same result,
but the resource ledger distinguishes their cleanup behavior.

## Growing a bump arena

The [client](../spec/cases/modules/bump/app.nera) writes two values into a
four-slot [arena](../spec/cases/modules/bump/bump.nera), gives up the old
owner to grow to eight slots, then reserves the remaining six slots. Run from
the repository root:

```sh
d=spec/cases/modules/bump
cargo run --bin nera -- verify --module bump=$d/bump.nera --module app=$d/app.nera --entry app::main
cargo run --bin nera -- run --module bump=$d/bump.nera --module app=$d/app.nera --entry app::main
cargo test --test bump
# Native ledger: x86-64 Linux with cc
cargo test --test native_acceptance bump_migration_and_cancellation_preserve_native_cleanup -- --exact
```

Expect `Checked` and a return value of 49. Try `app::retry` to see a request
for six slots fail with five remaining, followed by a successful request for
five. `app::cancel` fills the original region and releases it without growing.
Both also return 49, but the ledger observes two releases for growth and only
one for cancellation.

## Checking data clients independently

The CLI examples below load both modules. To check clients with no provider
source in their session, see the [Rust API examples](../tests/stage9_modules.rs):

```sh
cargo test --test stage9_modules
```

One session verifies the library, a second checks the application against
its authorized interface, and a third links and replays both original sources.
The pool, slot and handle clients pass tickets by value. The buddy client checks
slice lengths, and the page client must prove the index relations for each call.
[Rejected edits](../tests/stage9_modules/rejections.rs) show why copying a
coordinate cannot replace a borrow or establish that an operation succeeded.

## Reusing object pool slots

The [client](../spec/cases/modules/pool/app.nera) returns a slot, tries to
return it twice, then reuses it. The [pool](../spec/cases/modules/pool/pool.nera)
rejects the old ticket because the slot's generation has changed.

```sh
d=spec/cases/modules/pool
cargo run --bin nera -- verify --module pool=$d/pool.nera --module app=$d/app.nera --entry app::main
cargo run --bin nera -- run --module pool=$d/pool.nera --module app=$d/app.nera --entry app::main
```

Expect `Checked` and a return value of 42. Try `app::lifo` for exhaustion and
reverse-order reuse, `app::foreign` for two live pools with matching slot and
generation numbers, or `app::cold` for destruction before payload initialization.
The [free-list checks](../tests/pool/shapes.rs) cover every legal ordering of
these two slots, not arbitrary pool sizes.

## Intrusive queue operations

The [queue](../spec/cases/modules/intrusive/queue.nera) appends three nodes,
removes the selected member and cleans up the remaining list. The [client](../spec/cases/modules/intrusive/app.nera)
selects the middle node and returns `42`.

```sh
d=spec/cases/modules/intrusive
cargo run --bin nera -- verify --module queue=$d/queue.nera --module app=$d/app.nera --entry app::main
cargo run --bin nera -- run --module queue=$d/queue.nera --module app=$d/app.nera --entry app::main
cargo run --bin nera -- verify spec/cases/verify/intrusive-transfer.nera
cargo run --bin nera -- verify spec/cases/verify/intrusive-step.nera
```

The transfer example moves a live node to another list and back. The step
example borrows a successor and restores its back link before returning the
segment. Separate examples verify traversal and cleanup of finite segments:

```sh
for case in walk drain handoff consume successor destroy; do
  cargo run --bin nera -- verify "spec/cases/verify/intrusive-$case.nera"
done
cargo run --bin nera -- run spec/cases/verify/intrusive-destroy.nera
```

- [Walk](../spec/cases/verify/intrusive-walk.nera) can stop early and returns
  the original owner. A cursor never acquires permission to free a node.
- [Drain](../spec/cases/verify/intrusive-drain.nera) and
  [handoff](../spec/cases/verify/intrusive-handoff.nera) use concrete owners.
  [Consume](../spec/cases/verify/intrusive-consume.nera) frees one head per call;
  [successor](../spec/cases/verify/intrusive-successor.nera) returns the saved
  address, not an owner.
- [Destroy](../spec/cases/verify/intrusive-destroy.nera) attaches the child
  permissions from tail to head and passes just one owner to `destroy`.
  The compiler lowers the tail call to a loop. Each backedge transfers the
  original, strictly shorter suffix after freeing its predecessor. The example
  returns `42`.

## List membership and reinsertion

The [list module](../spec/cases/modules/intrusive/list.nera) supports up to
three members and one current membership token. The [client](../spec/cases/modules/intrusive/members.nera)
keeps the list across calls, removes and reinserts nodes, and returns `42`.
An invalidated token still needs to be released.

```sh
d=spec/cases/modules/intrusive
cargo run --bin nera -- verify --module list=$d/list.nera --module members=$d/members.nera --entry members::main
for case in membership window recover reinsert; do
  cargo run --bin nera -- verify "spec/cases/verify/intrusive-$case.nera"
done
cargo run --bin nera -- run spec/cases/verify/intrusive-reinsert.nera
```

The segment examples use a different representation:

- [Membership](../spec/cases/verify/intrusive-membership.nera) checks both the
  current node and its predecessor while scanning a list.
- [Window](../spec/cases/verify/intrusive-window.nera) temporarily unlinks a
  borrowed node and restores the original links before the borrows end.
- [Recover](../spec/cases/verify/intrusive-recover.nera) retrieves child owners
  along known links and transfers a node between lists.
- [Reinsert](../spec/cases/verify/intrusive-reinsert.nera) uses recursive
  `take` to find X in `H ↔ A ↔ X ↔ B ↔ Z`. It changes X's value from `42` to
  `43` and inserts X between U and V. A second search of the original list
  misses. Searching the new list returns X at its original address. The
  program frees X, destroys both remaining lists and returns `43`.

These proofs use the full source and concrete insertion sites. The recursive
search requires a sealed segment with attached permissions, not just raw links.

## Opaque lists across modules

The [rehome client](../spec/cases/modules/intrusive/rehome.nera) uses
[relocate](../spec/cases/modules/intrusive/relocate.nera) to move a node
between two live lists. In `Chain(root,end,prior)`, the witness `step` is
`root.next`. The recursive application `Chain(step,end,root)` keeps the same
endpoint and makes the old root the child's predecessor. `take` cannot skip
that child and pass a deeper node instead.

Run the closed application from the repository root:

```sh
d=spec/cases/modules/intrusive
cargo run --bin nera -- verify --module relocate=$d/relocate.nera --module rehome=$d/rehome.nera --entry rehome::main
cargo run --bin nera -- run --module relocate=$d/relocate.nera --module rehome=$d/rehome.nera --entry rehome::main
```

The example removes the node with key `42` from the left list and inserts it
immediately after the right root. Searching the left list now misses; searching
the right list finds the original node. The program releases all six nodes and
returns `42`. If two nodes have that key, the left list can still contain a
match. The client handles that case separately. It matches `take::Miss(intact)`
or `take::Hit(rest,item)` directly, without saving a root address or writing
an explicit permission transfer.

The [explicit client](../tests/support/rehome-explicit.nera) shows what the
match does. Comparing `addr` with `h` selects the branch but does not recover
the list. On a hit, `detach_owner(answer,h)` recovers the remaining list.
The client can then move `answer` into `item` and pass it to `insert` once.
The verifier follows the result permission through every intervening jump.
Moving the intact answer to another local does not unpack it. When the client
unpacks a hit, the remaining nodes must still occur in their original order,
with only the selected node held separately.
It also checks that the untouched `right` list keeps its original root and
reserved permission. The hit branch can therefore insert into that same list,
while the miss branch can destroy it intact.

The [sequence checks](../tests/intrusive/sequence.rs) also verify the first
matching interior node, the order of the remaining list and insertion after
the destination root. These are optional checks of the implementation, not
assumptions used to verify the client.

The [list variants](../tests/support/intrusive.rs) illustrate how the verifier
identifies the selected node:

- `two_words` reads both `key` and `rank`. Changing only the comparison can
  select a different original node even when the program still returns `42`.
- `two_comparisons` computes tests on both `key` and `rank`. Only the test
  used by the selection branch determines which node to remove.
- `early_comparison` computes the match before checking the next link. Even
  if the tail matches, the search must leave it in place.
- `read_predecessor` reads `item.prev` while holding `item`. Repairing the
  next node's back link still requires ownership of that next node.
- `reread_frame` reads the retained root's unchanged `next` after recursion.
  The address identifies the child but does not recover its ownership.
- `returned_edge` reads the child's `prev` after recovering its owner. On a
  hit, the search must first detach the shortened list from the returned node.
- `shared_take` returns through one local variable. The five paths still
  have separate obligations for the returned owner and its attached list.
- `shared_insert` puts the final attach and return after the conditional.
  With a successor, the inserted member must first take ownership of the old
  suffix. Without one, it becomes the tail. Both paths need separate proofs.

The [selector examples](../tests/support/segment_choices.rs) use a key returned
by a separate list destructor. With interior keys `11` and `42`, an unknown
`u64` key gives five intervals: below `11`, exactly `11`, between the keys,
exactly `42`, and above `42`. The verifier checks both hits and all three
misses. At runtime only one search runs.

Other provider/client pairs in the same directory illustrate the protocol:

- `chain` / `client`: move a fixed group of owners as one opaque package.
- `splice` / `exchange`: move a shortened list and a detached node separately.
- `enclosed` / `probe`: keep recursive edits behind a scalar interface.
- `stream` / `keep`: retain two segments and destroy each from one root.
- `double` / `held`: check backward links during a bounded forward walk.
  Construction and destruction use inferred owner transfers.
- `search` / `found`: distinguish a miss from a hit and recover the remaining list.

The CLI commands above use both sources. The [session tests](../tests/intrusive/relocate.rs)
verify the client without the provider's source, then link and replay the
application against the verified implementation.

## Finite package delivery

[splice](../spec/cases/modules/intrusive/splice.nera) declares that `remove`
returns the original `q.first` in `result.item.node`. The other two nodes
stay in `result.rest`. The [exchange client](../spec/cases/modules/intrusive/exchange.nera)
inserts that node into a different list without accessing private fields.

The [delivery tests](../tests/stage9_modules/delivery.rs) verify the provider
and client separately, then link the actual sources. They also show why
returning a different node with the same value fails the proof.

```sh
cargo test -p nera --test stage9_modules -- delivery::
```

For a local example, [fold-components](../tests/support/fold-components.nera)
regroups `(a,b)` and `(c,d)` as `(a,d)` and `(c,b)`. All four cells hold `7`.
Their permissions distinguish them. The two output folds can trade places,
but an unrelated fold cannot interrupt the exchange.

```sh
cargo run --bin nera -- verify tests/support/fold-components.nera
```

The [cross-package fixture](../tests/support/cross-packages.nera) extends
`splice` with the same exchange across a call. It lists the right pair first
in the contract, but returns `(a,d)` on the left and `(c,b)` on the right.
The verifier checks each pair as a whole. The [package tests](../src/module_interface/contract/effects/package/tests.rs)
check the private equations separately: V4 cannot issue this two-input,
two-output exchange as a public operation.

In [binder](../tests/support/binder.nera), `start` creates one header and two
pages. All three store `14`. `flip` must return the same header and exchange
the original pages. The [reader](../tests/support/reader.nera) calls `close`
to release all three and return `42`. The sum alone cannot prove the swap.

```sh
d=tests/support
cargo run --bin nera -- verify --module binder=$d/binder.nera --module reader=$d/reader.nera --entry reader::main
```

[Typed regrouping](../tests/support/fold-typed.nera) shows why a page cannot
replace a header of the same size. The [branching variants](../tests/support/branched_binder.rs)
exercise distinct sets of owners that reach a shared return instruction.

See [finite package delivery](../docs/language-spec.md#finite-package-delivery)
for the declaration rules and the distinction between issuance and closed
program verification.

## Parent-linked trees

The [garden client](../spec/cases/modules/intrusive/garden.nera) passes two
existing trees to [nursery](../spec/cases/modules/intrusive/nursery.nera):

```nera
let a=create();
let b=create();
let pair=graft(a,b);
let joined=pair.joined;
let remaining=pair.remaining;
```

`graft` moves the first root's left subtree to the second root's right position
only if the branch exists and the position is empty. The client gets both
original roots back either way. It walks and destroys each tree, releasing all
six nodes exactly once and returning `42` in this example. Compare the
[guarded writes](../spec/cases/modules/intrusive/nursery.nera) with the
[explicit owner transfers](../tests/support/nursery-explicit.nera). The first
version infers the same detach and attach; neither obtains permission from
a raw address.

```sh
d=spec/cases/modules/intrusive
cargo run --bin nera -- verify --module nursery=$d/nursery.nera --module garden=$d/garden.nera --entry garden::main
cargo run --bin nera -- run --module nursery=$d/nursery.nera --module garden=$d/garden.nera --entry garden::main
```

Two other pairs in that directory show different interfaces:

- `forest` / `grove`: create two trees, stop walks early and destroy both roots.
- `orchard` / `harvest`: build and rearrange two trees inside a factory,
  then move the returned roots out of the product in reverse field order.

The [independent caller tests](../tests/intrusive/tree_graft.rs) cover all four
source and destination occupancy combinations. The [tree variants](../tests/support/parent_tree.rs)
also show a reverse transfer and a round trip. These verify with the full
source, but neither implements the one-way public `TreeTransferred` contract.
The [result-order tests](../tests/stage9_modules/delivery.rs) keep the transfer
direction and swap the returned roots instead. Even swapping them only when
the source position is empty makes the provider incompatible with V4.

The following closed programs
show the underlying ownership operations, including a separate empty-tree
obligation that requires no allocation:

```sh
for case in compose tree tree-factory tree-empty tree-walk tree-destroy; do
  cargo run --bin nera -- verify "spec/cases/verify/intrusive-$case.nera"
done
```

## Exchanging unequal ranges

[Seven jobs](../tests/support/range-exchange.nera) each belong to one run
queue and a separate age queue. Moving `b,c` before `f` and then moving `f`
before `d` exchanges the two ranges without changing the age order:

```text
             Before       After
Run A        a b c d      a f d
Run B        e f g        e b c g
Age          a e f b c d g (unchanged)
```

```sh
cargo run --bin nera -- verify tests/support/range-exchange.nera
cargo run --bin nera -- run tests/support/range-exchange.nera
cargo test --test stage9_modules -- multi::exchange::
```

The program checks all 28 links, frees each job once in age order and returns
`42`. The [Rust tests](../tests/stage9_modules/owner_sets/multi/exchange.rs)
also check which links each move may write. Moving one job at a time or a
whole range satisfies the corresponding sequence of moves. Writing just the
eight final links gives the same result but skips the intermediate states
required by both sequences. A separate [simultaneous edit](../tests/stage9_modules/owner_sets/multi/exchange/joint.rs)
checks the eight writes against both original ranges together. It does not
relax the two sequential specifications. These extra checks are not part of
`nera verify`.

## Resource conservation

The [package tests](../tests/stage9_modules/algebra.rs) follow the original
allocations through two list splits, a merge and a subtree transfer. Swapping
the two result roots would preserve the set of allocations but violate their
specified destinations. In [two task queues](../tests/support/multi-link.nera),
removing a task from one queue leaves its other membership intact. Both links
must be detached before the task is freed.

```sh
cargo test --lib --test stage9_modules -- algebra
cargo test --test stage9_modules -- composition::
```

The [composition examples](../tests/support/composition/) cover a rotation,
bucket migration, eviction, shared descendants and repeated allocation at
one site. They check specific inputs, not general balancing, hashing, eviction
or reference-counting algorithms. The [tests](../tests/stage9_modules/composition.rs)
show which changes are caught by ordinary verification and which need extra
assertions or structural checks.

## Resource composition

The [pool loop](../tests/support/pool-loop.nera) checks repeated allocation,
conditional removal and cleanup without fixing the number of iterations.
The sentinel owns real storage even when the logical pool is empty.

```sh
cargo run --bin nera -- verify tests/support/pool-loop.nera
cargo run --bin nera -- run tests/support/pool-loop.nera
cargo test --test stage9_modules -- owner_sets::induction:: owner_sets::symbolic::
```

The following examples separate ordinary memory verification from additional
properties checked through the Rust API:

- [Tree repair](../tests/support/tree-repair.nera) checks node identity,
  in-order traversal, cached heights and balance after a concrete insertion.
- [Bucket growth](../tests/support/bucket-growth.nera) migrates the original
  nodes between fixed-size arrays with runtime active lengths. Its function
  summaries are not closed for independent use.
- [An LRU cache](../tests/support/usage-cache.nera) checks the hash index and
  usage order over the same owned nodes at each handoff.
- [A shared DAG](../tests/support/shared-dag.nera) checks a bounded clone,
  shared reads and final reclamation. This is a single-threaded example,
  not a built-in shared ownership type.

```sh
cargo test --test stage9_modules -- models:: tree:: buckets:: joint:: shared::
cargo test --test stage9_modules -- migration::
cargo test --test stage9_modules --test native_acceptance -- deinterleav
```

The [module examples](../tests/support/protocol_modules.rs) verify a provider,
a separate caller and the linked program. The caller can rely on a checked
scalar result, not on access to the provider's private nodes.

The [deinterleaving example](../tests/support/deinterleave.rs) groups the first
six samples of `0 1 2 3 4 5 6` into `0 2 4 1 3 5 6`. All payloads are equal.
The [checks](../tests/stage9_modules/owner_sets/multi/deinterleave.rs) compare
original allocations in both directions and preserve a separate reverse-order
cleanup queue. The ten boundary writes stay fixed as the suffix grows, but
the extra check reaches its default budget at ten nodes.

## Local resource proofs

The [claim example](../tests/support/linear-claim.nera) allocates two objects
with identical payloads. The [Rust proof](../tests/stage9_modules/linear.rs)
checks which holder can return each claim after a transfer. Both branches must
return all claims before reclaiming the original objects. Copying the recorded
coordinates does not create another claim.

The [segment example](../tests/support/lemma-frame.nera) calls `keep` twice
and returns `42`. Both calls use the same `join` lemma. The second call must
use the owner returned by the first, and neither may change the third segment.
The [proof tests](../tests/stage9_modules/lemma.rs) also check model equations
and reject an unrelated empty segment offered as the boundary.

```sh
cargo run --bin nera -- verify tests/support/lemma-frame.nera
cargo test --test stage9_modules -- proof:: physical:: linear:: lemma::
```

The first command verifies the Nera source. The tests check additional Rust
specifications and derivations; `verify` does not load those proofs.

## Source-declared resource protocols

The [local example](../tests/support/source-protocol.nera) issues two claims
that both carry the word `7`. Returning one to the wrong issuer fails even
though the numbers match. The [loop example](../tests/support/protocol-loop.nera)
keeps one claim live while repeatedly issuing and returning another. Both
ordinary exit and early return release the two original objects.

```sh
cargo run --bin nera -- verify tests/support/source-protocol.nera
cargo run --bin nera -- verify tests/support/protocol-loop.nera
cargo run --bin nera -- verify --module gate=tests/support/gate.nera --module app=tests/support/gate-app.nera --entry app::main
cargo test --test stage9_modules -- source_protocol:: products::
```

The third command checks both sources together. The [independent tests](../tests/stage9_modules/products.rs)
first verify the [opaque provider](../tests/support/gate.nera) alone, then
check the [client](../tests/support/gate-app.nera) using only its public
contracts. Linking checks both sources again. A replacement provider changes
the private layout and selects a different cleanup branch. After reissuing
the provider, the same client proof works for both implementations.

## Dynamic regions

The [page operations](../spec/cases/modules/regions/regions.nera) borrow
non-overlapping windows, four-word blocks and parts of a 4 × 6 matrix.
`scatter` accepts the three indices in any order and returns before writing
if any two coincide. The [client](../spec/cases/modules/regions/app.nera)
checks the tag and individual destinations as well as the sum.

```sh
d=spec/cases/modules
cargo run --bin nera -- verify --module regions=$d/regions/regions.nera --module app=$d/regions/app.nera --entry app::main
cargo run --bin nera -- run --module regions=$d/regions/regions.nera --module app=$d/regions/app.nera --entry app::main
cargo run --bin nera -- verify --module pool=$d/pool/pool.nera --module slots=$d/regions/slots.nera --entry slots::main
```

The [slot client](../spec/cases/modules/regions/slots.nera) swaps two live
payloads and rejects duplicate tickets. Select `slots::reuse` or
`slots::foreign` to exercise stale tickets or tickets from a different pool.
All four entries return 42. They verify locally but their summaries are not
closed for use by further callers.

## Cyclic graphs

The [raw graph](../spec/cases/modules/graph/graph.nera) follows A → C → B → A
for a caller-supplied number of laps. It redirects both edges into C before
freeing C, checks the remaining two-node cycle and releases B and A. The graph
size and route are fixed. The example client runs three laps and returns 42.

```sh
d=spec/cases/modules
cargo run --bin nera -- verify --module graph=$d/graph/graph.nera --module app=$d/graph/app.nera --entry app::main
cargo run --bin nera -- run --module graph=$d/graph/graph.nera --module app=$d/graph/app.nera --entry app::main
cargo run --bin nera -- verify --module pool=$d/pool/pool.nera --module handles=$d/graph/handles.nera --entry handles::main
```

The separate [handle example](../spec/cases/modules/graph/handles.nera) reuses
a pool slot. A saved edge still names the old generation. Access requires a
pool borrow and a valid ticket; copying a ticket grants no permission.

## Comparing the same operations in C, Rust and Nera

On x86_64 Linux with Python 3.10+, GCC and Rust 2024, run from the repository root:

```sh
cargo build --bin nera
python3 tools/stage9/compare.py --samples 5
```

The [comparison](../tools/stage9/) builds and runs the bump arena, pool,
list and cyclic graph clients. It reports serial median build times separately
from Nera verification. The [paired edits](../tools/stage9/edits.py) distinguish
compile-time rejection, runtime assertions and accepted changes. Invalid C
ownership edits are compiled but never executed. Diagnostic checks target GCC
16.2.1 and rustc 1.100.1. The Nera inputs retain additional entry points, so
the numbers are not a compiler ranking. Copying the first word into every
slot, for example, changes the arena result from 49 to 31 without violating
the checked memory and cursor conditions.

## Splitting and merging buddy blocks

The [allocator](../spec/cases/modules/buddy/buddy.nera) rounds requests of one
or two `u64` words to a half block and three or four to the whole payload.
The [client](../spec/cases/modules/buddy/app.nera) writes 12 and 30 into the
two halves, returns both, then reads their sum through a whole-block view.

```sh
d=spec/cases/modules/buddy
cargo run --bin nera -- verify --module buddy=$d/buddy.nera --module app=$d/app.nera --entry app::main
cargo run --bin nera -- run --module buddy=$d/buddy.nera --module app=$d/app.nera --entry app::main
```

Expected return: `42`. Try `app::reverse`, `app::reuse`, `app::limits` or
`app::foreign` for the opposite release order, stale blocks, invalid request
sizes or blocks from another heap. The [transition checks](../tests/buddy/transitions.rs)
cover all five occupancy states for this two-level layout.

## Node relinking across modules

This additional conformance case illustrates why execution and verification
are separate. From the repository root:

```sh
d=spec/cases/modules/relink
cargo run --bin nera -- run --module nodes=$d/nodes.nera --module forward=$d/forward.nera --module app=$d/app.nera --entry app::main
# Expected: Checked, exit 0.
cargo run --bin nera -- verify --module nodes=$d/nodes.nera --module forward=$d/forward.nera --module app=$d/app.nera --entry app::main
```

The interpreter reports `executed (unverified)` and returns 42. The verifier
separately checks the links and ownership transfers through `forward`. The
client records the inserted node's address before moving it and checks the
actual detached owner before freeing it. The address itself grants no access.
`closed-program link requirements` lists conditions checked at every call site,
not contracts that another program can import.

For a local edit with a prefix and suffix, try:

```sh
cargo run --bin nera -- verify spec/cases/verify/node-window.nera
cargo run --bin nera -- run spec/cases/verify/node-window.nera
```

Expect `Checked` and a return value of 42. See [what node relinking verifies](../README.md#what-node-relinking-verifies).

## Check all examples

```sh
cargo test --test examples
```

This focused smoke test checks frontend acceptance for all eight files, their
documented verification outcomes, and the interpreter result for each positive
example. It does not run the full compiler suite, Lean, fuzzing, or native tests.

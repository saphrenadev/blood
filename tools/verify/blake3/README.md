# Verifying Blood's BLAKE3

This target checks [the implementation in this checkout](../../../std/hash.blood).
The proof combines symbolic execution of normalized **x86-64 Linux LLVM**
with induction over **a source-linked model of the control flow**. The two
proof systems share an interface described below. Reviewing the correspondence
between them is part of the trust boundary.

The comparison is functional. It follows the implementation-to-specification
approach described in [Apple's corecrypto write-up](https://security.apple.com/blog/formal-verification-corecrypto).
It gives no assurance about cryptographic strength or other hash functions.
[machine/](machine/README.md) separately checks the final instructions of a
release build against the specification at fixed lengths.

Constant-time behavior is a separate check on x86-64 machine code. The
`blake3_*` targets in [tools/binsec](../../binsec/README.md) show that no
branch, address or division operand depends on a secret key or message. They
cover fixed public lengths up to 18,433 bytes, including the 4-, 8- and
16-lane batches, streaming fallback and unaligned streaming. That build uses
baseline SSE2. The [machine check](machine/README.md) shows the same for the
default AVX2 build at the lengths it covers. BINSEC checks erasure for one
32-byte partial block. The machine check measures what is left in memory at
every covered length, and **wiping is incomplete for longer keyed input**.

## Run

Put these tools on PATH on a Linux build host.

- Blood 0.0.19 with its standard store, and LLVM 18 with the Debian-style
  tool names `llvm-link-18`, `llvm-extract-18`, and `opt-18`.
- [SAW 1.6 with solvers](https://github.com/GaloisInc/saw-script/releases/tag/v1.6),
  including Z3 4.8.14 and Bitwuzla 0.7.0 from that distribution.
- [Dafny 4.11.0](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0)
  with its own bundled Z3 4.12.1. Keep its Z3 separate from SAW's.
- GNU coreutils, including `timeout` and `sha256sum`.

From the repository root, run

```sh
set -eu
work=$(mktemp -d)
(cd tools/verify/blake3 && blood test src/ && blood check src/ && blood lint src/ &&
 blood build verify_blake3.main -o "$work/verify-blake3")
"$work/verify-blake3" --jobs 5 --keep > "$work/report" 2>&1 || { tail -100 "$work/report"; exit 1; }
tail -5 "$work/report"
```

The full run takes hours. `--jobs` bounds concurrent SAW processes and
defaults to one. `--keep` prints the path of a fresh private directory on
the first line of the report and retains it on success or failure. Without
it the driver removes that directory. The directory contains

- `inputs.sha256` with source, templates, lowered proofs, bitcode and job
  scripts. The driver rechecks it before reporting success.
- `audit.txt` (empty on success), Dafny's per-definition and per-assertion
  results in `proof.txt`, and the generated `proof/*.dfy`.
- One `job-NAME.saw` and one `NAME.md` per LLVM job. SAW lists individual
  function contracts, theorems and solvers in these reports. Counts include
  prerequisites proved again in each isolated SAW process.

Use `--only NAME[,NAME...]` for a partial run, where a name is a job or
`induction`. A partial run never reports overall success. For example,
`--only core` checks compression and its adapters. After changing one proof
file, run the jobs that include it. An earlier report still applies to a job
only when its bitcode and every file it includes have the same hashes in
both `inputs.sha256` files. The driver enforces solver exit codes, audit findings,
proof names and contract counts. A timeout or a missing result is a failure.

## What the contracts mean

[Blake3.cry](Blake3.cry) is a scalar transcription of the
[BLAKE3 reference](https://github.com/BLAKE3-team/BLAKE3/blob/master/reference_impl/reference_impl.rs).
It describes the word order, column and diagonal calls, the seven-round
message schedule, feed-forward, and little-endian byte order. Two
[official vectors](https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json)
check its root output. A separate arithmetic formulation checks G using
widened sums and shift/OR rotations. The harness gives the compiler roots
for code generation. SAW supplies fresh symbolic inputs independently of
the harness.

The LLVM jobs split on **public sizes and structural cases**. Input bytes,
keys and chaining values are symbolic where the contract takes them as
inputs. Selected public calls fix the specified IV and mode bits. The
solver proves postconditions over the whole symbolic input domain of each
contract. In particular, a fixed length does not fix the message contents.

| Job | Direct LLVM coverage |
| --- | --- |
| `vectors` | No LLVM. Checks the scalar model against official vectors for 1,025 bytes in all three modes with 131-byte output, and for 4, 8 and 16 KiB. |
| `core` | G, all compression outputs and truncation, SIMD mixing, counter halves, byte codecs, full and partial loads, parent CV and root, transposition, collapse, every adjacent merge slot in both group stacks. |
| `single-0` … `single-15` | Every length 0–1,024 for partial compression, chunk CV, aligned update and context processing. One-shot plain and keyed calls for every length 0–2,048. Derived-key calls at the same material lengths paired with a context of length `n` for material of length `n` and, for positive `n`, `1024+n`. |
| `parallel` | Four-, eight- and sixteen-chunk kernels, 15-block prefixes for four and eight lanes, specialized plain and keyed calls at 4, 8 and 16 KiB, and aligned public subtrees of 1, 2, 4, 8 and 16 chunks. |
| `groups` | Transposed group stacks for eight and sixteen lanes. Finalization at every permitted depth. Flushes at every partial depth and of a full group, each at two positions in the main stack, checking the whole hasher state. Lane selection for any index. |
| `bulk` | Whole-state streaming updates of 2,049, 4,096, 4,097, 8,192, 8,193 and 16,385 bytes from an empty hasher with arbitrary inactive contents. One-shot plain and keyed calls that fall back to streaming at 2,049, 4,097, 8,193 and 16,385 bytes. |
| `paired-4`, `paired-16` | Two consecutive batches in one aligned update, both completing a subtree and left as a partial group. For sixteen lanes, also a 32,769-byte update, the 32-chunk subtree call, and one-shot plain hashing of 32 KiB. |
| `copy-0` … `copy-16` | All 2,145 pairs of buffer offset and byte count that fit in a block, plus 129 helper calls. Includes preservation of old bytes outside the write. |
| `carry-0` … `carry-26` | All 1,485 possible pairs of pre-push depth and number of merges. Each uses a representative counter for a single chunk, the last block and a maximally aligned subtree. |
| `transitions` | All nonfinal block positions, selected block and chunk boundary crossings, pushes with symbolic high counter bits, and the longest legal carry. |
| `root-0` … `root-64` | All 65 occupied byte counts times all 55 stack depths. Both root construction and public finish start with arbitrary buffer bytes and all 54 stack slots. |
| `xof` | Every output length 0–131 for the expansion loop, and public mutable-slice calls at lengths 0, 64 and 131. |
| `contexts`, `derive` | Inline and out-of-line string layouts, additional independent context/material length pairs, the two-pass KDF, and the internal fixed-size tag. |
| Shared prerequisites | Constructors, cached context CV, reset, and the returned fields of `volatile_zero`. |

## Induction and the compression interface

The [reference model](proof/Reference.dfy) constructs the canonical tree by
splitting at the largest power of two strictly smaller than the number of
leaves. It reserves the last block even when full. An empty message has one
zero-length final block. The definition is independent of the streaming
stack and the SIMD schedule.

[Api.dfy.in](proof/Api.dfy.in) contains the main theorems. For every message
and context shorter than 2⁶⁴ bytes, every partition of the message including
empty updates, and every XOF slice length below 2⁶³, the model's incremental
digest and one-shot result agree with the reference for that mode. XOF
output agrees byte for byte and has the digest as its first 32 bytes when
long enough. [Trace.dfy](proof/Trace.dfy) extends this to every legal sequence
of writes, subtree imports, reads and resets on one hasher. Reading does not
disturb later writes, and an import followed only by empty writes is not
readable. Both scheduling choices are proved. The regular and keyed
paths and both context and material domains of key derivation use the same
tree proof. The context is its byte representation.

- [Chunks](proof/Chunks.dfy.in), [State](proof/State.dfy.in) and
  [Memory](proof/Memory.dfy.in) relate nonfinal block compression, padding,
  and the active CV to the consumed input. Inactive buffer bytes and popped
  stack slots may be arbitrary, including after reset.
- [Tree](proof/Tree.dfy), [Forest](proof/Forest.dfy) and
  [Stack](proof/Stack.dfy.in) prove binary carries, ordering, capacity and
  uniqueness of the canonical tree. [Rows](proof/Rows.dfy),
  [Groups](proof/Groups.dfy.in) and [Append](proof/Append.dfy) relate
  transposed SIMD merges, partial flushes and full batches to that tree.
- [Cursor](proof/Cursor.dfy.in), [Schedule](proof/Schedule.dfy.in) and
  [OneShot](proof/OneShot.dfy.in) track consumption across the scheduling
  branches and establish the retained final block or complete root node.
  [Output](proof/Output.dfy.in) proves counter replacement and serialization.
- [Subtree](proof/Subtree.dfy.in) covers aligned powers of two including
  multi-span subtrees and high starting counters. Import requires a correct
  non-root CV, an aligned state with no active chunk, space in the counter,
  and **at least one following byte before finish**, as required by Blood.
- [Wire](proof/Wire.dfy) establishes that every relevant reference call
  fits a 64-bit counter and a block length of at most 64. `Api.WordInterface`
  and `Api.SubtreeInterface` prove the result is independent of how a compressor is extended outside
  that domain. [Bridge.cry](Bridge.cry) checks the corresponding encoding,
  flag, padding, CV, parent, counter, and output equations. The byte function
  is `encode(compress(decode(key), decode(block), counter, len, flags))`.
  The chaining value is its first 32 bytes. Root output replaces the counter
  with the output block index and sets the ROOT bit.

## Source linkage and review boundary

The [Blood driver](src/main.blood) uses the checkout's compiler parser to
lower control expressions from 45 function bodies. The [translator](lift/template.blood)
matches the source signature including preconditions. Within `@from` and
`@done`, every parsed statement must be consumed in order. `@{...}` emits
an expression, `@save` captures it for later use, and `@match` checks the
specified action or call, including operand order. Branch, loop, return and
defer boundaries are checked. Unknown operations in a translated expression,
mismatched shared expressions and unconsumed actions fail translation.

Review the templates together with the implementation. Variable bindings,
the meaning assigned to matched operations, live-prefix abstractions,
and the mathematical interpretation of bounded arithmetic are human-written.
The parser and translator are trusted. The Dafny proof verifies the generated
model. Its generalization to arbitrary lengths and the correspondence of
that model to Cryptol require this review. Only the LLVM cases above and the
[machine cases](machine/README.md) are checked against compiled code
directly. There is no single mechanized refinement from every possible
execution of a production binary to the reference.

[LLVM export](src/llvm.blood) builds against the staged standard library
with `BLOOD_STD_STORE=0`, links the non-runtime modules, and selects the
hash call graphs. It applies LLVM scalarization and simplification. It
models seven empty tied-register compiler barriers as identity operations
and replaces seven accesses to the calling thread's runtime record with
accesses to a private global. A changed pattern fails closed. The tag gets
a separate scalarization pass to avoid intermediate poison in its tuple.
Contracts that reach cleanup start and finish with a zeroed normal-return
record. Buffers are valid, distinct and suitably aligned as specified by
the contracts. Empty slices may use a fresh pointer when not dereferenced.

SAW reuses previously proved function contracts. It leaves G or compression
uninterpreted when proving caller wiring. In `paired-16`, callers of proved
batch contracts also leave the chunk or subtree function uninterpreted. The result depends on the manual
specification, the Blood frontend, those normalizations, the LLVM memory
model, SAW, Cryptol, Dafny and the solvers. It does not cover unwinding,
signal handlers, aliasing outside the calling convention, other machine
targets, or residual data in registers or stack spills.

## Negative controls

Use disposable copies. Change the last rotation in `g4_mix` from 7 to 6.
`--only core` must fail the G postcondition with a counterexample. Separately
change the early exit in `Blake3.update` from `len == 0` to `len <= 1`.
The generated `Schedule.Begin` must fail to prove the input is unchanged.
A failure to build or locate a tool is inconclusive. Keep the standard
library tests and known-answer checks independent of these proofs.

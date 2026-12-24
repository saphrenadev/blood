# BLAKE3 compression equivalence

This verification target uses the compiler's LLVM export and SAW. The harness
only makes the private functions reachable. Its sample input imposes no
restriction on the symbolic inputs to the proofs.

## Run on x86-64 Linux

Use Blood v0.0.19, LLVM 18 (the version-suffixed Debian tools), and
[SAW 1.6 with solvers](https://github.com/GaloisInc/saw-script/releases/tag/v1.6).
Put the Blood executable and SAW distribution's bin directory on PATH, including
its Z3 4.8.14. From the repository root run

```sh
set -eu
work=$(mktemp -d)
(cd tools/verify/blake3 && blood build --dev verify_blake3.main -o "$work/verify-blake3")
"$work/verify-blake3" > "$work/report" 2>&1 || { cat "$work/report"; exit 1; }
cat "$work/report"
```

The driver stages the checkout's standard library and harness in a fresh private
directory with the sealed standard store disabled. It links the emitted modules
except the separate runtime, extracts both call graphs, then uses LLVM SROA,
scalarization, early common subexpression elimination and dead code elimination.
This removes intermediate poison values that SAW 1.6 cannot evaluate directly.
The log includes SHA-256 hashes and SAW's summary. A missing symbol, a failed
obligation, a solver timeout or a missing success message fails the command.
The mangled symbols in verify.saw pin the entry points. Review any change in
their signatures and calling convention before updating them.

## What the proof covers

1. [Blake3.cry](Blake3.cry) models the [reference compression algorithm](https://github.com/BLAKE3-team/BLAKE3/blob/master/reference_impl/reference_impl.rs)
   with scalar column and diagonal calls and an iterated message permutation.
   SAW checks two official [XOF vectors](https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json)
   and proves G agrees for every input with 34-bit sums reduced to 32 bits
   and rotations expressed as shifts and bitwise OR.
2. [verify.saw](verify.saw) proves that the compiled g4_mix updates four lanes
   exactly as four scalar G calls. It also checks the read-only message inputs
   and the return value.
3. SAW uses that proved contract for each call in the seven rounds. Leaving G
   uninterpreted during this step checks the wiring without expanding its
   arithmetic. For every 256-bit chaining value, 512-bit block, 64-bit counter
   and two 32-bit length and flags words, compress_core returns all 16 specified
   words and compress_cv returns the first eight. Both preserve their inputs.
   Buffers are distinct, valid and aligned as required by the LLVM signatures.

To check the failure path, use a disposable copy of the checkout, change the
last rotation in g4_mix from 7 to 6 and rerun the driver. Require a failed
g4_mix postcondition and a nonzero exit. A build error alone is inconclusive.

## Trust boundary

This follows the implementation-to-model part of
[Apple's corecrypto approach](https://security.apple.com/blog/formal-verification-corecrypto).
The scalar algorithm is a human transcription. The arithmetic lemma covers G
only. We trust LLVM normalization, SAW, Cryptol and Z3. This result applies to
the normalized bitcode identified in each run. It does not establish correctness
of final machine code, byte packing, streaming, tree reduction, parallel chunk
kernels, mode selection or arbitrary-length XOF output. It establishes neither
timing properties nor cryptographic security. Keep running the standard library
tests and the separate constant-time checks.

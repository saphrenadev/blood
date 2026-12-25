# BLAKE3 in the release executable

This check runs the final x86-64 instructions of `std.hash` on unknown input
and compares every output byte with the BLAKE3 definition. The executable is
an ordinary `--release` build for Blood's default CPU, x86-64-v3 with AVX2.
The compiler, LLVM and the linker are therefore not trusted for the cases
listed here.

[machine.py](machine.py) lifts each instruction with Valgrind's lifter
(pyvex) and executes it over the terms in [terms.py](terms.py). Every key and
message byte is a separate unknown. Lengths and addresses are concrete.
[spec.py](spec.py) builds the hash from the recursive tree definition over
the same terms. A case passes only when each output byte is the same term, so
it holds for all keys and messages of that length.

A branch, address, shift amount or library call that depends on an unknown
byte stops the case with an error. A passing case therefore also shows
constant-time control flow and memory access for that build and length.

## Run

Use a Linux host with Blood 0.0.19, Python 3, `pyvex` 10.0.10,
`pyelftools` 0.33 and GDB. Add `tools/verify/blake3/machine/harness` to the
members in `workspace.blood` of a disposable copy.

```sh
BLOOD_STD_STORE=0 blood build --release --symbols --export-rt b3machine.main -o b3m && ./b3m
cd tools/verify/blake3/machine
python3 test_terms.py
python3 prove.py ../../../../b3m --jobs 4 hash:0-1024 keyed:0-1024 derive:0-1024
python3 prove.py ../../../../b3m --mutate 150 --jobs 4 keyed:65,1025 hash:64 derive:100 stream:100/3/131 > mutants.txt
MUTANTS=mutants.txt gdb -q -batch -x native_mutants.py ../../../../b3m
gdb -q -batch -x native.py ../../../../b3m
```

A 32 KiB case needs about 2.5 GB of memory per job.

## Bytes left in memory

Each passing case prints how many bytes outside the caller's buffers still
hold raw key, raw message, or a value computed from them. The digest itself
is not counted. Registers are not examined.

**Keyed hashing of more than 2,048 bytes leaves the whole key on the stack.**
[native.py](native.py) finds the same number of key bytes on the real CPU.

| Call | Raw key bytes left | Raw message bytes left | Computed bytes left |
| --- | --- | --- | --- |
| `blake3_keyed`, 0–1,024 bytes | 0 | up to 16 | 0 |
| `blake3_keyed`, 1,025–2,048 bytes | 0 | up to 16 | 32 |
| `blake3_keyed`, above 2,048 bytes | 32–136 | up to 352 | 104–1,596 |
| `blake3_derive_key`, 0–2,048 bytes | not secret | up to 16 | up to 32 |
| `blake3_derive_key`, above 2,048 bytes | not secret | up to 352 | 104–1,596 |
| `Blake3.keyed` then `volatile_zero` | 72 in four of 83 cases, 32 in one (1,500 bytes in, empty output), otherwise 0 | up to 288 | up to 868 |

For derived keys the message is the secret material. Unkeyed `blake3` does
not wipe its scratch, by design.

At 4,096 bytes the cause is in the source. `compress_4chunks_x4` passes
`splat_key_x4(key)` as an unnamed temporary of 128 bytes, which no later
statement can wipe. In `root_into` the compiler keeps 32 key bytes in a stack
slot, although its comment says that no copy of the key is staged there. The
standard library documents wiping as best-effort for backend spill slots.

## Results

3,386 cases pass and none fail.

| Entry | Lengths |
| --- | --- |
| `hash`, `keyed`, `derive` | Every length 0–1,024. From 1,025 to 2,048, every block boundary and one byte either side. 27 larger sizes up to 32,769 around the 4-, 8- and 16-lane batches. |
| `stream` | 83 combinations of length, split point and output length, up to 18,433 bytes of input and 2,048 bytes of output. |

`--mutate 150` on five cases flips 750 random bits in executed library
instructions. The proof rejects 662. For the 88 it accepts,
[native_mutants.py](native_mutants.py) runs the changed program on the CPU
with 20 random inputs each. 87 give the original hash. One is an encoding
that only 32-bit mode allows, which the lifter decodes anyway. Every
instruction executed from the unchanged program was compared with `objdump`
at representative sizes and none differs in address or length.

## What is trusted

- Valgrind's description of each instruction, the executor, the
  normalization rules and `spec.py`. The rules are tested against integer
  arithmetic. The specification matches the official vectors. Each case is
  also evaluated on one random input after normalization.
- The models of `memcpy`, `memmove` and `memset`.
- The harness, which calls the public functions from one thread with valid,
  distinct buffers.

Lengths, split points and output lengths are the ones listed. Other lengths
rest on the length-independent proof in the [parent directory](../README.md).
Other CPU settings produce other instructions and need their own run.

"""Prove that BLAKE3's compiled x86-64 code computes the specified hash.

Usage: prove.py ELF [--jobs N] [--shard K/N] [--mutate N] CASE...
CASE is ENTRY:LENGTHS, for example hash:0-2048,4096. A stream case is
stream:LENGTH/SPLIT/OUTPUT. Every message and key byte stays unknown.

Each result also counts the bytes left in memory that hold raw key, raw
message, or a value computed from them that is not part of the output.
call= and exit= give the same three counts for registers, after the last
library call and after the entry point returns.
--mutate flips N random bits in executed library instructions instead, and
reports how many of the changed programs the proof rejects.
"""
import collections
import concurrent.futures
import multiprocessing
import random
import sys
import time

import pyvex

import spec
import terms
from machine import ARCH, Machine
from terms import Unsupported

KEY, MSG, OUT = 0x10000000, 0x11000000, 0x12000000
CONTEXT = b"BLAKE3 2019-12-27 16:29:52 test vectors context"
elf = None


def cases(args):
    for a in args:
        entry, ranges = a.split(":")
        for r in ranges.split(","):
            if entry == "stream":
                n, s, o = map(int, r.split("/"))
                yield entry, n, s, o
            else:
                lo, _, hi = r.partition("-")
                for n in range(int(lo), int(hi or lo) + 1):
                    yield entry, n, 0, 32


def execute(case, key, msg, patch=None):
    entry, n, split, olen = case
    m = Machine(elf)
    if patch:
        at, bit = patch
        m.write(at, (m.pages[at >> 12][at & 4095] ^ 1 << bit,))
        m.wrote.clear()
    for at, data, size in ((KEY, key, 32), (MSG, msg, n), (OUT, [0] * olen, olen)):
        m.map(at, max(size, 1), None)
        m.write(at, tuple(data))
    args = {"hash": [MSG, n, OUT, 32], "derive": [MSG, n, OUT, 32], "keyed": [KEY, 32, MSG, n, OUT, 32],
            "stream": [KEY, 32, MSG, n, split, OUT, olen]}[entry]
    if m.call("b3m_" + entry, args) != 1:
        raise Unsupported("entry point refused its arguments")
    got = m.read(OUT, olen) if olen else ()
    return m, got if type(got) is tuple else tuple(got.to_bytes(olen, "little"))


def expected(case, key, msg):
    entry, _, _, olen = case
    if entry == "hash":
        return tuple(spec.plain(msg))
    if entry == "derive":
        return tuple(spec.derive(CONTEXT, msg))
    return tuple(spec.keyed(key, msg, olen))


def kind(b, public, memo):
    """What a leftover byte reveals: a raw input name, "derived" or None."""
    if type(b) is not tuple or b in public:
        return None
    if type(b[0]) is not terms.Node:
        return None if b[0] == "undef" else b[0]
    return "derived" if terms.atoms_of(b, memo) - {"undef"} else None


def in_registers(m, out):
    """Input-dependent register bytes after the last library call, then at exit."""
    public, memo = set(out), {}
    found = []
    for file in (m.returns[-2] if len(m.returns) > 1 else m.returns[-1], m.returns[-1]):
        found.append({(r, i): kind(b, public, memo) for r, v in Machine.registers(file).items() for i, b in enumerate(v)
                      if kind(b, public, memo)})
    return found


def residue(m, out):
    """Input-dependent bytes left outside the caller's buffers, by address."""
    memo, found, public = {}, {}, set(out)
    for p in m.wrote:
        at = p << 12
        if KEY <= at < OUT + (1 << 24):
            continue
        for i, b in enumerate(m.pages[p]):
            what = kind(b, public, memo)
            if what:
                found[at + i] = what
    return found


def prove(case, patch=None):
    terms.table.clear()
    terms.nodes.clear()
    start = time.time()
    key = [("key", i) for i in range(32)]
    msg = [("msg", i) for i in range(case[1])]
    try:
        m, got = execute(case, key, msg, patch)
        want = expected(case, key, msg)
        if got != want:
            bad = sum(a != b for a, b in zip(got, want))
            return case, f"MISMATCH in {bad} of {len(want)} output bytes", 0, {}, time.time() - start
        # Check the normalization itself on one random assignment.
        rng = random.Random(repr(case))
        k, d = [rng.randrange(256) for _ in key], [rng.randrange(256) for _ in msg]
        atoms = {("key", i): v for i, v in enumerate(k)} | {("msg", i): v for i, v in enumerate(d)}
        if terms.evaluate(got, atoms) != bytes(expected(case, k, d)):
            return case, "NORMALIZATION ERROR", 0, {}, time.time() - start
        left = dict(collections.Counter(residue(m, got).values()))
        for where, regs in zip(("call", "exit"), in_registers(m, got)):
            for what in regs.values():
                left[f"{where}-{what}"] = left.get(f"{where}-{what}", 0) + 1
        return case, "ok", m.steps, left, time.time() - start
    except Unsupported as x:
        return case, f"UNSUPPORTED {x}", 0, {}, time.time() - start


def library_code(case):
    """Address and length of each std.hash instruction the case executes."""
    Machine.blocks.clear()
    if prove(case)[1] != "ok":
        sys.exit(f"{case} must pass before it is mutated")
    m = Machine(elf)
    names = sorted((v, n) for n, v in m.syms.items() if n)
    out = {}
    for at in Machine.blocks:
        owner = max((s for s in names if s[0] <= at), default=(0, ""))[1]
        if "std.hash." not in owner:
            continue
        code = m.pages[at >> 12][at & 4095:] + (m.pages.get((at >> 12) + 1) or [])
        for s in pyvex.lift(bytes(code[:800]), at, ARCH, opt_level=1).statements:
            if s.tag == "Ist_IMark":
                out[s.addr] = s.len
    return sorted(out.items())


def mutant(job):
    case, patch, limit = job
    Machine.blocks.clear()
    Machine.limit = limit
    try:
        return patch, prove(case, patch)[1]
    except Exception as x:          # malformed code may break the lifter itself
        return patch, f"LIFTER {type(x).__name__}"


def spread(jobs, fn, work):
    """Results as they finish. A worker that dies raises instead of hanging."""
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for f in concurrent.futures.as_completed([pool.submit(fn, w) for w in work]):
            yield f.result()


def main():
    global elf
    multiprocessing.set_start_method("fork")
    args = sys.argv[1:]
    elf = args.pop(0)
    jobs, k, n, mutate = 1, 1, 1, 0
    while args and args[0].startswith("--"):
        o = args.pop(0)
        if o == "--jobs":
            jobs = int(args.pop(0))
        elif o == "--shard":
            k, n = map(int, args.pop(0).split("/"))
        elif o == "--mutate":
            mutate = int(args.pop(0))
        else:
            sys.exit(__doc__)
    todo = [c for i, c in enumerate(cases(args)) if i % n == k - 1]
    todo.sort(key=lambda c: -c[1])
    if not todo:
        sys.exit("no cases")
    if mutate:
        for case in todo:
            code, steps = library_code(case), prove(case)[2]
            rng = random.Random(repr(case))
            work = []
            for _ in range(mutate):
                at, size = rng.choice(code)
                work.append((case, (at + rng.randrange(size), rng.randrange(8)), 4 * steps))
            kinds, kept = collections.Counter(), []
            for patch, verdict in spread(jobs, mutant, work):
                kinds[verdict.split()[0]] += 1
                if verdict == "ok":
                    kept.append(f"{patch[0]:#x}.{patch[1]}")
            print("mutants", *case, dict(kinds), "accepted:", *sorted(kept), flush=True)
        return
    failed, steps = 0, 0
    for case, verdict, count, left, took in spread(jobs, prove, todo):
        steps += count
        if verdict == "ok":
            print("ok", *case, f"instructions={count}",
                  *(f"{x}={left.get(x, 0)}" for x in ("key", "msg", "derived")),
                  *(w + "=" + "/".join(str(left.get(w + "-" + x, 0)) for x in ("key", "msg", "derived"))
                    for w in ("call", "exit")), f"{took:.1f}s", flush=True)
        else:
            failed += 1
            print("FAIL", *case, verdict, flush=True)
    print(f"{len(todo) - failed} proved, {failed} failed, {steps} instructions executed")
    sys.exit(failed != 0)


if __name__ == "__main__":
    main()

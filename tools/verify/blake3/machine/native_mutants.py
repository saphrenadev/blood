"""Run the changes that prove.py --mutate accepted on the real CPU.

Run inside GDB with the report's path in MUTANTS:
MUTANTS=report gdb -q -batch -x native_mutants.py ELF
An accepted change must leave the output unchanged at its length. The CPU may
also reject it as an invalid encoding, because the lifter ignores some
reserved bits.
"""
import os
import random

import gdb

TRIALS, BASE = 20, 0x400000
inf = None


def number(x):
    return int(gdb.parse_and_eval(x))


def run(top, case, key, msg):
    entry, n, split, olen = case
    fn, data = number(f"(unsigned long)&b3m_{entry}"), top - 0x30000
    out = data + 0x100
    message = data + 0x4000
    for at, b in ((data, key), (out, bytes(olen)), (message, msg)):
        inf.write_memory(at, b)
    back = fn - 1
    old = bytes(inf.read_memory(back, 1))
    inf.write_memory(back, b"\xcc")
    inf.write_memory(top - 8, back.to_bytes(8, "little") + olen.to_bytes(8, "little"))
    args = {"hash": (message, n, out, 32), "derive": (message, n, out, 32), "keyed": (data, 32, message, n, out, 32),
            "stream": (data, 32, message, n, split, out)}[entry]
    gdb.execute(f"set $rsp={top - 8}")
    for r, v in zip(("rdi", "rsi", "rdx", "rcx", "r8", "r9"), args):
        gdb.execute(f"set ${r}={v}")
    gdb.execute(f"set $rip={fn}")
    gdb.execute("continue", to_string=True)
    ok = number("$rip") == fn and number("$rax") == 1
    inf.write_memory(back, old)
    return bytes(inf.read_memory(out, olen)) if ok else None


for command in ("set pagination off", "set confirm off", "set language c", "handle SIGILL SIGSEGV SIGBUS SIGFPE stop nopass",
                "break main", "run"):
    gdb.execute(command, to_string=True)
inf = gdb.selected_inferior()
high = number("$rsp") - 0x20000 & ~0xFFF
load = int(next(x for x in open(f"/proc/{inf.pid}/maps") if "/" in x).split("-")[0], 16)
rng, checked, wrong, faults = random.Random(1), 0, 0, 0
for line in open(os.environ["MUTANTS"]):
    head, _, accepted = line.partition("accepted:")
    entry, *sizes = head.split()[1:5]
    case = (entry, *map(int, sizes))
    for item in accepted.split():
        at, bit = item.split(".")
        at = int(at, 16) - BASE + load
        same = fault = 0
        for _ in range(TRIALS):
            key, msg = rng.randbytes(32), rng.randbytes(case[1])
            good = run(high, case, key, msg)
            byte = bytes(inf.read_memory(at, 1))
            inf.write_memory(at, bytes([byte[0] ^ 1 << int(bit)]))
            changed = run(high, case, key, msg)
            inf.write_memory(at, byte)
            if good is None:
                raise gdb.GdbError("the unchanged program did not return")
            same += good == changed
            fault += changed is None
        checked += 1
        if fault == TRIALS:
            faults += 1
            print("FAULT", *case, item)
        elif same != TRIALS:
            wrong += 1
            print("DIFFERENT", *case, item, f"{same}/{TRIALS}")
print(f"{checked} accepted changes run, {wrong} changed the output, {faults} are not valid instructions")
gdb.execute("kill", to_string=True)

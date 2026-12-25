"""Count key words that a keyed hash leaves on the real stack.

Run inside GDB: gdb -q -batch -x native.py ELF
This uses the CPU and shares nothing with the symbolic executor. Counts are
in bytes and should equal the key= column that prove.py prints.
"""
import gdb

SIZES = (0, 64, 1024, 1025, 2048, 2049, 4096, 4097, 8192, 8193, 16384, 16385)
KEY = bytes((37 * i + 129) & 255 for i in range(32))
WORDS = [KEY[i:i + 4] for i in range(0, 32, 4)]
STACK = 0x10000


def number(x):
    return int(gdb.parse_and_eval(x))


def leftover(top, n):
    entry, low = number("(unsigned long)&b3m_keyed"), top - STACK
    data = low - 0x20000
    inf = gdb.selected_inferior()
    for at, b in ((low, bytes(STACK)), (data, KEY), (data + 0x100, bytes(32)), (data + 0x1000, bytes(n))):
        inf.write_memory(at, b)
    back = entry - 1                # padding before the function
    old = bytes(inf.read_memory(back, 1))
    inf.write_memory(back, b"\xcc")
    inf.write_memory(top - 8, back.to_bytes(8, "little"))
    for r, v in (("rsp", top - 8), ("rdi", data), ("rsi", 32), ("rdx", data + 0x1000), ("rcx", n),
                 ("r8", data + 0x100), ("r9", 32), ("rip", entry)):
        gdb.execute(f"set ${r}={v}")
    gdb.execute("continue", to_string=True)
    if number("$rip") != entry or number("$rax") != 1:
        raise gdb.GdbError(f"length {n} did not return normally")
    inf.write_memory(back, old)
    stack = bytes(inf.read_memory(low, STACK))
    found = [WORDS.index(stack[i:i + 4]) for i in range(0, STACK, 4) if stack[i:i + 4] in WORDS]
    return 4 * len(found), len(set(found))


for command in ("set pagination off", "set confirm off", "set language c", "break main", "run"):
    gdb.execute(command, to_string=True)
high = number("$rsp") - 0x20000 & ~0xFFF
for size in SIZES:
    count, distinct = leftover(high, size)
    print(f"keyed {size}: key={count} bytes, {distinct} of 8 key words present")
gdb.execute("kill", to_string=True)

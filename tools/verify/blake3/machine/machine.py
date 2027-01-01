"""Execute x86-64 code from an ELF file over terms, using Valgrind's lifter.

Control flow and addresses must be concrete. An unknown branch, address,
instruction or library call stops the run, so a completed run covers every
value of the unknown bytes.
"""
import re

import archinfo
import pyvex
from elftools.elf.elffile import ELFFile

import terms as T
from terms import Unsupported

BASE, STACK, TLS, STUBS, RET = 0x400000, 0x7FFF0000000, 0x20000000, 0x30000000, 0x3FFFFFF0
STACK_SIZE = 1 << 21
ARCH = archinfo.ArchAMD64()
SIZE = {"Ity_I1": 1, "Ity_I8": 1, "Ity_I16": 2, "Ity_I32": 4, "Ity_I64": 8, "Ity_I128": 16,
        "Ity_V128": 16, "Ity_V256": 32, "Ity_F64": 8, "Ity_F32": 4}
REG = {n: ARCH.registers[n][0] for n in
       ("rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
        "fs", "d")}


def raw(v, n):
    return tuple(v.to_bytes(n, "little")) if type(v) is int else v


def pack(b):
    for x in b:
        if type(x) is not int:
            return tuple(b)
    return int.from_bytes(bytes(b), "little")


def known(v, what):
    if type(v) is not int:
        raise Unsupported(f"{what} depends on unknown data")
    return v


def lanes(v, n):
    b = raw(v, n)
    return [T.word(b[i:i + 4]) for i in range(0, n, 4)]


def join(ws):
    out = ()
    for w in ws:
        out += tuple(T.split(w))
    return pack(out)


def signed(v, bits):
    return v - (1 << bits) if v >> bits - 1 else v


def flags(op, d1, d2, nd):
    """Carry, zero, sign, overflow for VEX's lazily evaluated flags."""
    if op == 0:
        return d1 & 1, d1 >> 6 & 1, d1 >> 7 & 1, d1 >> 11 & 1
    kind, size = (op - 1) // 4, 8 << (op - 1) % 4
    m, top = (1 << size) - 1, 1 << size - 1
    a, b = d1 & m, d2 & m
    if kind == 0:      # add
        r = a + b & m
        c, o = r < a, (a ^ r) & (b ^ r) & top
    elif kind == 1:    # sub
        r = a - b & m
        c, o = a < b, (a ^ b) & (a ^ r) & top
    elif kind in (2, 3):  # add and subtract with carry
        old = nd & 1
        b ^= old
        r = (a + b + old if kind == 2 else a - b - old) & m
        c = (r <= a if old else r < a) if kind == 2 else (a <= b if old else a < b)
        o = ((a ^ r) & (b ^ r) if kind == 2 else (a ^ b) & (a ^ r)) & top
    elif kind == 4:    # logic
        r, c, o = a, 0, 0
    elif kind == 5:    # inc
        r, c, o = a, nd & 1, a == top
    elif kind == 6:    # dec
        r, c, o = a, nd & 1, a == top - 1
    elif kind == 7:    # shl
        r, c, o = a, b >> size - 1 & 1, (a ^ b) & top
    elif kind == 8:    # shr
        r, c, o = a, b & 1, (a ^ b) & top
    else:
        raise Unsupported(f"flag operation {op}")
    return int(bool(c)), int(r == 0), int(bool(r & top)), int(bool(o))


def condition(cond, f):
    c, z, s, o = f
    v = {0: o, 1: c, 2: z, 3: c | z, 4: s, 6: s ^ o, 7: (s ^ o) | z}.get(cond >> 1)
    if v is None:
        raise Unsupported(f"condition {cond}")
    return v ^ (cond & 1)


def compile_op(op):
    """A function of the operand values for one VEX operation."""
    m = re.fullmatch(r"(Add|Sub|Mul|And|Or|Xor)(8|16|32|64)", op)
    if m:
        k, n = m[1], int(m[2])
        mask = (1 << n) - 1
        fn = {"Add": lambda a, b: a + b & mask, "Sub": lambda a, b: a - b & mask, "Mul": lambda a, b: a * b & mask,
              "And": lambda a, b: a & b, "Or": lambda a, b: a | b, "Xor": lambda a, b: a ^ b}[k]

        def f(a, b):
            if type(a) is int and type(b) is int:
                return fn(a, b)
            z = n // 8
            pad = (0,) * (-z % 4)
            x, y = lanes(raw(a, z) + pad, z + len(pad)), lanes(raw(b, z) + pad, z + len(pad))
            if k == "Add" and n == 32:
                return join([T.add(x[0], y[0])])
            if k in ("And", "Or", "Xor"):
                g = {"And": T.and_, "Or": T.or_, "Xor": T.xor}[k]
                return pack(raw(join(map(g, x, y)), z + len(pad))[:z])
            raise Unsupported(f"{op} on unknown data")
        return f
    m = re.fullmatch(r"(Shl|Shr|Sar)(8|16|32|64)", op)
    if m:
        k, n = m[1], int(m[2])

        def f(a, s):
            known(s, "shift amount")
            if type(a) is int:
                if k == "Shl":
                    return (a << s) & (1 << n) - 1
                return a >> s if k == "Shr" else signed(a, n) >> s & (1 << n) - 1
            if n == 32 and k != "Sar":
                return join([(T.shl if k == "Shl" else T.shr)(T.word(a), s)])
            if s % 8 == 0 and k != "Sar":
                q, z = s // 8, n // 8
                return pack(((0,) * q + a)[:z] if k == "Shl" else a[q:] + (0,) * q)
            raise Unsupported(f"{op} by {s} on unknown data")
        return f
    m = re.fullmatch(r"(?:Exp|Cas)?Cmp(EQ|NE|LT|LE|F64)(8|16|32|64)([SU]?)", op)
    if m:
        k, n, s = m[1], int(m[2]), m[3] == "S"

        def f(a, b):
            if type(a) is not int or type(b) is not int:
                raise Unsupported("comparison of unknown data")
            if s:
                a, b = signed(a, n), signed(b, n)
            return int({"EQ": a == b, "NE": a != b, "LT": a < b, "LE": a <= b}[k])
        return f
    m = re.fullmatch(r"(1|8|16|32|64)([US])to(8|16|32|64|V128)", op)
    if m:
        a0, s = int(m[1]), m[2] == "S"
        b0 = 128 if m[3] == "V128" else int(m[3])

        def f(a):
            if type(a) is int:
                return signed(a, a0) & (1 << b0) - 1 if s else a
            if s:
                raise Unsupported(f"{op} on unknown data")
            return a + (0,) * ((b0 - a0) // 8)
        return f
    m = re.fullmatch(r"(64|32|16|128)(HI)?to(1|8|16|32|64)", op)
    if m:
        a0, hi, b0 = int(m[1]), m[2], int(m[3])
        if b0 == 1:
            return lambda a: known(a, "condition bit") & 1
        q = b0 // 8 if hi else 0
        return lambda a: a >> 8 * q & (1 << b0) - 1 if type(a) is int else pack(a[q:q + b0 // 8])
    m = re.fullmatch(r"(8|16|32|64)HLto(16|32|64|128|V128)", op)
    if m:
        n = int(m[1]) // 8
        return lambda h, l: pack(raw(l, n) + raw(h, n))
    if op == "V128HLtoV256":
        return lambda h, l: pack(raw(l, 16) + raw(h, 16))
    if op == "64x4toV256":
        return lambda d, c, b, a: pack(raw(a, 8) + raw(b, 8) + raw(c, 8) + raw(d, 8))
    m = re.fullmatch(r"V(128|256)(HI)?to(64|32|V128)(?:_(\d))?", op)
    if m:
        z, n = int(m[1]) // 8, 16 if m[3] == "V128" else int(m[3]) // 8
        q = n * (1 if m[2] else int(m[4] or 0))
        return lambda a: pack(raw(a, z)[q:q + n])
    m = re.fullmatch(r"SetV128lo(32|64)", op)
    if m:
        n = int(m[1]) // 8
        return lambda a, b: pack(raw(b, n) + raw(a, 16)[n:])
    m = re.fullmatch(r"(And|Or|Xor)V(128|256)", op)
    if m:
        z, g = int(m[2]) // 8, {"And": T.and_, "Or": T.or_, "Xor": T.xor}[m[1]]
        c = {"And": int.__and__, "Or": int.__or__, "Xor": int.__xor__}[m[1]]

        def f(a, b):
            if type(a) is int and type(b) is int:
                return c(a, b)
            return join(map(g, lanes(a, z), lanes(b, z)))
        return f
    m = re.fullmatch(r"NotV(128|256)", op) or re.fullmatch(r"Not(1|8|16|32|64)", op)
    if m:
        full = (1 << int(m[1])) - 1
        return lambda a: known(a, "complement") ^ full
    m = re.fullmatch(r"(Add|Sub)(8|16|32|64)x(\d+)", op)
    if m:
        k, n, c = m[1], int(m[2]), int(m[3])
        z = n * c // 8

        def f(a, b):
            if type(a) is int and type(b) is int:
                mask, r = (1 << n) - 1, 0
                for i in range(0, n * c, n):
                    x, y = a >> i & mask, b >> i & mask
                    r |= (x + y if k == "Add" else x - y) % (mask + 1) << i
                return r
            if k == "Add" and n == 32:
                return join(map(T.add, lanes(a, z), lanes(b, z)))
            raise Unsupported(f"{op} on unknown data")
        return f
    m = re.fullmatch(r"(Shl|Shr|Sar)N(32|64)x(\d+)", op)
    if m:
        k, n, c = m[1], int(m[2]), int(m[3])
        one = compile_op(f"{k}{n}")

        def f(a, s):
            b, w, out = raw(a, n * c // 8), n // 8, ()
            if k == "Sar":
                s = min(s, n - 1)
            for i in range(0, len(b), w):
                out += raw(one(pack(b[i:i + w]), s) if s < n else 0, w)
            return pack(out)
        return f
    m = re.fullmatch(r"(Shl|Shr)V128", op)
    if m:
        k = m[1]

        def f(a, s):
            q, b = known(s, "shift") // 8, raw(a, 16)
            if s % 8:
                raise Unsupported(op)
            return pack(((0,) * q + b)[:16] if k == "Shl" else b[q:] + (0,) * q)
        return f
    m = re.fullmatch(r"Interleave(LO|HI)(8|16|32|64)x(\d+)", op)
    if m and int(m[2]) * int(m[3]) == 128:
        n, half = int(m[2]) // 8, 8 if m[1] == "HI" else 0

        def f(h, l):
            h, l, out = raw(h, 16), raw(l, 16), ()
            for i in range(half, half + 8, n):
                out += l[i:i + n] + h[i:i + n]
            return pack(out)
        return f
    if op == "Perm32x8":
        def f(a, s):
            b, s = raw(a, 32), known(s, "permutation")
            out = ()
            for i in range(8):
                q = 4 * (s >> 32 * i & 7)
                out += b[q:q + 4]
            return pack(out)
        return f
    if op in ("Perm8x16", "PermOrZero8x16"):
        zero = op == "PermOrZero8x16"

        def f(a, s):
            b, s = raw(a, 16), raw(known(s, "permutation"), 16)
            return pack([0 if zero and i & 128 else b[i & 15] for i in s])
        return f
    m = re.fullmatch(r"Cmp(EQ|GT)(8|16|32|64)([SU]?)x(\d+)", op)
    if m:
        n, c, eq, s = int(m[2]), int(m[4]), m[1] == "EQ", m[3] == "S"

        def f(a, b):
            known(a, "vector comparison"), known(b, "vector comparison")
            mask, r = (1 << n) - 1, 0
            for i in range(0, n * c, n):
                x, y = a >> i & mask, b >> i & mask
                if s:
                    x, y = signed(x, n), signed(y, n)
                r |= (mask if (x == y if eq else x > y) else 0) << i
            return r
        return f
    if op in ("GetMSBs8x16", "GetMSBs8x32"):
        z = int(op[-2:])
        return lambda a: sum((x >> 7) << i for i, x in enumerate(raw(known(a, "mask"), z)))
    m = re.fullmatch(r"(Ctz|Clz)(?:Nat)?(32|64)", op)
    if m:
        n = int(m[2])
        if m[1] == "Ctz":
            return lambda a: (known(a, "ctz") & -a).bit_length() - 1 if a else n
        return lambda a: n - known(a, "clz").bit_length()
    if op == "MullU64":
        return lambda a, b: known(a, "product") * known(b, "product")
    raise Unsupported(f"operation {op}")


class Machine:
    blocks = {}
    ops = {}
    limit = 50_000_000

    def __init__(self, path):
        self.pages, self.steps, self.wrote = {}, 0, set()
        with open(path, "rb") as fh:
            elf = ELFFile(fh)
            self.sizes = {s["st_value"] + BASE: s["st_size"] for s in elf.get_section_by_name(".symtab").iter_symbols()
                          if s["st_info"]["type"] == "STT_FUNC"}
            self.syms = {s.name: s["st_value"] + BASE for s in elf.get_section_by_name(".symtab").iter_symbols()
                         if s["st_shndx"] != "SHN_UNDEF"}
            tls = None
            for seg in elf.iter_segments():
                if seg["p_type"] == "PT_LOAD":
                    data = seg.data()
                    self.map(BASE + seg["p_vaddr"], seg["p_memsz"], 0)
                    self.write(BASE + seg["p_vaddr"], tuple(data))
                elif seg["p_type"] == "PT_TLS":
                    tls = seg
            self.stubs = {}
            for sec in elf.iter_sections():
                if sec["sh_type"] != "SHT_RELA":
                    continue
                names = elf.get_section(sec["sh_link"])
                for r in sec.iter_relocations():
                    kind, at = r["r_info_type"], BASE + r["r_offset"]
                    if kind == 8:                       # RELATIVE
                        v = BASE + r["r_addend"]
                    elif kind in (1, 6, 7):             # 64, GLOB_DAT, JUMP_SLOT
                        s = names.get_symbol(r["r_info_sym"])
                        if s["st_shndx"] != "SHN_UNDEF":
                            v = BASE + s["st_value"] + (r["r_addend"] if kind == 1 else 0)
                        else:
                            v = STUBS + 16 * len(self.stubs)
                            self.stubs[v] = s.name
                    else:
                        continue
                    self.write(at, raw(v, 8))
            self.map(TLS - 0x10000, 0x20000, 0)
            if tls:
                size = tls["p_memsz"] + -tls["p_memsz"] % max(tls["p_align"], 1)
                self.write(TLS - size, tuple(tls.data()))
            self.write(TLS, raw(TLS, 8))
        self.map(STACK - STACK_SIZE, STACK_SIZE + 4096, None)
        self.wrote.clear()

    def map(self, at, n, fill):
        for p in range(at >> 12, (at + n - 1 >> 12) + 1):
            if p not in self.pages:
                self.pages[p] = [fill] * 4096

    def read(self, at, n):
        known(at, "load address")
        out, end = [], at + n
        while at < end:
            page, o = self.pages.get(at >> 12), at & 4095
            if page is None:
                raise Unsupported(f"load from unmapped {at:#x}")
            part = page[o:min(4096, o + end - at)]
            if None in part:
                part = [("undef", at + i) if x is None else x for i, x in enumerate(part)]
            out += part
            at += len(part)
        return pack(out)

    def write(self, at, b):
        known(at, "store address")
        i, n = 0, len(b)
        while i < n:
            page, o = self.pages.get(at + i >> 12), at + i & 4095
            if page is None:
                raise Unsupported(f"store to unmapped {at + i:#x}")
            k = min(4096 - o, n - i)
            page[o:o + k] = b[i:i + k]
            self.wrote.add(at + i >> 12)
            i += k

    # Registers live in one byte array, with undefined initial contents.
    def getreg(self, off, n):
        b = self.file[off:off + n]
        if None in b:
            b = [("undef", -1 - off - i) if x is None else x for i, x in enumerate(b)]
        return pack(b)

    def putreg(self, off, v, n):
        self.file[off:off + n] = raw(v, n)

    def expr(self, e):
        """Compile a VEX expression to a function of the block's temporaries.

        Compiled blocks are shared between runs, so the machine is passed in
        with the temporaries and never captured.
        """
        tag = e.tag
        if tag == "Iex_RdTmp":
            t = e.tmp
            return lambda tmp: tmp[t]
        if tag == "Iex_Const":
            c = e.con.value
            if type(c) is not int:
                raise Unsupported("floating constant")
            return lambda tmp: c
        if tag == "Iex_Get":
            off, n = e.offset, SIZE[e.ty]
            return lambda tmp: tmp["m"].getreg(off, n)
        if tag == "Iex_Load":
            a, n = self.expr(e.addr), SIZE[e.ty]
            return lambda tmp: tmp["m"].read(a(tmp), n)
        if tag == "Iex_ITE":
            c, x, y = map(self.expr, (e.cond, e.iftrue, e.iffalse))
            return lambda tmp: x(tmp) if known(c(tmp), "selection") else y(tmp)
        if tag in ("Iex_Unop", "Iex_Binop", "Iex_Triop", "Iex_Qop"):
            f = self.ops.get(e.op) or self.ops.setdefault(e.op, compile_op(e.op[4:]))
            a = [self.expr(x) for x in e.args]
            if len(a) == 1:
                a0 = a[0]
                return lambda tmp: f(a0(tmp))
            if len(a) == 2:
                a0, a1 = a
                return lambda tmp: f(a0(tmp), a1(tmp))
            return lambda tmp: f(*[x(tmp) for x in a])
        if tag == "Iex_CCall":
            name, a = e.cee.name, [self.expr(x) for x in e.args]

            def call(tmp):
                v = [known(x(tmp), "condition flags") for x in a]
                if name == "amd64g_calculate_condition":
                    return condition(v[0], flags(*v[1:]))
                if name == "amd64g_calculate_rflags_c":
                    return flags(*v)[0]
                raise Unsupported(name)
            return call
        raise Unsupported(tag)

    def lift(self, at):
        code = self.pages[at >> 12][at & 4095:] + (self.pages.get((at >> 12) + 1) or [])
        b = pyvex.lift(bytes(code[:800]), at, ARCH, opt_level=1)
        if b.jumpkind in ("Ijk_NoDecode", "Ijk_EmWarn") or not b.instructions:
            raise Unsupported(f"cannot decode {at:#x}")
        types, out = b.tyenv, []
        for s in b.statements:
            tag = s.tag
            if tag in ("Ist_IMark", "Ist_AbiHint", "Ist_NoOp", "Ist_MBE"):
                continue
            if tag == "Ist_WrTmp":
                e = self.guarded(s.data)
                out.append(("t", s.tmp, e))
            elif tag == "Ist_Put":
                n = SIZE[s.data.result_type(types)]
                out.append(("r", s.offset, self.guarded(s.data), n))
            elif tag == "Ist_Store":
                n = SIZE[s.data.result_type(types)]
                out.append(("s", self.expr(s.addr), self.guarded(s.data), n))
            elif tag == "Ist_Exit":
                out.append(("x", self.expr(s.guard), s.dst.value, s.jumpkind))
            else:
                out.append(("bad", f"{tag} at {at:#x}"))
        return out, self.expr(b.next), b.jumpkind, b.instructions

    def guarded(self, e):
        # Fail when an unsupported operation is reached, not when lifted.
        try:
            return self.expr(e)
        except Unsupported as x:
            msg = str(x)

            def stop(tmp):
                raise Unsupported(msg)
            return stop

    def call(self, name, args):
        self.file = [None] * 1200
        put = lambda r, v: self.putreg(REG[r], v, 8)
        put("fs", TLS)
        put("d", 1)
        sp = STACK - 0x1000 - 8     # as after a call from an aligned frame
        for i, v in enumerate(args[6:]):
            self.write(sp + 8 + 8 * i, raw(v, 8))
        self.write(sp, raw(RET, 8))
        put("rsp", sp)
        for r, v in zip(("rdi", "rsi", "rdx", "rcx", "r8", "r9"), args):
            put(r, v)
        at = self.syms[name]
        entry = range(at, at + self.sizes[at])
        self.returns = []           # registers after each call made by the entry point
        while at != RET:
            if at in self.stubs:
                at = self.library(self.stubs[at])
                continue
            blk = self.blocks.get(at)
            if blk is None:
                blk = self.lift(at)
                self.blocks[at] = blk
            stmts, nxt, kind, count = blk
            self.steps += count
            if self.steps > self.limit:
                raise Unsupported("instruction limit")
            tmp, jump = {"m": self}, None
            try:
                for s in stmts:
                    k = s[0]
                    if k == "t":
                        tmp[s[1]] = s[2](tmp)
                    elif k == "r":
                        self.putreg(s[1], s[2](tmp), s[3])
                    elif k == "s":
                        self.write(s[1](tmp), raw(s[2](tmp), s[3]))
                    elif k == "x":
                        if known(s[1](tmp), "branch"):
                            if s[3] != "Ijk_Boring":
                                raise Unsupported(s[3])
                            jump = s[2]
                            break
                    else:
                        raise Unsupported(s[1])
                if jump is None:
                    if kind not in ("Ijk_Boring", "Ijk_Call", "Ijk_Ret"):
                        raise Unsupported(kind)
                    jump = known(nxt(tmp), "jump target")
                    if kind == "Ijk_Ret" and (jump in entry or jump == RET):
                        self.returns.append(list(self.file))
            except Unsupported as x:
                raise Unsupported(f"{x} (block {at:#x})") from None
            at = jump
        if self.getreg(REG["rsp"], 8) != sp + 8:
            raise Unsupported("unbalanced stack")
        return self.getreg(REG["rax"], 8)

    @staticmethod
    def registers(file):
        """General and vector register bytes by name, without VEX's own state."""
        out = {}
        for r in ("rax", "rcx", "rdx", "rbx", "rsi", "rdi", "rbp", *(f"r{i}" for i in range(8, 16))):
            out[r] = file[REG[r]:REG[r] + 8]
        for i in range(16):
            at = ARCH.registers[f"ymm{i}"][0]
            out[f"ymm{i}"] = file[at:at + 32]
        return out

    def library(self, name):
        reg = lambda r: self.getreg(REG[r], 8)
        dst, a, n = known(reg("rdi"), "destination"), reg("rsi"), known(reg("rdx"), "length")
        if name in ("memcpy", "memmove"):
            if n:
                self.write(dst, raw(self.read(a, n), n))
        elif name == "memset":
            if n:
                self.write(dst, (raw(a, 8)[0],) * n)
        else:
            raise Unsupported(f"library call {name}")
        self.putreg(REG["rax"], dst, 8)
        sp = reg("rsp")
        self.putreg(REG["rsp"], sp + 8, 8)
        return self.read(sp, 8)

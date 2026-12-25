"""Hash-consed 32-bit terms with sound normalization.

A word is an int or a Node. A byte is an int, an atom (name, index), or
(Node, k), the k-th little-endian byte of a word. Equal objects denote equal
values for every assignment of the atoms. The converse is not needed: a
missed equality makes a proof fail.
"""
M = 0xffffffff


class Unsupported(Exception):
    pass


class Node:
    __slots__ = ("kind", "args", "id")

    def __repr__(self):
        return f"%{self.id}:{self.kind}"


table, nodes = {}, []


def intern(kind, args):
    key = (kind, args)
    n = table.get(key)
    if n is None:
        n = Node()
        n.kind, n.args, n.id = kind, args, len(nodes)
        table[key] = n
        nodes.append(n)
    return n


def word(b):
    """The word with these little-endian bytes."""
    b0 = b[0]
    if type(b0) is tuple and type(b0[0]) is Node:
        n, r = b0
        if b[1] == (n, r + 1 & 3) and b[2] == (n, r + 2 & 3) and b[3] == (n, r + 3 & 3):
            return rotr(n, 8 * r)
    if type(b0) is int and type(b[1]) is int and type(b[2]) is int and type(b[3]) is int:
        return b0 | b[1] << 8 | b[2] << 16 | b[3] << 24
    return intern("cat", tuple(b))


def split(w):
    if type(w) is int:
        return (w & 255, w >> 8 & 255, w >> 16 & 255, w >> 24)
    if w.kind == "cat":
        return w.args
    if w.kind == "rot" and w.args[1] % 8 == 0:
        n, r = w.args[0], w.args[1] // 8
        return ((n, r), (n, r + 1 & 3), (n, r + 2 & 3), (n, r + 3 & 3))
    return ((w, 0), (w, 1), (w, 2), (w, 3))


def add(*ws):
    """Sum modulo 2^32 as a constant plus a multiset of non-sum terms."""
    const, terms = 0, {}
    for w in ws:
        if type(w) is int:
            const += w
        elif w.kind == "add":
            const += w.args[0]
            for i, c in w.args[1]:
                terms[i] = terms.get(i, 0) + c
        else:
            terms[w.id] = terms.get(w.id, 0) + 1
    const &= M
    items = tuple(sorted((i, c & M) for i, c in terms.items() if c & M))
    if not items:
        return const
    if const == 0 and len(items) == 1 and items[0][1] == 1:
        return nodes[items[0][0]]
    return intern("add", (const, items))


def xor(*ws):
    const, terms = 0, set()
    for w in ws:
        if type(w) is int:
            const ^= w
        elif w.kind == "xor":
            const ^= w.args[0]
            terms ^= set(w.args[1])
        else:
            terms ^= {w.id}
    if not terms:
        return const
    if const == 0 and len(terms) == 1:
        return nodes[next(iter(terms))]
    # Merge terms that have no nonzero byte position in common.
    part = [nodes[i] for i in sorted(terms) if nodes[i].kind == "cat" and 0 in nodes[i].args]
    for i, x in enumerate(part):
        for y in part[i + 1:]:
            if all(a == 0 or b == 0 for a, b in zip(x.args, y.args)):
                both = word([b if a == 0 else a for a, b in zip(x.args, y.args)])
                return xor(const, both, *(nodes[j] for j in terms - {x.id, y.id}))
    return intern("xor", (const, tuple(sorted(terms))))


def zero(w, k):
    """Whether byte k of a word is certainly zero."""
    if type(w) is Node and w.kind == "xor":
        return split(w.args[0])[k] == 0 and all(zero(nodes[i], k) for i in w.args[1])
    return split(w)[k] == 0


def shl(w, n):
    if type(w) is int:
        return w << n & M if n < 32 else 0
    if n == 0:
        return w
    if n >= 32:
        return 0
    if n % 8 == 0:
        return word((0,) * (n // 8) + tuple(split(w))[:4 - n // 8])
    return intern("shl", (w, n))


def shr(w, n):
    if type(w) is int:
        return w >> n if n < 32 else 0
    if n == 0:
        return w
    if n >= 32:
        return 0
    if n % 8 == 0:
        return word(tuple(split(w))[n // 8:] + (0,) * (n // 8))
    return intern("shr", (w, n))


def rotr(w, n):
    """Rotations move inside exclusive-or and combine with each other."""
    n %= 32
    if type(w) is int:
        return (w >> n | w << 32 - n) & M
    if n == 0:
        return w
    if w.kind == "xor":
        done = table.get(("rotated", (w, n)))
        if done is None:
            done = xor(rotr(w.args[0], n), *(rotr(nodes[i], n) for i in w.args[1]))
            table["rotated", (w, n)] = done
        return done
    if w.kind == "rot":
        return rotr(w.args[0], n + w.args[1])
    if w.kind == "cat" and n >= 8:
        b = w.args
        return rotr(intern("cat", b[n // 8:] + b[:n // 8]), n % 8)
    return intern("rot", (w, n))


def or_(x, y):
    if type(x) is int and type(y) is int:
        return x | y
    if x is y or y == 0:
        return x
    if x == 0:
        return y
    if type(x) is Node and type(y) is Node:
        for l, r in ((x, y), (y, x)):
            if l.kind == "shl" and r.kind == "shr" and l.args[0] is r.args[0] and l.args[1] + r.args[1] == 32:
                return rotr(l.args[0], r.args[1])
    if any(type(w) is Node and w.kind == "xor" for w in (x, y)):
        if all(zero(x, k) or zero(y, k) for k in range(4)):
            return xor(x, y)
    out = []
    for a, b in zip(split(x), split(y)):
        if type(a) is int and type(b) is int:
            out.append(a | b)
        elif a == 0 or b == 255:
            out.append(b)
        elif b == 0 or a == 255 or a == b:
            out.append(a)
        else:
            raise Unsupported("or of overlapping unknown bytes")
    return word(out)


def and_(x, y):
    if type(x) is int and type(y) is int:
        return x & y
    if x is y:
        return x
    out = []
    for a, b in zip(split(x), split(y)):
        if type(a) is int and type(b) is int:
            out.append(a & b)
        elif a == 0 or b == 0:
            out.append(0)
        elif a == 255 or a == b:
            out.append(b)
        elif b == 255:
            out.append(a)
        else:
            raise Unsupported("and of unknown bytes")
    return word(out)


def evaluate(out, atoms):
    """Evaluate output bytes for concrete atoms, independent of interning."""
    val = {}

    def byte(b):
        if type(b) is int:
            return b
        if type(b[0]) is Node:
            return val[b[0].id] >> 8 * b[1] & 255
        return atoms[b]

    need, stack = set(), [b[0] for b in out if type(b) is tuple and type(b[0]) is Node]
    while stack:
        n = stack.pop()
        if n.id in need:
            continue
        need.add(n.id)
        stack += children(n)
    for i in sorted(need):  # children always precede their users
        n = nodes[i]
        a = n.args
        if n.kind == "cat":
            v = sum(byte(b) << 8 * k for k, b in enumerate(a))
        elif n.kind == "add":
            v = a[0] + sum(val[j] * c for j, c in a[1])
        elif n.kind == "xor":
            v = a[0]
            for j in a[1]:
                v ^= val[j]
        else:
            x, s = val[a[0].id], a[1]
            v = {"shl": x << s, "shr": x >> s, "rot": x >> s | x << 32 - s}[n.kind]
        val[i] = v & M
    return bytes(byte(b) for b in out)


def children(n):
    if n.kind == "cat":
        return [b[0] for b in n.args if type(b) is tuple and type(b[0]) is Node]
    if n.kind == "add":
        return [nodes[i] for i, _ in n.args[1]]
    if n.kind == "xor":
        return [nodes[i] for i in n.args[1]]
    return [n.args[0]]


def atoms_of(b, memo):
    """Names of the atoms a byte depends on."""
    if type(b) is int:
        return frozenset()
    if type(b[0]) is not Node:
        return frozenset([b[0]])
    stack = [b[0]]
    while stack:
        n = stack[-1]
        if n.id in memo:
            stack.pop()
            continue
        todo = [c for c in children(n) if c.id not in memo]
        if todo:
            stack += todo
            continue
        s = frozenset().union(*(memo[c.id] for c in children(n)))
        if n.kind == "cat":
            s |= {x[0] for x in n.args if type(x) is tuple and type(x[0]) is not Node}
        memo[n.id] = s
        stack.pop()
    return memo[b[0].id]

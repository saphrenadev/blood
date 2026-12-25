"""BLAKE3 from the reference description, over terms or integers.

This follows the paper's recursive tree and has no streaming stack, SIMD
lanes or batches. On integer inputs it is an ordinary BLAKE3 and is checked
against the published vectors.
"""
from terms import add, rotr, split, word, xor

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
START, END, PARENT, ROOT, KEYED, CONTEXT, MATERIAL = (1 << i for i in range(7))


def g(s, a, b, c, d, x, y):
    s[a] = add(s[a], s[b], x)
    s[d] = rotr(xor(s[d], s[a]), 16)
    s[c] = add(s[c], s[d])
    s[b] = rotr(xor(s[b], s[c]), 12)
    s[a] = add(s[a], s[b], y)
    s[d] = rotr(xor(s[d], s[a]), 8)
    s[c] = add(s[c], s[d])
    s[b] = rotr(xor(s[b], s[c]), 7)


def compress(cv, m, counter, length, flags):
    s = list(cv) + IV[:4] + [counter & 0xffffffff, counter >> 32, length, flags]
    for r in range(7):
        for i in range(4):
            g(s, i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1])
        for i in range(4):
            g(s, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i])
        m = [m[i] for i in PERM]
    return [xor(s[i], s[i + 8]) for i in range(8)] + [xor(s[i + 8], cv[i]) for i in range(8)]


def words(b):
    return [word(b[i:i + 4]) for i in range(0, len(b), 4)]


def node(key, flags, data, t):
    """Arguments of the final compression for the subtree starting at chunk t."""
    if len(data) <= 1024:
        cv, i = key, 0
        blocks = [data[j:j + 64] for j in range(0, len(data), 64)] or [[]]
        for i, b in enumerate(blocks):
            args = (cv, words(list(b) + [0] * (64 - len(b))), t, len(b),
                    flags | (START if i == 0 else 0) | (END if i == len(blocks) - 1 else 0))
            if i < len(blocks) - 1:
                cv = compress(*args)[:8]
        return args
    left = 1024
    while 2 * left < len(data):
        left *= 2
    l = compress(*node(key, flags, data[:left], t))[:8]
    r = compress(*node(key, flags, data[left:], t + left // 1024))[:8]
    return key, l + r, 0, 64, flags | PARENT


def digest(key, flags, data, n=32):
    cv, m, _, length, f = node(key, flags, data, 0)
    out = []
    for i in range((n + 63) // 64):
        for w in compress(cv, m, i, length, f | ROOT):
            out += split(w)
    return out[:n]


def plain(data, n=32):
    return digest(IV, 0, data, n)


def keyed(key, data, n=32):
    return digest(words(key), KEYED, data, n)


def derive(context, data, n=32):
    return digest(words(digest(IV, CONTEXT, list(context))), MATERIAL, data, n)

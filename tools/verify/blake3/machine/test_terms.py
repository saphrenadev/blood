"""Check every term constructor against integer arithmetic."""
import random
import unittest

import terms as T


class TermTest(unittest.TestCase):
    def test_constructors_preserve_values(self):
        for seed in range(2):
            T.table.clear()
            T.nodes.clear()
            rng = random.Random(seed)
            atoms = {("x", i): rng.randrange(256) for i in range(16)}
            value = lambda w: int.from_bytes(T.evaluate(T.split(w), atoms), "little")
            pool = [T.word([("x", 4 * i + k) for k in range(4)]) for i in range(4)] + [7, 0xDEADBEEF, 0xFF0000]
            merged = 0
            for i in range(3000):
                a, b = (rng.choice(pool[-40:] + pool[:7]) for _ in "ab")
                n, c = rng.randrange(1, 32), rng.randrange(1 << 16)
                x, y = value(a), value(b)
                low, high = T.shr(a, 16), T.xor(T.shl(a, 16), c << 16)
                results = [
                    (T.add(a, b), x + y), (T.xor(a, b), x ^ y), (T.rotr(a, n), x >> n | x << 32 - n),
                    (T.shl(a, n), x << n), (T.shr(a, n), x >> n),
                    (T.or_(T.shl(a, n), T.shr(a, 32 - n)), x << n | x >> 32 - n),
                    (T.xor(T.shl(a, n), T.shr(b, 32 - n)), x << n & T.M ^ y >> 32 - n),
                    (T.and_(a, 0xFF00FF), x & 0xFF00FF),
                    (T.or_(low, high), (x << 16 ^ c << 16) & T.M | x >> 16),
                ]
                for got, want in results:
                    self.assertEqual(value(got), want & T.M)
                for k in range(4):
                    for w in (a, high):
                        if T.zero(w, k):
                            self.assertEqual(value(w) >> 8 * k & 255, 0)
                merged += T.or_(low, high) is T.xor(T.rotr(a, 16), c << 16)
                pool.append(rng.choice([r[0] for r in results]) if i % 30 else
                            T.word([rng.choice(T.split(a)) for _ in range(4)]))
            self.assertGreater(merged, 1000)


if __name__ == "__main__":
    unittest.main()

"""Deterministic checks against direct enumeration, including exact ties."""
from fractions import Fraction as Q
from itertools import product
import unittest

from affine_gaps import AffineGaps


def enumerate_gaps(j, rows, b):
    k = 1 << j
    width = 2 << len(rows)
    starts = []
    for u in range(k):
        v = b
        for i, row in enumerate(rows):
            v ^= ((u & row).bit_count() % 2) << i
        starts.append(u * width + 2 * v)
    starts.append(starts[0] + k * width)
    return sorted(y - x - 1 for x, y in zip(starts, starts[1:]))


class GapTests(unittest.TestCase):
    def test_small_maps(self):
        for j, m in [(1, 1), (2, 2), (3, 2), (2, 3), (4, 1)]:
            for rows in product(range(1 << j), repeat=m):
                for b in range(1 << m):
                    index = AffineGaps(j, rows, b)
                    gaps = enumerate_gaps(j, rows, b)
                    for length in range(2 * index.width + 1):
                        short = [g for g in gaps if g <= length]
                        self.assertEqual(index.through(length), (len(short), sum(short)))
                    # At equality the last gap cannot be bought. Just below it can.
                    size = index.width * index.k
                    # Keep every critical threshold strictly below the target mean.
                    success = 1 - Q(1, 2 * index.k)
                    for i in range(1, index.k):
                        critical = (1 - success) * size / sum(gaps[:i])
                        self.assertEqual(index.minimum(success, critical), index.k - i + 1)
                        self.assertEqual(index.minimum(success, critical * Q(size, size + 1)),
                                         index.k - i)
                    self.assertEqual(index.minimum(Q(3, 4), Q(3 * index.width, 4)), 0)
                    self.assertEqual(index.minimum(Q(3, 4), Q(1, 8)), 1)

    def test_note_and_threshold_order(self):
        index = AffineGaps(3, [3, 5], 1)
        self.assertEqual(enumerate_gaps(3, [3, 5], 1), [1, 3, 5, 7, 7, 9, 11, 13])
        self.assertEqual(index.minimum(Q(3, 4), Q(1)), 5)
        self.assertEqual(index.minimum(Q(3, 4), Q(6)), 0)
        # The shortest gap costs the entire budget at 16, above the mean 6.
        self.assertEqual(index.minimum(Q(3, 4), Q(16)), 0)

    def test_large_prefix_space(self):
        index = AffineGaps(128, [3, 5, 9, (1 << 127) | 6], 9)
        self.assertEqual(index.through(64), (1 << 128, 31 << 128))
        self.assertEqual(index.minimum(1 - Q(1, 1 << 140), Q(1)), 1 << 128)


if __name__ == '__main__':
    unittest.main()

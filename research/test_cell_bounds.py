"""Enumeration checks for FixedCells.md. These small tables are test oracles."""
from fractions import Fraction as Q
from itertools import product
import unittest

from affine_gaps import AffineGaps
from cell_bounds import fixed_minimum, pooled_minimum


def circuit_table(bits):
    # Prefix u=(assignment, three selector bits, last bit).
    k = 16 * len(bits)
    lengths = [Q(1, 4*k)] * (4*k)
    masses = [Q(1, 16*k)] * (4*k)
    targets = []
    for u in range(k):
        v = int(bits[u >> 4] and ((u >> 1) & 7) < 3 and u % 2 == 0)
        i = 4*u + 2*v
        targets.append(i)
        for z in (0, 1):
            masses[i+z] += Q(3, 8*k)
    return lengths, masses, targets


def fixed_target_table(bits):
    k = 2 * len(bits)
    masses = []
    for u in range(k):
        cut = u == 0 or (u % 2 and bits[u >> 1])
        weights = (16, 12, 2, 2) if cut else (16, 5, 5, 6)
        masses.extend(Q(x, 32*k) for x in weights)
    return [Q(1, 4*k)] * (4*k), masses, range(0, 4*k, 4)


class CellTests(unittest.TestCase):
    def test_fixed_targets(self):
        for n in range(4):
            for bits in product((0, 1), repeat=1 << n):
                data = fixed_target_table(bits)
                lengths, masses, targets = data
                self.assertEqual(sum(masses[i] for i in targets), Q(1, 2))
                self.assertGreater(min(masses), 0)
                self.assertEqual(fixed_minimum(*data, Q(1, 2)), 1 + sum(bits))
                self.assertEqual(pooled_minimum(*data, Q(1, 2)), 1)

    def test_all_small_truth_tables(self):
        for n in range(4):
            N = 1 << n
            for bits in product((0, 1), repeat=N):
                data = circuit_table(bits)
                lengths, masses, targets = data
                self.assertEqual(sum(masses[i] for i in targets), Q(7, 16))
                self.assertGreater(min(masses), 0)
                m = sum(bits)
                self.assertEqual(fixed_minimum(*data, Q(3, 2)), 16*N - 3*m)
                self.assertEqual(pooled_minimum(*data, Q(3, 2)), 8*N + 1 - 2*m)

    def test_zero_neighbour_and_ties(self):
        # Equal-mean targets, one zero gap. The other gap can join both.
        widths = [Q(1, 4)] * 4
        targets = [0, 2]
        masses = [Q(1, 4), 0, Q(1, 4), Q(1, 2)]
        self.assertEqual(fixed_minimum(widths, masses, targets, 1), 1)
        self.assertEqual(pooled_minimum(widths, masses, targets, 1), 0)
        eps = Q(1, 2**200)
        masses[1], masses[3] = eps, masses[3] - eps
        self.assertEqual(fixed_minimum(widths, masses, targets, 1), 0)
        # Every cell above threshold, including both cyclic gaps.
        self.assertEqual(fixed_minimum(widths, widths, targets, Q(1, 2)), 1)
        self.assertEqual(fixed_minimum(widths, [Q(1, 2), 0, Q(1, 2), 0],
                                       targets, 2), 2)

    def test_affine_table(self):
        for j, m in [(1, 1), (2, 2), (3, 2), (2, 3), (4, 1)]:
            k, w = 1 << j, 2 << m
            lengths = [Q(1, k*w)] * (k*w)
            for rows in product(range(k), repeat=m):
                for b in range(1 << m):
                    index = AffineGaps(j, rows, b)
                    targets = []
                    for u in range(k):
                        v = b ^ sum(((u & row).bit_count() % 2) << i
                                    for i, row in enumerate(rows))
                        targets.append(u*w + 2*v)
                    for s in (Q(1, 4), Q(1, 2), Q(3, 4)):
                        masses = [0] * (k*w)
                        for i in targets:
                            masses[i], masses[i+1] = s/k, (1-s)/k
                        for t in (Q(1, 2), s*w, (1-s)*w, Q(w)):
                            self.assertEqual(index.fixed_minimum(s, t),
                                             fixed_minimum(lengths, masses, targets, t))


if __name__ == '__main__':
    unittest.main()

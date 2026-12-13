"""Exact finite checks for the binary readout; no statistical tolerance."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
import unittest

from policy_readout import cutoff, draw_bits, sample


class ReadoutTests(unittest.TestCase):
    def test_adaptive_classes(self):
        # The class and preference are selected using the actual prefix.
        for m in range(1, 9):
            bits = draw_bits(m)
            D = 1 << bits
            total = Q(0)
            for path in product(range(2), repeat=m):
                counts = [[0, 0], [0, 0]]
                ideal = rounded = Q(1)
                for j, bit in enumerate(path):
                    group = sum(path[:j]) % 2
                    preferred = (j + group) % 2
                    a, b = counts[group]
                    u = Q(a+1, a+b+2)
                    v = Q(cutoff(a, b, bits), D)
                    flip = bit != preferred
                    ideal *= u if flip else 1-u
                    rounded *= v if flip else 1-v
                    counts[group][0 if flip else 1] += 1
                total += rounded
                exact = prod(Q(1, (a+b+1) * comb(a+b, a)) for a, b in counts)
                self.assertEqual(ideal, exact)
                self.assertLessEqual(ideal, 2*rounded)
                # Include table entries 0 and 1 (deterministic comparators).
                for table in product((Q(0), Q(1, 4), Q(1, 2), Q(1)), repeat=2):
                    p = prod(q**a * (1-q)**b for q, (a, b) in zip(table, counts))
                    self.assertLessEqual(p, 2 * (m+1)**2 * rounded)
            self.assertEqual(total, 1)

    def test_sampler_boundaries_and_counts(self):
        # Enumerate all action words, placing each draw exactly at the
        # cutoff or one below it, to check class selection and updates.
        m = 7
        for actions in product(range(2), repeat=m):
            expected, tape, seen = [], [], []
            counts = [[0, 0], [0, 0]]
            for j, flip in enumerate(actions):
                group = sum(expected) % 2
                a, b = counts[group]
                threshold = int(Q(a+1, a+b+2) * (1 << draw_bits(m)))
                tape.append(threshold - flip)
                counts[group][0 if flip else 1] += 1
                expected.append((j % 2) ^ flip)

            def predict(prefix):
                seen.append(tuple(prefix))
                return len(prefix) % 2, sum(prefix) % 2

            draws = iter(tape)
            result = sample(m, 2, predict, lambda _: next(draws))
            self.assertEqual(result, tuple(expected))
            self.assertEqual(seen, [result[:j] for j in range(m)])
            self.assertEqual(sample(0, 1, predict), ())
            self.assertEqual(len(seen), m)

    def test_copy_and_inverted_preference(self):
        for m in (1, 10, 100, 10000):
            D = 1 << draw_bits(m)
            for flip in (False, True):
                # Bound the 10,000-step case by the minimum local ratio.
                ratio = Q(1)
                for j in range(m):
                    a, b = (j, 0) if flip else (0, j)
                    cut = cutoff(a, b, draw_bits(m))
                    p = Q(cut if flip else D-cut, D)
                    ratio = min(ratio, p / Q(j+1, j+2))
                self.assertGreaterEqual(ratio, 1-Q(1, 2*m))


if __name__ == '__main__':
    unittest.main()

"""Exact finite checks against direct truth tables. No sampling estimates."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import unittest

from layer_sat import OrderedCNF
from policy_readout import draw_bits, cutoff


def rounded_mass(formula, f, bits):
    counts = [[0, 0], [0, 0]]
    width = draw_bits(formula.m)
    mass = Q(1)
    for i, y in enumerate(bits):
        preferred, group = formula.predict(f, bits[:i])
        q = Q(cutoff(*counts[group], width), 1 << width)
        flip = preferred != y
        mass *= q if flip else 1-q
        counts[group][0 if flip else 1] += 1
    return mass


def pairs(r):
    rows = [(2*i+1, 2*i+2) for i in range(r)]
    rows.append(tuple(-i for i in range(1, 2*r+1)))
    for i in range(r):
        x, z = 2*i+1, 2*r+i+1
        rows.extend([(-x, z), (x, -z)])
    return OrderedCNF(3*r, rows)


class LayerTests(unittest.TestCase):
    def test_every_two_variable_cnf(self):
        # All 2^9 subsets of the nine non-tautological clauses including empty.
        clauses = [tuple(i*v for i, v in enumerate(signs, 1) if v)
                   for signs in product((-1, 0, 1), repeat=2)]
        words = list(product((0, 1), repeat=2))
        for mask in range(1 << len(clauses)):
            rows = [row for i, row in enumerate(clauses) if mask >> i & 1]
            solutions = {y for y in words if all(any(y[abs(v)-1] == (v > 0) for v in row)
                                                 for row in rows)}
            for base in words:
                formula = OrderedCNF(2, rows, base)
                for f in range(3):
                    cert = formula.certify(f)
                    if cert:
                        self.assertIn(formula.solve(cert), solutions)
                        mass = sum(rounded_mass(formula, f, y) for y in solutions)
                        self.assertLessEqual(cert.rounded_bound, mass)
                    for j in range(f+1):
                        n, b = formula.counts(f, j)
                        layer = [y for y in product((0, 1), repeat=f)
                                 if sum(p != q for p, q in zip(y, base)) == j]
                        self.assertEqual(n, len(layer))
                        violations = sum(not any(y[abs(v)-1] == (v > 0) for v in row)
                                         for y in layer for row in rows
                                         if all(abs(v) <= f for v in row))
                        self.assertEqual(b, violations)
                        self.assertEqual(f >= formula.min_core and n > b
                                         or cert is not None, cert is not None)

    def test_reject_bad_cut_and_allow_subsumption(self):
        # x2=1 and x2=0 would both be demanded at x1=0.
        formula = OrderedCNF(2, [(1, 2), (1, -2)])
        self.assertIsNone(formula.certify(1))
        stronger = OrderedCNF(2, [(1,), (1, 2), (1, -2)])
        self.assertEqual(stronger.min_core, 0)
        self.assertEqual(stronger.solve(stronger.certify(0)), (1, 0))
        self.assertIsNone(OrderedCNF(2, [()]).certify())
        self.assertIsNone(OrderedCNF(1, [(1,), (-1,)]).certify())
        self.assertIsNotNone(OrderedCNF(3, [(1,-1), (1,1)]).certify())
        # Satisfiable, but duplicated exclusions across different clauses
        # exhaust the union bound in the middle layer.
        hard = OrderedCNF(2, [(1,), (-2,)])
        self.assertTrue(hard.accepts((1, 0)))
        self.assertIsNone(hard.certify(2))

    def test_pair_family(self):
        for r in (1, 2, 3, 10, 64):
            formula = pairs(r)
            cert = formula.certify(2*r)
            self.assertEqual((cert.deviations, cert.total, cert.excluded_sum),
                             (2*r-1, 2*r, 0))
            self.assertEqual(cert.rounded_bound, Q(1, 2*(2*r+1)*(r+1)))
            self.assertTrue(formula.accepts(formula.solve(cert)))
            if r <= 3:
                valid = [y for y in product((0, 1), repeat=3*r) if formula.accepts(y)]
                self.assertEqual(len(valid), 3**r - 1)
                self.assertGreaterEqual(sum(rounded_mass(formula, 2*r, y) for y in valid),
                                        cert.rounded_bound)
                for q in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
                    mass = sum(prod(q if y[i] != formula.predict(2*r, y[:i])[0] else 1-q
                                    for i in range(len(y))) for y in valid)
                    self.assertEqual(mass, ((1-(1-q)**2)**r-q**(2*r))*(1-q)**r)
                    self.assertLessEqual(mass, Q(1, 2**r))

    def test_attempt_and_automatic_cut(self):
        formula = pairs(3)
        candidate = formula.attempt(6, randbits=lambda b: (1 << b)-1)
        self.assertFalse(formula.accepts(candidate))
        self.assertTrue(formula.accepts(formula.solve(formula.certify())))
        for f in range(1, 7):
            for j in range(f + 1):
                n, b = formula.counts(f, j)
                left, right = (formula.counts(f, j, [bit]) for bit in (0, 1))
                self.assertEqual((n, b), (left[0]+right[0], left[1]+right[1]))


if __name__ == '__main__':
    unittest.main()

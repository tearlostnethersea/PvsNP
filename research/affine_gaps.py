"""Exact circle bounds for tagged binary affine outputs. See AffineGaps.md.

Row i of M and bit i of b specify output bit i, least significant first.
All costs are in integer grid cells. No floating point comparisons.
"""
from fractions import Fraction
from math import ceil


def _branch(forms, pos, bit, count):
    """Restrict affine forms to one value of bit pos. Index 0 in each
    coefficient mask is the constant term. Other indices are free variables.
    """
    eq = forms[pos] ^ bit
    if eq < 2:
        return forms, 0 if eq else count
    pivot = 1 << (eq.bit_length() - 1)
    return tuple(f ^ eq if f & pivot else f for f in forms), count // 2


def _moments(forms, count):
    """Count and sum of represented integers, with multiplicity."""
    return count, sum((count // 2 if f >= 2 else f * count) << i
                      for i, f in enumerate(forms))


def _at_least(forms, count, cutoff):
    """Count and sum for z >= cutoff by following the equality prefix."""
    if cutoff <= 0:
        return _moments(forms, count)
    if cutoff >= 1 << len(forms):
        return 0, 0
    n = total = 0
    for i in reversed(range(len(forms))):
        bit = (cutoff >> i) & 1
        if not bit:
            c, s = _moments(*_branch(forms, i, 1, count))
            n += c
            total += s
        forms, count = _branch(forms, i, bit, count)
        if not count:
            break
    return n + count, total + cutoff * count


class AffineGaps:
    """One gap per prefix, including the last-to-first gap."""

    def __init__(self, j, rows, b):
        rows = tuple(rows)
        m = len(rows)
        if j < 1 or m < 1 or not 0 <= b < 1 << m or any(
                not 0 <= row < 1 << j for row in rows):
            raise ValueError("expected positive dimensions and unsigned in-range masks")
        self.k = 1 << j
        self.width = 1 << (m + 1)  # cells per prefix
        self.groups = []
        for t in range(j + 1):
            # Exactly t trailing ones. For t=j all bits flip at wraparound.
            fixed = min(t + 1, j)
            low = (1 << t) - 1
            flips = (1 << fixed) - 1
            mask = 0
            forms = []
            for i, row in enumerate(rows):
                if (row & flips).bit_count() & 1:
                    mask |= 1 << i
                    const = ((row & low).bit_count() ^ (b >> i)) & 1
                    forms.append(((row >> fixed) << 1) | const)
                else:
                    forms.append(0)
            self.groups.append((self.width - 1 + 2 * mask, tuple(forms), 1 << (j - fixed)))

    def through(self, length):
        """Count and total length of gaps of size at most length."""
        n = total = 0
        for base, forms, count in self.groups:
            c, s = _at_least(forms, count, (base - length + 3) // 4)
            n += c
            total += base * c - 4 * s
        return n, total

    def minimum(self, success: Fraction, threshold: Fraction):
        """Minimum target-touching count, given target masses and total outside mass."""
        if not isinstance(success, Fraction) or not isinstance(threshold, Fraction):
            raise TypeError("use fractions.Fraction for both parameters")
        if not 0 < success < 1 or threshold <= 0:
            raise ValueError("expected 0 < success < 1 and threshold > 0")
        if threshold >= self.width * success:
            return 0
        budget = ceil((1 - success) * self.k * self.width / threshold) - 1
        lo, hi = 0, 2 * self.width
        if self.through(hi)[1] <= budget:
            return 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if self.through(mid)[1] <= budget:
                lo = mid
            else:
                hi = mid
        n, spent = self.through(lo)
        return max(1, self.k - n - (budget - spent) // hi)

    def fixed_minimum(self, success: Fraction, threshold: Fraction):
        """Keep the full tagged generator table, including zero-mass cells."""
        if not isinstance(success, Fraction) or not isinstance(threshold, Fraction):
            raise TypeError("use fractions.Fraction for both parameters")
        if not 0 < success < 1 or threshold <= 0:
            raise ValueError("expected 0 < success < 1 and threshold > 0")
        target_mean = self.width * success
        if threshold > target_mean:
            return 0
        if threshold == target_mean or threshold < self.width * (1-success):
            return self.k - self.through(1)[0]
        return self.k

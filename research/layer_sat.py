"""Certificates for CNF in the supplied variable order 1,...,m.

Positive literal i means x_i=1, negative -i means x_i=0. Each clause is
a disjunction. No certificate means unknown, never a rejection of SAT.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import comb

from policy_readout import sample


@dataclass(frozen=True)
class Certificate:
    core: int
    deviations: int
    total: int
    excluded_sum: int
    rounded_bound: Fraction


def _true(lit, prefix):
    return prefix[abs(lit) - 1] == (lit > 0)


class OrderedCNF:
    def __init__(self, m, clauses, preferred=None):
        if type(m) is not int or m < 1:
            raise ValueError("expected a positive variable count")
        self.m = m
        self.preferred = tuple(preferred) if preferred is not None else (0,) * m
        if len(self.preferred) != m or not set(self.preferred) <= {0, 1}:
            raise ValueError("one preferred bit per variable required")
        clean = set()
        for row in clauses:
            row = frozenset(row)
            if any(type(v) is not int or not 1 <= abs(v) <= m for v in row):
                raise ValueError("invalid literal")
            if not any(-v in row for v in row):
                clean.add(row)
        self.clauses = tuple(sorted(clean, key=lambda c: (len(c), tuple(sorted(c)))))
        self.by_last = [[[], []] for _ in range(m + 1)]
        for row in clean:
            if row:
                v = max(row, key=abs)
                self.by_last[abs(v)][int(v > 0)].append(row - {v})
        # A failed local check at i only prevents placing i in the suffix.
        self.min_core = max((i for i in range(1, m+1) if not self._safe(i)), default=0)

    def _safe(self, i):
        neg, pos = self.by_last[i]
        for left in pos:
            for right in neg:
                union = left | right
                if not (any(-v in union for v in union) or
                        any(row <= union for row in self.clauses)):
                    return False
        return True

    def accepts(self, bits):
        return (len(bits) == self.m and set(bits) <= {0, 1}
                and all(any(_true(v, bits) for v in row) for row in self.clauses))

    def predict(self, core, prefix):
        """One local class and preference. Defined even off a valid prefix."""
        i = len(prefix) + 1
        if i <= core:
            return self.preferred[i-1], 0
        need_one = any(not any(_true(v, prefix) for v in rest)
                       for rest in self.by_last[i][1])
        return int(need_one), 1

    def counts(self, core, j, prefix=(), *, overlap=True):
        """Layer size and an upper bound on the union of violations."""
        n = len(prefix)
        if not 0 <= n <= core <= self.m or not 0 <= j <= core:
            raise ValueError("invalid prefix, cut or layer")
        if not set(prefix) <= {0, 1}:
            raise ValueError("expected a binary prefix")
        remaining = j - sum(p != q for p, q in zip(prefix, self.preferred))
        if not 0 <= remaining <= core - n:
            return 0, 0
        total = comb(core - n, remaining)
        def charge(rest):
            if any(-v in rest for v in rest):
                return 0
            flips = sum(_true(v, self.preferred) for v in rest)
            if flips > remaining:
                return 0
            return comb(core - n - len(rest), remaining - flips)

        excluded = 0
        prior = []
        for row in self.clauses:
            if any(abs(v) > core for v in row):
                continue
            if any(abs(v) <= n and _true(v, prefix) for v in row):
                continue
            rest = frozenset(v for v in row if abs(v) > n)
            cost = charge(rest)
            if not cost:
                continue
            # A previous exclusion absorbs at least this intersection.
            # Deduct just one intersection, even if several are large.
            saved = 0
            if overlap:
                for other in prior:
                    saved = max(saved, charge(rest | other))
                    if saved == cost:
                        break
                prior.append(rest)
            excluded += cost - saved
        return total, excluded

    def certify(self, core=None):
        """Scan all admissible cuts unless a specific one was requested."""
        if core is not None and not 0 <= core <= self.m:
            raise ValueError("cut outside the variable order")
        cuts = range(self.min_core, self.m + 1) if core is None else (core,)
        best = None
        for f in cuts:
            if f < self.min_core:
                continue
            for j in range(f+1):
                n, b = self.counts(f, j)
                if b < n:
                    bound = Fraction(n-b, 2*n*(f+1)*(self.m-f+1))
                    if best is None or bound > best.rounded_bound:
                        best = Certificate(f, j, n, b, bound)
        return best

    def attempt(self, core, **kwargs):
        """One two-class attempt. Always verify the result with accepts()."""
        if not 0 <= core <= self.m:
            raise ValueError("cut outside the variable order")
        return sample(self.m, 2, lambda prefix: self.predict(core, prefix), **kwargs)

    def solve(self, cert):
        """Construct a witness via conditional counts, without a random draw."""
        f, j = cert.core, cert.deviations
        total, excluded = self.counts(f, j)
        if f < self.min_core or excluded >= total:
            raise ValueError("cut and layer do not certify this instance")
        bits = []
        for i in range(f):
            bit = self.preferred[i]
            n, b = self.counts(f, j, bits + [bit])
            bits.append(bit if b < n else 1-bit)
        while len(bits) < self.m:
            bits.append(self.predict(f, bits)[0])
        if not self.accepts(bits):
            raise AssertionError("failed final verification")
        return tuple(bits)

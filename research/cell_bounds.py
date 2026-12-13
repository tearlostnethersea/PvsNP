"""Exact target-touching component minima on an explicit circle partition.

The partition is given in cyclic order. Each target occupies a single cell.
Target cells must be separated by at least one non-target cell.
"""
from fractions import Fraction


def _data(lengths, masses, targets, threshold):
    lengths, masses, targets = tuple(lengths), tuple(masses), frozenset(targets)
    n = len(lengths)
    if n != len(masses) or len(targets) < 2 or not targets.issubset(range(n)):
        raise ValueError("expected equal-sized arrays and at least two valid target indices")
    if any((i + 1) % n in targets for i in targets):
        raise ValueError("adjacent target cells")
    if not all(isinstance(x, (int, Fraction)) for x in (*lengths, *masses, threshold)):
        raise TypeError("use integers or fractions.Fraction")
    if min(lengths) <= 0 or min(masses) < 0 or threshold <= 0:
        raise ValueError("invalid length, mass or threshold")
    if sum(lengths) != 1 or sum(masses) != 1:
        raise ValueError("both lengths and masses must sum to one")
    return lengths, masses, targets


def _gaps(lengths, targets):
    n = len(lengths)
    for i in targets:
        j = (i + 1) % n
        cells = []
        while j not in targets:
            cells.append(j)
            j = (j + 1) % n
        yield i, j, cells


def fixed_minimum(lengths, masses, targets, threshold):
    """All cell masses are prescribed, including zeros."""
    lengths, masses, targets = _data(lengths, masses, targets, threshold)
    n = len(lengths)
    delta = [p - threshold * w for p, w in zip(masses, lengths)]
    forced = {i for i in targets if delta[i] > 0 or
              (delta[i] == 0 and (masses[i-1] == 0 or masses[(i+1) % n] == 0))}
    if not forced:
        return 0
    joins = sum(i in forced and j in forced and all(delta[a] > 0 for a in cells)
                for i, j, cells in _gaps(lengths, targets))
    return max(1, len(forced) - joins)


def pooled_minimum(lengths, masses, targets, threshold):
    """Keep only target masses and pool all non-target mass (positive budget)."""
    lengths, masses, targets = _data(lengths, masses, targets, threshold)
    budget = 1 - sum(masses[i] for i in targets)
    if budget <= 0:
        raise ValueError("the pooled theorem requires positive outside mass")
    forced = {i for i in targets if masses[i] > threshold * lengths[i]}
    costs = sorted(threshold * sum(lengths[a] for a in cells)
                   for i, j, cells in _gaps(lengths, targets)
                   if i in forced and j in forced)
    count = len(forced)
    for cost in costs:
        if count <= 1 or cost >= budget:
            break
        budget -= cost
        count -= 1
    return count

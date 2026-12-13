"""One predictor call per binary token. See FixedPolicy.md, section 2.

The predictor must be defined even on histories that its original decoder
would not generate. It receives a read-only-by-contract view of the prefix
and returns (preferred_bit, class_index). It never sees the verifier.
"""
from collections.abc import Callable, Sequence
from random import getrandbits

Predict = Callable[[Sequence[int]], tuple[int, int]]


def draw_bits(m: int) -> int:
    """Smallest s with 2**s >= 2*m*(m+1), for a nonempty output."""
    if m < 1:
        raise ValueError("expected positive horizon")
    return (2 * m * (m + 1) - 1).bit_length()


def cutoff(deviations: int, agreements: int, bits: int) -> int:
    """Deviate when a uniform bits-bit integer is below this cutoff."""
    return ((deviations + 1) << bits) // (deviations + agreements + 2)


def sample(m: int, k: int, predict: Predict,
           randbits: Callable[[int], int] = getrandbits) -> tuple[int, ...]:
    """Generate one candidate from scratch. No lookahead or retries.

    For the probabilistic guarantee supply independent uniform random bits.
    Python's default generator is pseudorandom. A fresh set of counters is
    used for each run, and the caller verifies the returned candidate.
    """
    if m < 0 or k < 1:
        raise ValueError("expected m >= 0 and k >= 1")
    if not m:
        return ()
    width = draw_bits(m)
    counts = [[0, 0] for _ in range(k)]
    prefix = []
    for _ in range(m):
        preferred, group = predict(prefix)
        if preferred not in (0, 1) or not 0 <= group < k:
            raise ValueError("invalid bit or class index")
        a, b = counts[group]
        u = randbits(width)
        if not 0 <= u < 1 << width:
            raise ValueError("random integer outside requested range")
        flip = u < cutoff(a, b, width)
        counts[group][0 if flip else 1] += 1
        prefix.append(preferred ^ int(flip))
    return tuple(prefix)

"""Explicit near-optimal strategyproof rule under unit range, three candidates.

Requires Python 3.10+ with the standard library. The full guarantee is proved
in sharp.tex. All operations use exact rationals. The implicit optimizer in
the theorem is distinct from this directly executable approximation.
"""

from fractions import Fraction as F
from cert import A, B, C, p, q, e, end

# Translate the last two pieces to make the response continuous.
shift_b = A(p) - B(p)
shift_c = shift_b + B(q) - C(q)


def response(x):
    """Odd, nondecreasing function of eight times the centered pair share."""
    if x < 0:
        return -response(-x)
    if x <= p:
        return A(x)
    if x <= q:
        return B(x) + shift_b
    return C(min(x, end)) + shift_c + F(65, 100) * max(0, min(x, 2) - end)


def lottery(counts):
    """Return exact probabilities for A, B, C in this order.

    counts supplies nonnegative integers in order ABC, ACB, BAC, BCA, CAB, CBA.
    """
    a, b, c, d, h, k = counts
    n = sum(counts)
    if n <= 0 or any(type(v) is not int or v < 0 for v in counts):
        raise ValueError("Use six nonnegative integer counts of positive total")
    first = a + b, c + d, h + k
    # The cycle A>B, B>C, C>A.
    adj = [response(F(8 * votes, n) - 4) for votes in (a + b + h, a + c + d, d + h + k)]
    out = tuple(
        (F(15 - e, 3) + (4 + e) * F(v, n) + adj[i] - adj[i - 1]) / 19
        for i, v in enumerate(first)
    )
    assert sum(out) == 1 and min(out) >= 0
    return out


if __name__ == "__main__":
    assert abs(shift_b) < F(1, 10**13) and abs(shift_c) < F(2, 10**13)
    assert 6 * response(4) <= 15 - e
    assert (F(1, 10**10) + 2 * (F(1, 10**8) + F(2, 10**13))) / 19 < F("1.1e-9")
    assert 1 / ((12 - (e + F(1, 10**10)) / 6) / 19 - 3 * F("1.1e-9")) < F("1.583336672")
    for counts in [(0, 0, 4, 0, 4, 0), (4, 0, 1, 0, 0, 3), (8, 2, 5, 1, 0, 4)]:
        print(counts, tuple(float(v) for v in lottery(counts)))

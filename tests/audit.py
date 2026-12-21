"""Redundant checks of the profile arithmetic and the implementation.

These tests recalculate every *queried* box corner by forming lotteries
directly from six ballot frequencies. They use rational interpolation in
the allocation variable instead of the scaled quadratic in boxes.py.
This is a cross-check on the implementation. The proof of sufficiency
for the whole simplex is in sharp.tex.
"""

from itertools import permutations, product
from fractions import Fraction as F
from functools import lru_cache

import boxes as b
from cert import A, B, C, p, q, end, e
from rule import lottery

orders = list(permutations(range(3)))
pairs = [(0, 1), (0, 2), (1, 2)]
ind = [
    tuple(i for i, o in enumerate(orders) if o.index(a) < o.index(c)) for a, c in pairs
]
original = b.lower


@lru_cache(None)
def response(x):
    y = abs(x)
    exact = (
        A(y)
        if y <= p
        else B(y)
        if y <= q
        else C(min(end, y)) + F(65, 100) * max(0, min(2, y) - end)
    )
    exact = exact if x >= 0 else -exact
    assert (x * b.S).denominator == 1
    value = F(b.h(int(x * b.S)), b.S)
    assert abs(value - exact) <= F(2, b.S)
    return value


def comparisons(i, j, v, l, r, tau):
    m = l - r if i else 0
    M = 4 + v if j in (0, 1) else 4 - r
    y = m + tau * (M - m)
    z = M - y if j > 0 else 0
    ballot = (4 + v - z - y, y, l - v + z, r - l + y, z, 4 - r - y - z)
    assert sum(ballot) == 8
    f = tuple(
        sum(mass for mass, o in zip(ballot, orders) if o[0] == a) for a in range(3)
    )
    w = tuple(
        f[a]
        + (sum(mass for mass, o in zip(ballot, orders) if o[1] == 0) if a == 0 else 0)
        for a in range(3)
    )
    margins = tuple(sum(ballot[z] for z in subset) - 4 for subset in ind)
    assert margins == (v, l, r)
    adj = [0] * 3
    for (a, c), arg in zip(pairs, margins):
        adj[a] += response(arg)
        adj[c] -= response(arg)
    out = []
    for sign in (-1, 1):
        delta = e + F(sign, 10**10)
        probs = [
            F(1, 3) + ((4 + delta) * (f[a] / 8 - F(1, 3)) + adj[a]) / 19
            for a in range(3)
        ]
        assert sum(probs) == 1
        out.append(
            19 * sum(p * weight for p, weight in zip(probs, w))
            - (12 - delta / 6) * w[0]
        )
    return out


def qmin(y0, ym, y1):
    a = 2 * (y0 + y1 - 2 * ym)
    b = y1 - y0 - a
    assert a >= 0
    if a and 0 < -b < 2 * a:
        return y0 - b * b / (4 * a)
    return min(y0, y1)


@lru_cache(None)
def independent(i, j, v, l, r):
    args = (i, j, F(v, b.S), F(l, b.S), F(r, b.S))
    if j > 0:
        value = min(comparisons(*args, 0))
    else:
        vals = [comparisons(*args, t) for t in (0, F(1, 2), 1)]
        value = min(qmin(*xs) for xs in zip(*vals))
    target = value * 24 * b.S**3
    result = original(i, j, v, l, r)
    assert result == target.numerator // target.denominator
    return result


def manual_cases():
    """Check the derivative bounds for the secant argument algebraically."""
    for i, j in product((0, 1), (-1, 0, 1, 2)):
        for dv, dl, dr in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
            for tau in (0, 1):
                dm = i * (dl - dr)
                dM = dv if j in (0, 1) else -dr
                db = dm + tau * (dM - dm) if j <= 0 else dm
                dz = 0 if j <= 0 else dM - dm
                df, dj, dk, dt = dv - dz, dr - dv + db + dz, -dr - db, dl + dz
                assert max(map(abs, (df, dj, dk, dt))) <= 1
                assert df * dt + dj * dj + dk * dk <= 2
                # With z fixed, the last expression is convex in tau.
    assert lottery((1, 0, 0, 1, 1, 0)) == (F(1, 3),) * 3
    for u in product((0, 1, 2), repeat=6):
        if not any(u):
            continue
        out = lottery(u)
        for k, order in enumerate(orders):
            if not u[k]:
                continue
            for s in (0, 1):
                other = list(order)
                other[s], other[s + 1] = other[s + 1], other[s]
                w = list(u)
                w[k] -= 1
                w[orders.index(tuple(other))] += 1
                alt = lottery(w)
                assert out[order[s]] >= alt[order[s]]
                assert out[order[2 - 2 * s]] == alt[order[2 - 2 * s]]
    print("secants, cyclic profile and adjacent swaps verified", flush=True)


if __name__ == "__main__":
    manual_cases()
    b.lower = independent
    b.verify()
    print("rational replay of all corner minima passed")

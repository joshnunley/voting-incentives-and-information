"""Exact checks for Sharp utilitarian distortion under two normalizations.

Run with Python 3 and assertions enabled. No external packages are used.
"""
from fractions import Fraction as F
from itertools import accumulate, combinations_with_replacement
from math import ceil, isqrt, lcm


def recursion(g, terminal=F(0)):
    """Return the optimal value and list (terminal rewards any remaining mass squared)."""
    v = terminal
    fractions = []
    for cap in reversed(g):
        assert 0 <= v <= cap / 2
        fractions.append(cap / (2 * (cap - v)))
        v = cap**2 / (4 * (cap - v))
    residual = F(1)
    x = []
    for fraction in reversed(fractions):
        x.append(residual * (1 - fraction))
        residual *= fraction
    value = sum(h * w * (1 - X) for h, w, X in zip(g, x, accumulate(x)))
    assert value + terminal * residual**2 == v
    if terminal == 0:
        assert sum(h * w for h, w in zip(g, x)) == 2 * v
        d = list(accumulate(reversed([h * w for h, w in zip(g, x)])))[::-1]
        assert sum(w * v_i for w, v_i in zip(x, d)) == v
        for h, X, v_i in zip(g, accumulate(x), d):
            assert v_i == h * (1 - X)
    return v, x


def sqrt_bounds(x, digits=32):
    unit = 10**digits
    lo = isqrt(x.numerator * unit**2 // x.denominator)
    assert F(lo, unit)**2 <= x < F(lo + 1, unit)**2
    return F(lo, unit), F(lo + 1, unit)


def constants():
    r = 160
    g = [F(1, i) for i in range(1, r + 1)]
    lo = recursion(g)[0]
    hi = recursion(g, F(1, 2 * (r + 1)))[0]
    assert F(".2981736811615970") < lo <= hi < F(".2981736811615971")
    assert F("1.092105638043494")**2 < 4 * lo < 4 * hi < F("1.092105638043495")**2
    print("C in (0.2981736811615970, 0.2981736811615971)")
    print("unit-sum leading constant in (1.092105638043494, 1.092105638043495)")

    # Evaluate the maximum of B^2(1-B)-B/(4 rho^2)-4/(27 rho^3).
    # The only positive local maximum is at (1+sqrt(1-3/(4 rho^2)))/3.
    rho_lo, rho_hi = F("1.34383420067599"), F("1.34383420067600")
    for rho, feasible in [(rho_lo, False), (rho_hi, True)]:
        x, y = sqrt_bounds(1 - 3 / (4 * rho**2))
        b, c = (1 + x) / 3, (1 + y) / 3
        lower = b**2 * (1 - c) - c / (4 * rho**2) - 4 / (27 * rho**3)
        upper = c**2 * (1 - b) - b / (4 * rho**2) - 4 / (27 * rho**3)
        assert lower > 0 if feasible else upper < 0
    assert F(".7441394180152") < 1/rho_hi < 1/rho_lo < F(".7441394180153")
    print("common strategyproof factor in (1.34383420067599, 1.34383420067600)")


def group_matrix(g, sigma):
    """Enumerate the actual weighted welfare columns in a small lower-bound profile."""
    value, x = recursion(g)
    r = len(x)
    d = [sum(a * b for a, b in zip(g[i:], x[i:])) for i in range(r)]
    sizes = [1 + ceil(sigma * z) for z in d]
    pool_size = max(1, ceil(sigma**2 * value + sigma * sum(x)) - r)
    groups, offset = [], 0
    for size in sizes:
        groups.append(list(range(offset, offset + size)))
        offset += size
    m = offset + pool_size
    pool = list(range(offset, m))
    n = lcm(*sizes)
    columns = [F(0)] * m
    numerator = F(0)
    for v in range(n):
        early = [g_i[v % len(g_i)] for g_i in groups]
        for i, group in enumerate(groups):
            for a in group:
                if early[i] == a:
                    prefix, intensity = early[:i+1], g[i]
                else:
                    prefix, intensity = early + pool, F(1, pool_size + r)
                numerator += (a in prefix) * x[i] * intensity / n
                for b in prefix:
                    columns[b] += x[i] * intensity / n
    b = sum((k-1) * w for k, w in zip(sizes, x)) / (pool_size + r)
    assert numerator == 2 * value
    assert max(columns) <= F(1, sigma)
    assert all(columns[a] == b for a in pool)
    for i, group in enumerate(groups):
        assert all(columns[a] == (b + d[i]) / sizes[i] for a in group)
    return n, m


def verify_grid():
    # Scale b to 1 and use a/b up to 140/99, just below sqrt(2).
    # Monotonicity in a then covers all smaller ratios.
    a = F(140, 99)
    assert a**2 < 2
    grid = [F(j, 8) for j in range(13)]
    count = 0
    for cum in combinations_with_replacement(grid, 6):
        previous, v = F(0), F(0)
        for j, end in enumerate(cum, 2):
            v += (end - previous) * max((a - end) / j, 1 - end, 0)
            previous = end
        assert v <= F(1, 2)
        count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    constants()
    for m in range(1, 21):
        assert recursion([F(1)] * m)[0] == F(m, 2 * (m + 1))
        for budget in (1, 2, 3, 5):
            g = [min(F(1), F(budget, i)) for i in range(1, m+1)]
            full = recursion(g)[0]
            for r in (1, m // 2 + 1, m):
                assert 0 <= full - recursion(g[:r])[0] <= F(1, 2 * (r+1))
    print("finite recursion and first-order conditions verified")
    for g in ([F(1), F(1, 2), F(1, 3)], [F(1)] * 4, [F(1), F(3, 4), F(1, 2)]):
        print("group election, voters and candidates", group_matrix(g, 7))
    print("simultaneous-inequality grid lists checked", verify_grid())


if __name__ == "__main__":
    main()

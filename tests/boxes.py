"""Global check away from the implicit equality cases. Integer arithmetic."""

from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from cert import A, B, C, p, q, end, e

S = 10**14


def fix(v):
    return int(S * F(v))


eps = fix(e)
deltas = eps - 10**4, eps + 10**4
Y = fix(end)
P, Q = fix(p), fix(q)
cuts = [0, P, Q, Y, 2 * S, 4 * S]
cuts = [-v for v in cuts[:0:-1]] + cuts
segments = list(zip(cuts, cuts[1:]))
unit = 24 * S**3
pad = unit // 10**6
f75, f8, f84, f9, f903, f99, f102, f12, f65, f18, f05, f004 = map(
    fix,
    (
        ".75",
        ".8",
        ".84",
        ".9",
        ".903",
        ".99",
        "1.02",
        "1.2",
        ".65",
        ".18",
        ".05",
        ".004",
    ),
)


@lru_cache(None)
def h(x):
    if x < 0:
        return -h(-x)
    if x > Y:
        return h(Y) + 65 * (min(x, 2 * S) - Y) // 100
    H = A if x <= P else B if x <= Q else C
    a = H.c[-1]
    b = 1
    for n in H.c[-2::-1]:
        b *= S
        a = a * x + n * b
    return a * S // (H.d * b)


@lru_cache(300000)
def lower(i, j, v, l, r):
    # Evaluate m = 0 or l-r, and z = 0 or M-m. For z=0 minimize
    # at the corner over all further increases in the b coordinate.
    m = (l - r) if i else 0
    z = 0 if j <= 0 else (4 * S + v if j == 1 else 4 * S - r) - m
    f = 4 * S + v - z
    g = r - v + m + z
    k = 4 * S - r - m
    t = 4 * S + l + z
    V, L, R = h(v), h(l), h(r)
    wsum = (t + g + k) * S
    ff = f * t + g * g + k * k
    adj = 24 * S * ((t - g) * V + (t - k) * L + (g - k) * R)
    ans = None
    for a in deltas:
        n = (
            8 * (15 * S - a) * wsum
            + 3 * (4 * S + a) * ff
            - 4 * (72 * S - a) * t * S
            + adj
        )
        if j <= 0:
            u = 4 * S * (2 * R - V + L) + (4 * S + a) * (2 * r - v - 4 * S + 2 * m)
            lim = (4 * S + v if j == 0 else 4 * S - r) - m
            # t in [0,1], b=m+t*lim.
            if u * lim < 0:
                if (u + 2 * (4 * S + a) * lim) * lim <= 0:
                    n += 6 * lim * (u + (4 * S + a) * lim)
                else:
                    n += (-3 * u * u) // (2 * (4 * S + a))
        if ans is None or n < ans:
            ans = n
    return ans


def chart(i, v, V, l, L, r, R):
    if 0 <= v and V <= f18 and f65 <= l and L <= f8 and f84 <= r and R <= f12:
        return True
    if not (f75 <= l and L <= Y and f8 <= r and R <= Y):
        return False
    negative = -Y <= v and V <= 0
    small = 0 <= v and V <= f05 and f99 <= r and R <= f102
    if not (negative or small):
        return False
    if i:
        return True
    # Along l <= r compare with l=r using the largest derivative.
    lip = 245 if l < f903 else 142
    return (51 if V > 0 else 50) * V + 100 * (
        h(V) + h(R) - 5 * S
    ) + 2 * R * lip + S // 100 < 0


def recurse(i, j, box, depth=0):
    (v, V), (l, L), (r, R) = box
    # prune impossible v<=l, and chamber boundaries
    if v > L or (i and L < r) or (not i and l > R):
        return 1
    if (j in (0, 1) and v + r > 0) or (j in (-1, 2) and V + R < 0):
        return 1
    if i and l - R > 4 * S + V:
        return 1
    if j <= 0:
        if chart(i, v, V, l, L, r, R):
            return 1
    elif min(v, l, r) >= -f004 and max(V, L, R) <= f004:
        return 1
    widths = V - v, L - l, R - r
    threshold = pad + 120 * S * sum(k * k for k in widths)
    if all(lower(i, j, *point) >= threshold for point in product(*box)):
        return 1
    if depth >= 60:
        print(
            "failure",
            i,
            j,
            [(a / S, b / S) for a, b in box],
            min(lower(i, j, *point) / unit for point in product(*box)),
            flush=True,
        )
        raise AssertionError
    a = widths.index(max(widths))
    x, y = box[a]
    m = (x + y) // 2
    assert x < m < y
    return 1 + sum(
        recurse(i, j, box[:a] + (child,) + box[a + 1 :], depth + 1)
        for child in ((x, m), (m, y))
    )


def verify():
    for j in range(-1, 3):
        for i in range(2):
            n = sum(recurse(i, j, box) for box in product(segments, repeat=3))
            print("branch", i, j, n, lower.cache_info(), h.cache_info(), flush=True)


if __name__ == "__main__":
    verify()

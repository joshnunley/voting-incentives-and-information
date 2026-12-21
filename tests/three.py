"""Three-candidate unit-range distortion certificates, Python 3.10+, no packages.

All sign decisions are exact. The proof of completeness and definitions
are in the three-candidate section of main.tex in the companion TeX archive.
"""

from itertools import permutations
from collections import defaultdict
from fractions import Fraction as F

names = list(permutations(range(3)))
pair = tuple(
    tuple(int(p.index(j) < p.index((j + 1) % 3)) for p in names) for j in range(3)
)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def features(p):
    """Coefficients of welfare, as a function of the rule, in voter counts."""
    n = sum(p)
    f = [p[2 * j] + p[2 * j + 1] for j in range(3)]
    w = f.copy()
    w[0] += p[2] + p[4]
    base = F(sum(w), 3)
    row = {"constant": base, "first": F(dot(w, f), n) - base, "target": -w[0]}
    for j in range(3):
        d = dot(pair[j], p) * 2 - n
        if d:
            row[abs(d)] = row.get(abs(d), 0) + (1 if d > 0 else -1) * (
                w[j] - w[(j + 1) % 3]
            )
    return row


def lower(profiles, weights):
    assert len(set(map(sum, profiles))) == 1 and len(profiles) == len(weights)
    result = defaultdict(int)
    for p, b in zip(profiles, weights):
        assert b > 0 and len(p) == 6 and min(p) >= 0
        for name, val in features(p).items():
            result[name] += val * b
    assert all(v == 0 for k, v in result.items() if k not in ("constant", "target"))
    out = F(-result["target"], result["constant"])
    print("Lower bound", out)
    return out


def eight():
    """Certify the two optima with exactly eight voters."""
    from itertools import combinations_with_replacement

    def simplex(n):
        return [(a, b, n - a - b) for a in range(n + 1) for b in range(n + 1 - a)]

    choices = simplex(9)
    total = 0
    for votes in combinations_with_replacement(range(6), 8):
        p = tuple(votes.count(i) for i in range(6))
        f = [p[2 * j] + p[2 * j + 1] for j in range(3)]
        s = [p[2] + p[4], p[0] + p[5], p[1] + p[3]]
        assert any(
            all(dot(f, q) + s[i] * q[i] >= 6 * (f[i] + s[i]) for i in range(3))
            for q in choices
        )
        # All coordinates below scaled to 38 to clear half-integers.
        h = [max(-5, min(5, 2 * dot(p, k) - 8)) for k in pair]
        q = [10 + f[i] + h[i] - h[i - 1] for i in range(3)]
        assert sum(q) == 38 and min(q) >= 0
        assert all(dot(f, q) + s[i] * q[i] >= 24 * (f[i] + s[i]) for i in range(3))
        total += 1
    print("Eight-voter profiles", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    # The two rows are weighted here by 1 and 16/9 because features are
    # absolute welfares and the two comparison welfares differ.
    assert lower([(0, 0, 4, 0, 4, 0), (4, 0, 1, 0, 0, 3)], [9, 16]) == F(19, 12)
    eight()
    five = [
        (0, 0, 768, 0, 768, 0),
        (768, 0, 193, 0, 0, 575),
        (632, 0, 294, 0, 0, 610),
        (782, 0, 122, 57, 0, 575),
        (754, 0, 207, 0, 0, 575),
    ]
    weights = [43885615875, 76464193536, 420446208, 807665664, 776601600]
    assert lower(five, weights) == F(278820650505, 176097230086) > F(19, 12)

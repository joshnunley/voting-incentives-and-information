"""Independent cover in integer ballot units. No calls to boxes or poly.

Each corner is tested at tau = 0, 1/2, 1 by evaluating the three scores
directly. The branch order, tie breaking, bisections and initial cuts
differ from the original proof search. Interior margins may be infeasible.
"""
from fractions import Fraction
from functools import cache
from itertools import product
import approx

if not __debug__:
    raise RuntimeError("keep assertions enabled")

S = 10**14
A = 63922199860700
B = 90165299595258
C = 110000000000000
E = 15139814827
radius = 10000
assert approx.scale == 10**15


@cache
def response(x):
    if x < 0:
        return -response(-x)
    if x > C:
        return response(C) + 13 * (min(x, 2*S)-C) // 20
    coeff, center = (
        (approx.A, 0) if x <= A else
        (approx.B, S*4//5) if x <= B else (approx.C, S)
    )
    u = Fraction(x-center, S)
    value = sum(a*u**i for i, a in enumerate(coeff))
    return (value*S) // approx.scale


def evaluate(v, l, r, b, z):
    # v,l,r,b,z have denominator D. Scores have denominator 24*D^2.
    D = 2*S
    a, c = 4*D+v-b-z, l-v+z
    d, g = r-l+b, 4*D-r-b-z
    f = a+b, c+d, z+g
    w = a+b+c+z, c+d, z+g
    assert sum(f) == 8*D
    ab, ac, bc = a+b+z-4*D, a+b+c-4*D, a+c+d-4*D
    assert (ab, ac, bc) == (v, l, r)
    assert not (v % 2 or l % 2 or r % 2)
    x, y, h = (2*response(t//2) for t in (ab, ac, bc))
    increments = (x+y, h-x, -h-y)
    for e in (2*(E-radius), 2*(E+radius)):
        scores = [8*(15*D-e)*D + 3*(4*D+e)*m + 24*D*t
                  for m, t in zip(f, increments)]
        assert sum(scores) == 19*24*D**2
        yield sum(s*t for s, t in zip(scores, w)) - (288*D-4*e)*D*w[0]


def quadratic(start, middle, finish):
    # The floor is a lower bound including when the minimum is negative.
    high = 2*start + 2*finish - 4*middle
    slope = finish-start-high
    assert high >= 0
    if slope >= 0:
        return start
    if slope + 2*high <= 0:
        return finish
    return (4*high*start - slope*slope)//(4*high)


@cache
def lower(v, l, r, m, M, diagonal):
    # At a corner M-m may be negative. Keep the signed segment.
    def val(t):
        b = 2*m+t*(M-m)
        return tuple(evaluate(2*v, 2*l, 2*r, b, 2*(M-m) if diagonal else 0))
    if diagonal:
        return min(val(0))
    return min(quadratic(*triple) for triple in zip(val(0), val(1), val(2)))


def chart(i, diagonal, cube):
    (v, V), (l, L), (r, R) = cube
    if diagonal:
        return 'tie' if max(abs(y) for pair in cube for y in pair) <= S//250 else ''
    if 0 <= v and V <= 18*S//100 and 65*S//100 <= l and L <= 8*S//10 and 84*S//100 <= r and R <= 12*S//10:
        return 'J'
    if l < 3*S//4 or L > C or r < 4*S//5 or R > C:
        return ''
    if v >= -C and V <= 0:
        case = 'D'
    elif v >= 0 and V <= S//20 and r >= 99*S//100 and R <= 102*S//100:
        case = 'opposite'
    else:
        return ''
    if i:
        return case
    derivative = 142 if l >= 903*S//1000 else 245
    linear = max(50*V, 51*V) + 100*(response(V)+response(R)) + 2*derivative*R
    return case if linear + S//100 < 500*S else ''


def corner_test(i, j, diagonal, cube):
    total = sum((y-x)**2 for x, y in cube)
    threshold = 24*(2*S)**3//10**6 + 24*8*S*5*total
    for v, l, r in product(*cube):
        m = i*(l-r)
        M = (4*S-r) if j else (4*S+v)
        if lower(v, l, r, m, M, diagonal) < threshold:
            return False
    for x, y in cube:
        assert 100*abs(response(y)-response(x)) <= 251*(y-x)
    return True


def verify():
    # Extra cut at .84. Only affine segments or one polynomial per edge.
    pos = [A, 84*S//100, B, C, 2*S, 4*S]
    edges = [-x for x in reversed(pos)] + [0] + pos
    parts = list(zip(edges[:-1], edges[1:]))
    for i, j, diagonal in product(range(2), repeat=3):
        counts = dict(empty=0, tie=0, J=0, D=0, opposite=0, corners=0, split=0)
        stack = list(product(parts, repeat=3))
        while stack:
            cube = stack.pop()
            (v, V), (l, L), (r, R) = cube
            if (v > L or (L < r if i else l > R) or
                    (V+R < 0 if j else v+r > 0) or
                    max(0, l-R) > min(4*S+V, 4*S-r)):
                counts['empty'] += 1
                continue
            region = chart(i, diagonal, cube)
            if region:
                counts[region] += 1
                continue
            if corner_test(i, j, diagonal, cube):
                counts['corners'] += 1
                continue
            _, k = max((y-x, k) for k, (x, y) in enumerate(cube))
            a, b = cube[k]
            pivot = (a+b+1)//2
            assert a < pivot < b, (i, j, diagonal, cube)
            for pair in ((a, pivot), (pivot, b)):
                stack.append(cube[:k]+(pair,)+cube[k+1:])
            counts['split'] += 1
        assert sum(counts.values()) == len(parts)**3 + 2*counts['split']
        print(i, j, diagonal, counts, flush=True)
    print('independent cover passed', lower.cache_info().currsize, 'corner keys')


if __name__ == '__main__':
    verify()

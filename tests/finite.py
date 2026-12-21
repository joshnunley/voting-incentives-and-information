"""Exact certificates of optimal strategyproof welfare for prescribed n.

Variables in order: constant, alpha, positive half of g from center to
edge, rho. Every row is nonnegative. The machine proof uses no LP solver.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('keep assertions enabled')

path = Path(__file__).with_name("finite.json")


def margin(n, k):
    j = 2*k-n
    return 1+(abs(j)+1)//2, (j > 0)-(j < 0)


def profiles(n):
    for cuts in combinations(range(n+5), 5):
        yield tuple(y-x-1 for x, y in zip((-1,)+cuts, cuts+(n+5,)))


def row(n, key):
    v = [0]*(3+(n+1)//2)
    if key == 'bottom':
        v[0], v[1], v[-2] = 1, -1, -6
    elif isinstance(key, str):
        tag, k = key.split()
        assert tag in ('lower', 'upper') and 0 <= int(k) < n
        v[1] = int(tag == 'upper')
        for j, delta in [(int(k)+1, n), (int(k), -n)]:
            i, s = margin(n, j)
            v[i] += delta*s
    else:
        assert len(key) == 6 and min(key) >= 0 and sum(key) == n
        a, b, c, d, h, z = key
        f, j, k, t = a+b, c+d, h+z, a+b+c+h
        v[0] = n*(t+j+k)
        v[1] = 3*(t*f+j*j+k*k) - v[0]
        for count, w in [(f+h, t-j), (f+c, t-k), (a+j, j-k)]:
            i, s = margin(n, count)
            v[i] += 3*n*w*s
        v[-1] = -3*n*t
    return v


def constraints(n):
    for key in ['bottom']+[f'{tag} {k}' for k in range(n) for tag in ('lower', 'upper')]:
        yield key, row(n, key)
    for key in profiles(n):
        yield key, row(n, key)


def verify(n, record):
    x = [F(1)] + [F(s) for s in record['primal']]
    assert len(x) == 3+(n+1)//2 and 0 < x[-1] <= 1
    scale = lcm(*(t.denominator for t in x))
    values = [int(t*scale) for t in x]
    count = 0
    for key, c in constraints(n):
        assert sum(i*j for i, j in zip(values, c)) >= 0, (n, key, 'primal')
        count += 1
    assert count == 2*n+1+comb(n+5,5)
    total = [F(0)]*len(x)
    for key, w in record['dual']:
        coeff = row(n, key)
        weight = F(w)
        assert weight > 0 and all(type(v) is int for v in coeff)
        total = [a+weight*b for a, b in zip(total, coeff)]
    assert total == [x[-1]]+[0]*(len(x)-2)+[-1], (n, total, 'dual')
    print(n, x[-1], 1/x[-1], count, len(record['dual']), flush=True)
    return x


if __name__ == '__main__':
    data = json.loads(path.read_text())
    assert list(data) == list(map(str, range(1,25)))
    print("n welfare distortion rows dual_support")
    for key, record in data.items():
        verify(int(key), record)

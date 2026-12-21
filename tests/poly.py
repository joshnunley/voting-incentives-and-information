"""Univariate rational polynomials for the exact sign checks."""

from fractions import Fraction as F
from math import gcd, lcm


class Poly:
    def __init__(self, c, d=1):
        if isinstance(c, (int, F)):
            d, c = c.denominator, [c.numerator]
        assert all(type(v) is int for v in c) and type(d) is int and d > 0
        m = gcd(d, *c)
        self.c = tuple(i // m for i in c)
        self.d = d // m

    def __add__(self, other):
        b = other if isinstance(other, Poly) else Poly(other)
        d = lcm(self.d, b.d)
        m, n = d // self.d, d // b.d
        c = [m * x for x in self.c] + [0] * max(0, len(b.c) - len(self.c))
        for i, v in enumerate(b.c):
            c[i] += n * v
        return Poly(c, d)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c], self.d)

    def __sub__(self, b):
        return self + -b

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Poly):
            b = Poly(b)
        c = [0] * (len(self.c) + len(b.c) - 1)
        for i, x in enumerate(self.c):
            if x:
                for j, y in enumerate(b.c):
                    c[i + j] += x * y
        return Poly(c, self.d * b.d)

    __rmul__ = __mul__

    def __truediv__(self, d):
        return self * F(1, d)

    def der(self):
        return Poly([i * v for i, v in enumerate(self.c) if i] or [0], self.d)

    def __call__(self, x):
        z = self.c[-1]
        for i in self.c[-2::-1]:
            z = z * x + i
        return z / self.d if isinstance(z, Poly) else F(z, self.d)

    def signs(self, left, right):
        # ordinary coefficients after x = (left + t right)/(1+t), t>=0
        left, right = F(left), F(right)
        assert left <= right
        m = lcm(left.denominator, right.denominator)
        a, b = int(m * left), int(m * right)
        dst = [self.c[-1]]
        scale = [1]
        for c in self.c[-2::-1]:
            scale = [m * (u + v) for u, v in zip(scale + [0], [0] + scale)]
            dst = [
                a * u + b * v + c * s for u, v, s in zip(dst + [0], [0] + dst, scale)
            ]
        return dst

    def positive(self, a, b, depth=0):
        a, b = F(a), F(b)
        r = self.signs(a, b)
        if min(r) >= 0:
            return
        if r[0] < 0 or r[-1] < 0 or depth >= 15:
            raise ValueError(
                a, b, float(self(a)), float(self((a + b) / 2)), float(self(b))
            )
        mid = (a + b) / 2
        self.positive(a, mid, depth + 1)
        self.positive(mid, b, depth + 1)

    def between(self, a, b, u, v):
        (self - F(u)).positive(a, b)
        (F(v) - self).positive(a, b)


X = Poly([0, 1])

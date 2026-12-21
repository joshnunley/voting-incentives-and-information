"""Certificate for the contraction residual, minimizing regions and slopes.

All inputs are exact. No numerical polynomial fitting is needed to replay
the proof in sharp.tex. Every assertion concerns a rational number or
the sign of a univariate rational polynomial on a closed interval.
"""

from poly import F, Poly, X
import approx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
p, q = F(".639221998607"), F(".90165299595258")
end = F("1.1")
e = F(".00015139814827")
c = F(1, 2) + e / 8
err = F(1, 10**12)
grad = F(1, 10**7)


def shifted(v, d):
    return Poly(v, approx.scale)(X - F(d))


A = shifted(approx.A, 0)
B = shifted(approx.B, ".8")
C = shifted(approx.C, 1)
R = shifted(approx.RA, 0)
S = shifted(approx.RB, ".8")
V = shifted(approx.V, 1)
L = shifted(approx.L, 1)
pieces = [(F(0), p, A), (p, q, B), (q, end, C)]


def D(x, y, U, H):
    val = (
        (y - 1) * (y - 8)
        + e * (y * y / 4 - 2 * y / 3 + 2)
        + (3 - 5 * e / 6 + c * y) * x
        + c * x * x
        + (4 * y + x - 4) * H(y)
        - (4 - x) * U
    )
    slope = (
        2 * y
        - 9
        + e * (y / 2 - F(2, 3))
        + c * x
        + 4 * H(y)
        + (4 * y + x - 4) * H.der()(y)
    )
    return val, slope


def J(r, v, l, H):
    b = 8 - 3 * v - 5 * l - 4 * r + v * v / 2 + r * r - r * v + l * v / 2
    g = l * v / 8 + l / 3 + r * r / 4 - r * v / 4 - r + v * v / 8 + 5 * v / 6 + 2
    val = b + e * g + (4 + l - r + v) * A(v) + (l + r) * B(l) + (2 * r - v - 4) * H
    s = (
        v
        - 3
        - r
        + l / 2
        + e * (l / 8 - r / 4 + v / 4 + F(5, 6))
        + A(v)
        + (4 + l - r + v) * A.der()(v)
        - H
    )
    t = c * v - 5 + e / 3 + A(v) + B(l) + (l + r) * B.der()(l)
    return val, s, t


def residual():
    # Strong convexity of each extended branch in its minimization variables.
    for H, lo, hi in [(B, ".8", ".925"), (C, ".84", "1.1")]:
        for x in [F(0), end]:
            d2 = 4 * c + 8 * H.der() + (4 * X + x - 4) * H.der().der()
            (d2 - 8).positive(lo, hi)
    A.der().between("-.04", ".18", "1.2", "1.5")
    A.der().der().between("-.04", ".18", ".75", "1.1")
    B.der().between(".65", ".81", "2", "2.3")
    B.der().der().between(".65", ".81", "1.3", "1.7")
    # For J use comparator polynomial C in the last term always.
    V.between(".84", end, "-.04", ".18")
    L.between(".84", end, ".65", ".81")
    V.between(q, end, 0, ".18")
    L.between(q, end, ".65", ".8")
    val, s, t = J(X, V, L, C)
    s.between(".84", end, -grad, grad)
    t.between(".84", end, -grad, grad)
    val.between(".89", end, -err, err)
    val.between(".84", ".89", -grad, grad)
    (C - B - F(".01")).positive(".84", ".89")
    (C - B + err / 4).positive(".84", q)
    # For each D branch, stationary point may be outside the interval.
    R.between(0, end, ".84", end)
    R.between(0, p, q, end)
    S.between(".47", end, ".8", ".925")
    S.between(p, q, ".8", q)
    for H, Y, lo, slot in [(B, S, F(".47"), 1), (C, R, F(0), 0)]:
        value, s = D(X, Y, 0, H)
        s.between(lo, end, -grad, grad)
        for j, (a, b, P) in enumerate(pieces):
            a = max(lo, a)
            gap = value - (4 - X) * P
            (gap + err).positive(a, b)
            if j == slot:
                (err - gap).positive(a, b)
    # To the left, D_B minimized at q.
    d, s = D(X, q, A, B)
    (-s).positive(0, ".47")
    (d - F(".0001")).positive(0, ".47")
    print("residual verified")


def local():
    # Each gap here exceeds 10^-4, allowing 10^-7 perturbations.
    z = F(1, 10000)
    db = D(X, S, 0, B)[0]
    dc = D(X, R, 0, C)[0]
    for a, b, H in pieces[1:]:
        (dc - (4 - X) * H - z).positive(max(F(".69"), a), b)
    (db - (4 - X) * C - z).positive(".903", end)
    (C - B - z).positive(".84", ".90")
    # Branches and inclusion in the three compact sets.
    R.between(0, ".09", ".992", "1.008")
    R.between(0, 0, "1.006", "1.007")
    S.between(".69", ".9", ".85", ".89")
    V.between(".99", "1.02", ".064", ".084")
    L.between(".99", "1.02", ".713", ".728")
    # Bounds on values of the fixed point and first derivatives of guides.
    for P, l, r, u, v in [
        (A, "0", ".09", "-.001", ".124"),
        (A, ".05", ".09", ".066", ".124"),
        (A, "0", ".18", "-.001", ".26"),
        (B, ".65", ".8", "1.06", "1.39"),
        (B, ".69", ".76", "1.14", "1.30"),
        (B, ".84", ".90", "1.47", "1.62"),
        (C, ".99", "1.02", "1.71", "1.76"),
        (C, "1", "1", "1.73", "1.732"),
        (C, "1.1", "1.1", "1.86", "1.863"),
    ]:
        P.between(l, r, F(u) + z, F(v) - z)
    for a, b, H in pieces:
        H.der().between(a, b, "1", "2.5")
        H.der().der().between(a, b, "0", "2.5")
    # The guide for H'(x) when D_B is active.
    dprime = 3 - 5 * e / 6 + c * S + 2 * c * X + B(S) + B
    for a, b in [(".75", ".9"), (".9", ".903")]:
        (F("2.43") * (4 - X) - dprime).positive(a, b)
        (dprime - F("2.13") * (4 - X)).positive(a, b)
    # The guide for H'(x) when J is active.
    jprime = 2 * X - 4 - V + e * (X / 2 - V / 4 - 1) - A(V) + B(L) + 2 * C
    (F("1.41") * (4 - 2 * X + V) - jprime).positive(".90", end)
    (jprime - F("1.05") * (4 - 2 * X + V)).positive(".90", end)
    print("case and slope bounds verified")


def extra():
    assert A(0) == 0
    assert abs(A(p) - B(p)) < F(1, 10**13)
    assert abs(B(q) - C(q)) < F(1, 10**13)
    (B - C).between(".90", ".903", "-.003", ".003")
    for a, b, H, l, h, cl in [
        (".05", ".09", A, "1.30", "1.45", ".75"),
        (".69", ".76", B, "2", "2.3", "1.2"),
        (".84", ".90", B, "2.2", "2.5", "0"),
        (".99", "1.02", C, "1.05", "1.40", "0"),
    ]:
        H.der().between(a, b, l, h)
        (H.der().der() - F(cl)).positive(a, b)
    assert B(F(".8")) > F("1.38") + F(1, 10**8)
    assert B(F(".9")) > F("1.61") + F(1, 10**8)
    assert B(F(".75")) > F("1.27") + F(1, 10**8)
    assert A(F(".004")) < F(".006") - F(1, 10**8)
    delta = F(1, 10**10)
    assert F("1.5833366626955") < 19 / (12 - (e - delta) / 6)
    assert 19 / (12 - (e + delta) / 6) < F("1.5833366627000")
    print("breakpoints, initial slopes and value interval verified")


if __name__ == "__main__":
    residual()
    local()
    extra()

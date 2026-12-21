"""Additional rational inputs to Guide, Tube and the chart arguments.

All endpoints are exact. First run cert.py, whose curvature and trial
error bounds imply the distance cutoffs used here. See VERIFY.md.
"""
from cert import A, B, C, R, S, V, L, X, F, p, q, end, e, c, pieces, err, grad

if not __debug__:
    raise RuntimeError("assertions must be enabled")

# Columns: lower x, upper x, lower slope, upper slope.
bands = [
    ("0", "1.1", "0", "4"),
    ("0", ".004", "1.30", "1.36"),
    (".05", ".09", "1.30", "1.45"),
    (".69", ".76", "2", "2.3"),
    (".84", ".90", "2.2", "2.5"),
    (".99", "1.02", "1.05", "1.40"),
    (".75", ".90", "2.1", "2.45"),
    (".90", "1.1", "1", "2.45"),
    (".903", "1.1", "1", "1.42"),
]


def test():
    # Strict lower endpoint on the C branch avoids a change of guide at q.
    R.between(0, p, q + err, end)
    for a, b, H in pieces:
        H.between(a, b, "-.001", "1.99")
    C.der().between(".84", "1.1", "0", "2.5")
    B.der().between(".8", ".925", "0", "2.6")
    # After subtracting 3*d^2 for D and d^2 per coordinate for J.
    assert 3*F(".0002")**2 - err - grad**2/4 > F("1e-7")
    assert F(".0004")**2 - 2*err - grad**2 > F("1e-7")
    assert (c + F("2.6")) * F(".0002") + F(".0002") <= F(".001")
    assert (1 + e/4 + F("1.5") + 4 + F("2.3"))*F(".0004") + F(".0002") <= F(".004")
    n = 0
    for row in bands:
        a, b, lo, hi = map(F, row)
        for left, right, H in pieces:
            for branch, start, stop, trial, child in [
                ("R", 0, F(".69"), R, C),
                ("S", F(".47"), F(".903"), S, B),
                ("J", F(".90"), end, None, None),
            ]:
                u, w = max(a, left, start), min(b, right, stop)
                if u > w or (branch == "J" and w == start) or (branch != "J" and u == stop):
                    continue
                if branch == "J":
                    val = 2*X - 4 - V + e*(X/2-V/4-1) - A(V) + B(L) + 2*H
                    den = 4 + V - 2*X
                    guard = F(".004")
                else:
                    val = 3 - 5*e/6 + c*trial + 2*c*X + child(trial) + H
                    den = 4 - X
                    guard = F(".001")
                (val - lo*den - guard).positive(u, w)
                (hi*den - val - guard).positive(u, w)
                n += 1
    print("slope tubes", len(bands), "intervals", n, "pieces passed")


if __name__ == "__main__":
    test()

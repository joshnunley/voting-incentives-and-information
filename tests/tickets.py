"""Exhaustive checks of the ticket refinements at eight voters.

Rebuild rank and pair counts directly from the six preference orders.
Checks the allocation for each possible lie with one ballot removed.
No external library is needed.
"""
from itertools import combinations_with_replacement, permutations
from math import comb

if not __debug__:
    raise RuntimeError("Use Python without -O")
orders = list(permutations(range(3)))


def counts(v):
    rows = [orders[i] for i in v]
    first = [sum(o[0] == i for o in rows) for i in range(3)]
    second = [sum(o[1] == i for o in rows) for i in range(3)]
    return rows, first, second


def truth(v):
    rows, first, _ = counts(v)
    def tickets(i):
        total = 10 + first[i]
        for j in range(3):
            if i != j:
                k = sum(o.index(i) < o.index(j) for o in rows)
                total += min(5, max(-5, 2 * k - 8))
        return total
    answer = [tickets(i) for i in range(3)]
    assert min(answer) >= 0 and sum(answer) == 38
    return answer


def enough(q, s, f, num, den):
    w = sum(a*b for a, b in zip(q, f))
    return all(den * (w + a*b) >= num * sum(q) * (b+c)
               for a, b, c in zip(q, s, f))


def lotteries(m):
    return [(i, j, m-i-j) for i in range(m+1) for j in range(m-i+1)]


if __name__ == "__main__":
    choices = {m: lotteries(m) for m in (3, 6, 9, 12, 15)}
    failures = {m: 0 for m in choices}
    used = {}
    nprofiles = 0
    for v in combinations_with_replacement(range(6), 8):
        nprofiles += 1
        rows, f, s = counts(v)
        assert enough(truth(v), s, f, 12, 19)
        for m in choices:
            feasible = next((q for q in choices[m] if enough(q, s, f, 2, 3)), None)
            if feasible is None:
                failures[m] += 1
            else:
                key = (m, *f, *s)
                assert used.setdefault(key, feasible) == feasible
    assert nprofiles == comb(13, 5) == 1287
    assert failures == {3: 48, 6: 12, 9: 0, 12: 0, 15: 0}
    print("Eight-voter count profiles", nprofiles)
    print("Failed profiles by number of tickets at guarantee 2/3", failures)
    ntests = 0
    for others in combinations_with_replacement(range(6), 7):
        answers = [truth(others+(i,)) for i in range(6)]
        for (top, middle, bottom), honest in zip(orders, answers):
            for alternative in answers:
                assert alternative[top] <= honest[top]
                assert honest[bottom] <= alternative[bottom]
                ntests += 1
    assert ntests == comb(12, 5)*36
    print("Ordered report comparisons at 38 tickets including identical reports", ntests)

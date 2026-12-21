"""Second finite LP calculation in ticket units, using permutations."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, lcm
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError('enable assertions')

orders = list(permutations(range(3)))
rows = [[i for i, order in enumerate(orders) if order[0] == k] for k in range(3)]
middle = [[i for i, order in enumerate(orders) if order[1] == k] for k in range(3)]
pairs = [[(j, [i for i, order in enumerate(orders) if order.index(k)<order.index(j)])
          for j in range(3) if j != k] for k in range(3)]
values = """1 2/3 2/3 2/3 11/17 23/36 11/17 12/19 643/1004 567/893 1532/2411 40/63
4694/7403 475/751 37757/59445 12/19 4300/6783 8167/12903 238101/376231 498/787
508/803 2268/3589 214431/338669 12/19""".split()


def compositions(n, width):
    if width == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,width-1):
                yield (i,)+tail


def rule(n, vector):
    total, alpha, *half, goal = vector
    pay = [-u for u in reversed(half)] + ([0] if n%2 == 0 else []) + half
    assert len(pay) == n+1
    return total, alpha, pay, goal


def scores(n, rule_data, mass):
    total, alpha, pay, goal = rule_data
    top = [sum(mass[i] for i in rr) for rr in rows]
    second = [sum(mass[i] for i in rr) for rr in middle]
    p = [n*(total-alpha)+3*alpha*t + 3*n*sum(
        pay[sum(mass[i] for i in ij)] for _,ij in pairs[k]) for k,t in enumerate(top)]
    assert sum(p) == 3*n*total
    base = sum(x*y for x,y in zip(top,p))
    return p, [base + y*s-3*n*goal*(t+s) for y,t,s in zip(p,top,second)]


def dual_value(n, rec, z):
    data = rule(n,z)
    total, alpha, pay, _ = data
    result = F(0)
    for key,w in rec['dual']:
        if isinstance(key, list):
            _, gap = scores(n,data,key)
            amount = gap[0]
        elif key == 'bottom':
            amount = total-alpha+6*pay[0]
        else:
            step, j = key.split()
            amount = n*(pay[int(j)+1]-pay[int(j)])
            if step == 'upper':
                amount += alpha
        result += F(w)*amount
    return result


def run():
    data = json.loads(Path(__file__).with_name('finite.json').read_text())
    count = 0
    for n,rho in enumerate(values,1):
        rec = data[str(n)]
        v = [F(1)] + list(map(F,rec['primal']))
        assert v[-1] == F(rho)
        d = lcm(*(x.denominator for x in v))
        rr = rule(n, [int(d*x) for x in v])
        assert all(n*(b-a) >= max(0,-rr[1]) for a,b in zip(rr[2],rr[2][1:]))
        for j in range(len(v)):
            value = dual_value(n, rec, [int(i==j) for i in range(len(v))])
            assert value == (F(rho) if not j else -1 if j == len(v)-1 else 0)
        seen = 0
        for mass in compositions(n,6):
            p, gap = scores(n,rr,mass)
            assert min(p+gap) >= 0
            seen += 1
        assert seen == comb(n+5,5)
        count += seen
    print('permutation replay', count, 'profiles, all three comparisons and 24 dual identities')


if __name__ == '__main__':
    run()

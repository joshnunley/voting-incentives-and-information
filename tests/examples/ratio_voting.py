"""Calculate the lotteries in 'The cost of incentives and information in utilitarian voting'.

Run with Python 3.9+, NumPy and SciPy. Candidate indexes are 0 through m-1.
The LP below implements the sufficient certificates in the paper. It does
not try to minimize the exact distortion on an individual election.
"""
from math import isqrt, sqrt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def orders(ballots):
    array = np.asarray(ballots)
    if array.ndim != 2 or len(array) == 0 or array.shape[1] < 2:
        raise ValueError("Expected at least one complete ballot over at least two names")
    if not np.issubdtype(array.dtype, np.integer) or not np.all(
            np.sort(array, axis=1) == np.arange(array.shape[1])):
        raise ValueError("Use a permutation of 0,...,m-1 on every ballot")
    return array


def lottery(ballots, mode="joint"):
    """Return the lottery and a dictionary of per-domain distortion bounds.

    Modes are 'sum', 'range', 'balanced' and 'joint' (sum with range).
    The program budgets uniform mass, plurality-winner mass (counted as
    a baseline only under unit range), candidate masses, then slacks.
    """
    votes = orders(ballots)
    n, m = votes.shape
    if mode not in ("sum", "range", "balanced", "joint"):
        raise ValueError("Unrecognized domain")
    targets = ({"sum": 1/1.092105638043495, "range": 1/sqrt(2)}
               if mode == "joint" else {mode: 1.0})
    first = np.bincount(votes[:, 0], minlength=m) / n
    favorite = int(first.argmax())
    k = len(targets)
    cols = 2 + m + k*n*m
    rows = k*m + k*n*m
    entries, rhs, cost = [], np.zeros(rows), np.zeros(cols)
    cost[:m+2] = 1
    for l, (domain, target) in enumerate(targets.items()):
        for a in range(m):
            row = l*m + a
            entries.append((row, 0, -1/m))
            if domain == "range":
                entries.append((row, 1, -first[favorite]))
        for i, vote in enumerate(votes):
            for r, a in enumerate(vote, start=1):
                index = (l*n+i)*m+a
                slack = 2+m+index
                row = k*m+index
                cap = 1/r if domain == "sum" else 1
                entries.append((l*m+a, slack, cap/n))
                entries.append((row, slack, -1))
                entries.extend((row, 2+b, -1) for b in vote[:r])
                rhs[row] = -target
    rr, cc, data = zip(*entries)
    matrix = coo_matrix((data, (rr, cc)), shape=(rows, cols)).tocsr()
    res = linprog(cost, A_ub=matrix, b_ub=rhs, bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    if np.max(matrix @ res.x - rhs) > 1e-7:
        raise ArithmeticError("Large LP residual")
    p = res.x[2:2+m] + res.x[0]/m
    p[favorite] += res.x[1]
    return p / p.sum(), {d: res.fun/v for d, v in targets.items()}


def truthful(ballots, B=0.588217270954832, H=0.235348187135503):
    """The two rank lists in the strategyproof theorem, without balanced insurance.

    Defaults are the common relative optimum. Use B=H=1/2 for unit sum,
    B=2/3 and H=0 for unit range. Shares must be fixed before voting.
    """
    if not (B > 0 and H >= 0 and B + H <= 1):
        raise ValueError("Require B > 0, H >= 0, B+H <= 1")
    votes = orders(ballots)
    n, m = votes.shape
    h, k = m**(1/3), isqrt(m)
    c = (12 * B**2 * (1-B-H))**(1/3)
    j = np.arange(1, m+1)
    scores = np.maximum(c - B*j/h, 0)**2/(4*B*h)
    scores[:k] += H / (j[:k] * (1/j[:k]).sum())
    p = np.full(m, (1-scores.sum())/m)
    for vote in votes:
        p[vote] += scores/n
    return p


def short_strategyproof(prefixes, m, domain="sum"):
    """Strategyproof point lotteries for top-t ballots, using only m,t.

    The returned probabilities implement the leading-order bounds. The
    rule does not require a limiting growth rate as input.
    """
    votes=np.asarray(prefixes)
    if (votes.ndim!=2 or len(votes)==0 or not 1<=votes.shape[1]<=m or m<2
            or not np.issubdtype(votes.dtype,np.integer)
            or votes.min()<0 or votes.max()>=m
            or np.any(np.diff(np.sort(votes,axis=1),axis=1)==0)):
        raise ValueError("Expected equal-length prefixes of strict rankings on 0,...,m-1")
    n,t=votes.shape
    j=np.arange(1.,t+1)
    if domain=="sum":
        c=sqrt(m/np.log(m))/(t+1)
        y=(c+sqrt(c*c+2))/2
        H=1/(1+2*y*y)
        s=(j<=isqrt(m))/j
        s*=H/s.sum()
    elif domain=="range":
        if t**6<m:
            s=np.full(t,min(.5,t*(t+1)**2/m)/t)
        else:
            h=m**(1/3)
            B=max(2/3,12/(12+((t+1)/h)**3))
            c=(12*B**2*(1-B))**(1/3)
            s=np.maximum(c-B*j/h,0)**2/(4*B*h)
    else:
        raise ValueError("Expected domain 'sum' or 'range'")
    out=np.full(m,(1-s.sum())/m)
    for vote in votes:
        out[vote]+=s/n
    return out


def profile_distortion(ballots, p, domain):
    """Independent numeric check via prefix utilities for every rival.

    The search solves max_{a,u} w_a-D*w(p) = 0 by bisection. Each feasible
    utility vector is a mixture of prefixes under the chosen normalization.
    """
    votes = orders(ballots)
    p = np.asarray(p)
    n, m = votes.shape
    if p.shape != (m,) or p.min() < 0 or abs(p.sum()-1) > 1e-8:
        raise ValueError("Expected a probability vector")
    if domain not in ("sum", "range"):
        raise ValueError("Profile check supports 'sum' or 'range'")
    indices = np.arange(1, m + int(domain == "sum"))
    denom = indices if domain == "sum" else np.ones(m-1)
    prefix = p[votes].cumsum(axis=1)[:, :len(indices)]
    ranks = votes.argsort(axis=1) + 1
    covered = (ranks[:, :, None] <= indices).astype(float)

    def gap(d):
        shortfall = (covered - d*prefix[:, None, :]) / denom
        return shortfall.max(axis=2).mean(axis=0).max()

    if np.all(prefix[:, 0] == 0):
        return float("inf")
    lo, hi = 1., 2.
    while gap(hi) > 0:
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        if gap(mid) > 0:
            lo = mid
        else:
            hi = mid
    return hi


def run_demo():
    profile = [[0, 1, 2, 3, 4], [1, 2, 4, 0, 3], [3, 1, 0, 2, 4],
               [2, 1, 4, 3, 0], [0, 3, 2, 1, 4]]
    for mode in ("sum", "range", "joint", "balanced"):
        p, bounds = lottery(profile, mode)
        print(mode, "lottery", p.round(6))
        for domain in ("sum", "range"):
            if domain in bounds or "balanced" in bounds:
                d = profile_distortion(profile, p, domain)
                bound = bounds.get(domain, bounds.get("balanced"))
                assert d <= bound + 1e-7
                print(f"  {domain} profile distortion {d:.6f}, certificate {bound:.6f}")
    print("strategyproof common lottery", truthful(profile).round(6))


if __name__ == "__main__":
    run_demo()

"""Exact finite tests for the overlapping information and incentive frontiers."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product, combinations
from math import prod

def masks(sizes):
    g=[range(sum(sizes[:j]),sum(sizes[:j+1])) for j in range(len(sizes))]
    return g

def place(m,sizes,distinguished):
    gs=masks(sizes)
    eps=F(1,min(sizes))
    alpha=[(1-eps)/k for k in sizes]
    partial=Counter()
    for v in product(*gs):
        row=tuple(-1 if a==distinguished else a for a in v)
        partial[row]+=(1-eps)/prod(sizes)
    free=[-1]*len(sizes)
    if distinguished is None:
        partial[tuple(free)]+=eps
    else:
        j=next(i for i,g in enumerate(gs) if distinguished in g)
        partial[tuple(free)]+=eps-alpha[j]
        free[j]=distinguished
        partial[tuple(free)]+=alpha[j]
    K=sum(sizes)
    f=m-K
    assert f>=1+len(gs)
    full=Counter()
    # Cyclic orders suffice for uniform first moments.
    for row,w in partial.items():
        unused=sorted(set(range(K))-set(row))
        for shift in range(K):
            ballot=[-1]*m
            ballot[1:1+len(gs)]=row
            for i,x in enumerate(unused):
                ballot[f+(i+shift)%K]=x
            for b in range(f):
                fillers=iter(K+(b+i)%f for i in range(f))
                vote=tuple(next(fillers) if v<0 else v for v in ballot)
                assert sorted(vote)==list(range(m))
                full[vote]+=w/(K*f)
    return full

def restore(m,eps,law,base):
    plus,minus=law-base,base-law
    e=sum(plus.values())
    assert e==sum(minus.values()) and e<=2*eps
    extra=Counter()
    for changes,rev in [(plus,True),(minus,False)]:
        for ballot,p in changes.items():
            for i in range(m):
                z=ballot[i:]+ballot[:i]
                extra[z[::-1] if rev else z]+=p/m
    # A cyclic order and its reverse have uniform positions and pair ties.
    order=tuple(range(m))
    for i in range(m):
        v=order[i:]+order[:i]
        extra[v]+=(2*eps-e)/m
        extra[v[::-1]]+=(2*eps-e)/m
    assert sum(extra.values())==4*eps
    return extra

def tables(law):
    ranks=defaultdict(F)
    pairs=defaultdict(F)
    for vote,w in law.items():
        for j,a in enumerate(vote):
            ranks[a,j]+=w
        for a,b in combinations(vote,2):
            pairs[a,b]+=w
    return ranks,pairs

def check(m,sizes,norms):
    gs=masks(sizes)
    K=sum(sizes)
    eps=F(1,min(sizes))
    alpha=[(1-eps)/k for k in sizes]
    reference=place(m,sizes,None)
    observed=None
    raw_ranks,raw_pairs=tables(reference)
    pairdiff=False
    welfare=[F(0)]*m
    numerator=F(0)
    for group,g in enumerate(gs):
        pos=group+2
        a=norms[group]
        weight=a/alpha[group]
        for name in g:
            profile=place(m,sizes,name)
            rank,pair=tables(profile)
            assert rank==raw_ranks
            pairdiff|=pair!=raw_pairs
            for v,w in profile.items():
                length=pos if v[pos-1]==name else 1
                if length>1: assert all(t>=K for t in v[:length-1])
                price=weight*w/(a if length>1 else 1)
                for c in v[:length]:
                    welfare[c]+=price
                    if c==name: numerator+=price
            extra=restore(m,eps,profile,reference)
            seen=tables(profile+extra)
            if observed is None: observed=seen
            else: assert seen==observed
    assert pairdiff and numerator==K
    assert all(v==1 for v in welfare[:K])
    assert len(set(welfare[K:]))==1
    bound=sum(len(g)*(norms[j]/alpha[j]+(j+2)-norms[j])
              for j,g in enumerate(gs))/(m-K)
    assert max(welfare[K:])==bound-F(K,m-K)
    t=sum(len(g)*norms[j]/alpha[j] for j,g in enumerate(gs))
    assert max(welfare)+4*eps*t/m<=max(1,bound)+4*eps*t/m
    print(m,sizes,'identical corrected tables for',K,'rivals; exact columns',1,welfare[-1])

def curvature():
    # Verify the stationary mass and tangent identities, including inactive ranks.
    count=0
    for m in [5,17,129,3000]:
        for j in range(1,min(16,m)+1):
            for a in [F(1),F(j),F(2*j+1,3)]:
                for B in [F(1,2), F(2,3), F(1)]:
                    for d in [F(1,5),F(1,26),F(1,400)]:
                        e=j-a
                        k=max(0,(m*d/B-e)/(2*a))
                        val=m*max(0,d-B*e/m)**2/(4*a*B)
                        cost=(a*k*k+e*k)/m
                        assert val==d*k-B*cost==B*a*k*k/m
                        for z in [F(0),F(1),F(2,3),int(k),int(k)+1]:
                            assert val>=d*z-B*(a*z*z+e*z)/m
                        count+=1
    print('price dualities',count)

if __name__=='__main__':
    for spec in [(7,[2,2],[2,1]),(8,[2,3],[1,3]),(10,[3,3],[F(3,2),1]),
                 (12,[3,2,3],[F(5,4),3,F(7,4)])]:
        check(*spec)
    curvature()

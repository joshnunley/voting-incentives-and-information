"""Integer certificates for the unrestricted all-powers comparison.

Every objective is bounded from above. The program uses outward rounding
and integer hull operations. No transcendental rounding is needed.
"""
from collections import deque
from fractions import Fraction as F
from math import isqrt

P=1 << 50   # denominator for slopes. Objective denominator is P*Q.
def ceildiv(x,y):
    return -(-x//y)


class Lines:
    """Online maximum with integer slopes increasing and queries increasing."""
    def __init__(self):
        self.q=deque()
    def add(self,m,b):
        q=self.q
        while q and m==q[-1][0]:
            if b<=q[-1][1]: return
            q.pop()
        assert not q or m>q[-1][0]
        while len(q)>1:
            l,y=q[-2]
            n,z=q[-1]
            # (y-z)/(n-l) >= (z-b)/(m-n)
            if (y-z)*(m-n)<(z-b)*(n-l): break
            q.pop()
        q.append((m,b))
    def value(self,x):
        q=self.q
        while len(q)>1:
            a,b=q[0]
            m,c=q[1]
            if a*x+b>m*x+c: break
            q.popleft()
        return q[0][0]*x+q[0][1]


def step(r,v,upper=None):
    # v[i] bounds the continuation at i/Q. r[k]/P is the slope at k/Q.
    n=len(v)-1 if upper is None else upper
    u=[0]*(n+1)
    q=Lines()
    for i in range(n,-1,-1):
        q.add(r[i],v[i]+i*r[i])
        u[i]=q.value(-i)
    return u


def self_test():
    from random import Random
    rng=Random(119)
    for n in range(2,58):
        for _ in range(10):
            slopes=sorted([rng.randrange(0,30) for i in range(n)],reverse=True)
            vals=[rng.randrange(-300,300) for i in range(n)]
            a=step(slopes,vals)
            b=[max(vals[k]+(k-i)*slopes[k] for k in range(i,n)) for i in range(n)]
            assert a==b


# Critical constants, certified using rational backward recursion.
def bounds():
    a,b=F(0),F(1,242)
    for j in range(120,0,-1):
        a=1/(4*j*(1-j*a))
        b=1/(4*j*(1-j*b))
    C=F('0.2981736811615970')
    assert C<a<b<C+F(1,10**16)
    def pair(xlo,xhi,y):
        assert 4*xhi*y*y<1<4*xlo*(y+F(1,10**13))**2
    al,bl=F('.9156623362841'),F('1.2439408813823')
    D,E=1-1/(4*a),1-1/(4*b)
    pair(a,b,al); pair(D,E,bl)
    ah,bh=al+F(1,10**13),bl+F(1,10**13)
    lo,hi=D/b,E/a
    assert F('.54184')<lo<hi<F('.54185')
    # Root x of the unconstrained quadratic for the first step.
    xl=(al-2*hi*E*bh)/(2*(1-lo*D))
    xh=(ah-2*lo*D*bl)/(2*(1-hi*E))
    assert 0<xl<xh<al/2
    # Fraction of the residual spent by the optimizer at the second position.
    assert xl+(bl-xh)*(1-4*E)>bh/2
    # Quadratic maximum and resulting cost.
    minval=xl*(al-xh)+lo*D*(bl-xh)**2
    maxval=xh*(ah-xl)+hi*E*(bh-xl)**2
    assert minval>F('.26889709') and maxval<F('.26889710')
    print('Unrestricted family common multiplier:',
          float(4*minval)**.5,float(4*maxval)**.5,'(printed endpoints rounded)')
    return al,ah,bl,bh,hi


def high():
    al,a,bl,b,A=bounds()
    Q=8192
    n=5*Q//4
    def scaled(t):
        return ceildiv(P*t.numerator,t.denominator)
    def cap(y):
        # Use upper a,b,A. Splitting by the true endpoints is unnecessary:
        # a^2/(4y) is an upper bound at every positive y.
        if y<=al/2: return a-y
        if y>=b/2: return A*max(0,b-y)
        return a*a/(4*y)
    f=[scaled(cap(F(i,Q))) for i in range(n+1)]
    assert all(y<=x for x,y in zip(f,f[1:]))
    R=16
    v=[ceildiv((b.numerator*Q-b.denominator*i)**2*P,
               2*R*b.denominator**2*Q)
       if b.numerator*Q>b.denominator*i else 0 for i in range(n+1)]
    for j in range(R-1,1,-1):
        r=[ceildiv(x,j) for x in f]
        if j==2:
            upper=ceildiv(b.numerator*Q,b.denominator*2)
            small=step(r,v,upper)
        v=step(r,v)
    tick=F(5,4*Q)
    smallval=F(max(i*f[i]+z for i,z in enumerate(small)),P*Q)+tick
    largeval=F(max(i*f[i]+v[i] for i in range(int(al*Q/2),n+1)),P*Q)+tick
    secondval=F(v[0],P*Q)+tick
    for key,x,limit in [('X2 low',smallval,'.2687'),('X1 high',largeval,'.265'),
                        ('start at 2',secondval,'.155')]:
        print(key,x,float(x))
        assert x<F(limit)


def scales(j,R):
    # Intervals for j^(-i/R) by successive square roots and products.
    assert R>0 and (R & (R-1))==0
    p,q=P//j,ceildiv(P,j)
    for _ in range(R.bit_length()-1):
        p=isqrt(p*P)
        q=isqrt(q*P)+1
    a,b=P,P
    for i in range(R):
        a=a*p//P
        yield a,b  # lower at (i+1)/R and upper at i/R
        b=ceildiv(b*q,P)


def low():
    Q=1024
    n=5*Q//4
    R=512
    # Lower bounds for single-domain C2 using positions 2 through n+1.
    v=[0]*R
    for j in range(n+1,1,-1):
        for i,(g,_) in enumerate(scales(j,R)):
            assert 2*v[i]<=g
            v[i]=g*g//(4*(g-v[i]))
    # d/P >= 1/(2 sqrt(v/P)).
    d=[isqrt(P**3//(4*z))+1 for z in v]
    assert max(d)<5*P//4
    vals=[0]*(n+1)
    for j in range(n+1,1,-1):
        lines=Lines()
        lines.add(0,0)
        for i,(_,g) in reversed(list(enumerate(scales(j,R)))):
            lines.add(g,d[i]*g)
        r=[0]*(n+1)
        for k in range(n,-1,-1):
            r[k]=ceildiv(lines.value(-k*(P//Q)),P)
        vals=step(r,vals)
    result=F(vals[0],P*Q)+F(5,4*Q)
    print('Low first-place shares',result,float(result))
    assert result<F('.2688')


if __name__=='__main__':
    self_test()
    high()
    low()

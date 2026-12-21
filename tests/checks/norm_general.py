"""Rational checks for the changing-norm formula. No asymptotic claim is tested."""
from fractions import Fraction as F
from math import ceil, floor, isqrt

Q = 10**23
def bound(down):
    n = 180
    w = 0 if down else F(1,2*n+2)
    for i in range(n,0,-1):
        g = F(1,i)
        assert 0 <= w < g
        w = F((floor if down else ceil)(Q*g*g/(4*(g-w))), Q)
    return 1-1/(4*w)
def sqrt_down(x):
    return F(isqrt(floor(Q*Q*x)), Q)
def sqrt_up(x):
    return sqrt_down(x)+F(1,Q)

dl,dh = bound(True),bound(False)
zl,zh = (5-sqrt_up(112*dh-7))/8,(5-sqrt_down(112*dl-7))/8
assert dl <= dh and F(20,100) < zl <= zh < F(22,100)
for z in (F(1,5), F(11,50)):
    x,y = (3-2*z)/7,(2-6*z)/7
    assert 0 < x < x+y < 1 and (1-x-y)/3 < z
    assert 1-z == 2*x+y/2 and F(1,2)-z == x/2+y
    assert x*(1-x-z)+y*((1-x-y)/2-z) == (2-5*z+4*z*z)/7
def digits(label, lo, hi, target):
    assert floor(lo*10**7)==floor(hi*10**7)==target
    print(label, f"{target//10**7}.{target%10**7:07d}...")
digits("plateau", 2*sqrt_down(dl), 2*sqrt_up(dh),8038967)
digits("critical k/sqrt(m)",sqrt_down(dl)/zh,sqrt_up(dh)/zl,19265573)

count=0
for H in (50,100,200,500):
    for i in range(11,41):
        # A single active rank, top-a norm with fractional final coefficient.
        v=F(i,10)
        s=ceil(H/(v-1/v+F(1,H)))
        a=(s+H*v)/(v*v+v/H)
        assert s-1<=a<=s and a>=1
        e,b=H/a,s/a
        t=1/(2*v+F(1,H)+e*v*v/b)
        x=v*t
        B=b*t+e*x
        V=x*(1-x-t/H)
        h,z=1/B,V/(B*B)
        assert h*(1-x-t/H)==x*h+e*z
        assert z*b+x*h/H==1 and x*x*h==t*z*b
        assert x*h==t+V/B
        k0=H*h*(1-x-t/H)
        k=ceil(k0)
        assert 1<=k<=H*H-s
        q=x*h*k0/k
        assert k*q==H*z and 0<=x*h-q<=F(1,H)
        assert q*(1+(k-1)/a)/k<=F(1,H)
        assert q*(1+(k-1)*b)<=H
        count+=1
print("stationary points for fixed baseline and rounded comparisons",count)

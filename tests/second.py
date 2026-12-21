"""Independent polynomial check using SymPy QQ polynomials and a
Taylor bound about each subinterval midpoint. Only approx.py is shared.
"""
from math import lcm
from sympy import Poly, Rational as R, QQ, symbols
from approx import A, B, C, RA, RB, V, L

if not __debug__:
    raise RuntimeError('enable assertions')
variable = symbols('x')
x = Poly(variable, variable, domain=QQ)
one = x**0
eps = R(15139814827, 10**14)
eta, grad = R(1, 10**12), R(1, 10**7)
p, q = R(639221998607,10**12), R(90165299595258,10**14)
end = R(11,10)
c = (4+eps)/8
leaves = 0
claims = 0


def check(f, a, b, depth=0):
    global leaves, claims
    claims += int(depth == 0)
    a, b = R(a), R(b)
    assert a <= b
    mid, radius = (a+b)/2, (b-a)/2
    scale = lcm(int(mid.q), int(radius.q))
    m, d = int(mid*scale), int(radius*scale)
    # Coefficients of f(mid + radius*t) in a single integer scale.
    hs = list(map(int, f.clear_denoms(convert=True)[1].all_coeffs()))
    co, base = [hs[0]], 1
    for term in hs[1:]:
        base *= scale
        co = [m*t+d*u for t,u in zip(co+[0], [0]+co)]
        co[0] += term*base
    if co[0] >= sum(map(abs, co[1:])):
        leaves += 1
        return
    assert depth < 36 and co[0] >= 0, (a,b,co[0])
    check(f,a,mid,depth+1)
    check(f,mid,b,depth+1)


def limits(f, a, b, lo, hi):
    check(f - R(lo), a, b)
    check(R(hi) - f, a, b)


def load(data, origin):
    return Poly.from_list([R(k,10**15) for k in reversed(data)], variable,
                          domain=QQ).shift(-R(origin))


A, B, C, D, F, V, L = [load(u,t) for u,t in zip(
    [A,B,C,RA,RB,V,L],[0,'0.8',1,0,'0.8',1,1])]
parts = [(0,p,A), (p,q,B), (q,end,C)]


def ball(v,l,r,gv,gl,gr):
    # The four positive orders on the face have masses
    # 4+v, l-v, r-l and 4-r. Compute the weighted scores.
    h, j, k, t = 4+v, r-v, 4-r, 4+l
    return (h*t+j*j+k*k)*c + (t+j+k)*(15-eps)*R(1,3) - t*(12-eps/6) + (
        (t-j)*gv + (t-k)*gl + (j-k)*gr)


def certify():
    assert A.eval(0) == 0
    assert abs(A.eval(p)-B.eval(p)) < eta/10
    assert abs(B.eval(q)-C.eval(q)) < eta/10
    for a,b,h in parts:
        limits(h,a,b,'-.001','1.99')
        limits(h.diff(),a,b,1,'2.5')
        limits(h.diff().diff(),a,b,0,'2.5')
    for h,a,b,u,v in [
            (A,'.05','.09','.066','.124'), (B,'.69','.76','1.14','1.30'),
            (B,'.84','.90','1.47','1.62'), (C,'.99','1.02','1.71','1.76'),
            (A,0,'.18','-.001','.26'), (B,'.65','.8','1.06','1.39'),
            (C,'1.1','1.1','1.86','1.863')]:
        limits(h,a,b,R(u)+R(1,10000),R(v)-R(1,10000))
    for a,v in [('.75','1.27'),('.8','1.38'),('.9','1.61')]:
        assert B.eval(R(a)) >= R(v) + R(1,10**8)
    for h,a,b,up in [(B,'.8','.925','2.6'),(C,'.84','1.1','2.5')]:
        limits(h.diff(),a,b,0,up)
        for t in [0,end]:
            check(8*h.diff()+(4*x+t-4)*h.diff().diff()+4*c-8,a,b)
    for h,a,b,s,t,u,v in [(A,'-.04','.18','1.2','1.5','.75','1.1'),
                            (B,'.65','.81','2','2.3','1.3','1.7')]:
        limits(h.diff(),a,b,s,t)
        limits(h.diff().diff(),a,b,u,v)
    limits(D,0,end,'.84',end)
    limits(D,0,p,q+eta,end)
    limits(F,'.47',end,'.8','.925')
    limits(F,p,q,'.8',q)
    limits(D,0,'.09','.992','1.008')
    limits(D,0,0,'1.006','1.007')
    limits(F,'.69','.90','.85','.89')
    limits(V,'.84',end,'-.04','.18')
    limits(L,'.84',end,'.65','.81')
    limits(V,q,end,0,'.18')
    limits(L,q,end,'.65','.8')
    limits(V,'.99','1.02','.064','.084')
    limits(L,'.99','1.02','.713','.728')
    for j,(t,h,lo) in enumerate([(D,C,0),(F,B,R('.47'))]):
        value = h.compose(t)
        derivative = 4*c*t-9-2*eps/3+c*x+4*value+(4*t+x-4)*h.diff().compose(t)
        limits(derivative,lo,end,-grad,grad)
        for k,(a,b,parent) in enumerate(parts):
            g = ball(-x,t,t,-parent,value,value)
            check(g+eta,max(a,lo),b)
            if j == k:
                check(eta-g,a,b)
            if (j==0 and k>=1) or (j==1 and k==2):
                check(g-R('.0001'),max(a,R('.69') if not j else R('.903')),b)
    value = B.eval(q)*one
    check(ball(-x,q*one,q*one,-A,value,value)-R('.0001'),0,'.47')
    check(-(4*c*q-9-2*eps/3+c*x+4*value+(4*q+x-4)*B.diff().eval(q)),0,'.47')
    av, bl = A.compose(V), B.compose(L)
    val = ball(V,L,x,av,bl,C)
    limits(val,'.84','.89',-grad,grad)
    limits(val,'.89',end,-eta,eta)
    # Differentiation of the mass-weighted expression for ball.
    rv = (4+L-2*(x-V))*c - (15-eps)/3 + av-C + (4+L-x+V)*A.diff().compose(V)
    rl = (4+V)*c+(15-eps)/3-12+eps/6 + av+bl + (L+x)*B.diff().compose(L)
    for gradpoly in [rv,rl]:
        limits(gradpoly,'.84',end,-grad,grad)
    check(C-B-R('.01'),'.84','.89')
    check(C-B-R('.0001'),'.84','.90')
    check(C-B+eta/4,'.84',q)
    # Reevaluate both signed numerator tests with an independent derivative
    # of ball in the parent coordinate, holding the response fixed.
    for interval in [('0','1.1','0','4'), ('0','.004','1.30','1.36'),
                     ('.05','.09','1.30','1.45'), ('.69','.76','2','2.3'),
                     ('.84','.90','2.2','2.5'), ('.99','1.02','1.05','1.40'),
                     ('.75','.90','2.1','2.45'), ('.90','1.1','1','2.45'),
                     ('.903','1.1','1','1.42')]:
        a,b,lo,hi = map(R,interval)
        for i,j,h in parts:
            for k,m,t,z in [(0,R('.69'),D,C),(R('.47'),R('.903'),F,B),
                            (R('.90'),end,None,None)]:
                left,right = max(a,i,k),min(b,j,m)
                if not left < right:
                    continue
                if t is None:
                    num = 2*c*(2*x-4-V)-av+bl+2*h
                    den,margin = 4+V-2*x,R('.004')
                else:
                    num = (15-eps)/3+c*(2*x+t-4)+z.compose(t)+h
                    den,margin = 4-x,R('.001')
                check(num-lo*den-margin,left,right)
                check(hi*den-num-margin,left,right)
    print('independent rational sign tests',claims,'Taylor leaves',leaves)


if __name__ == '__main__':
    certify()

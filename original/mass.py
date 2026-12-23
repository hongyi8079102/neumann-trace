"""Rational bounds on the normalization for the whole band."""
from fractions import Fraction as Q
from itertools import zip_longest
class P(tuple):
    def __new__(cls, a):
        if isinstance(a,(int,Q)):
            a=(a,)
        return super().__new__(cls,tuple(map(Q,a)))
    def __add__(self, other):
        return P(u+v for u,v in zip_longest(self,P(other),fillvalue=0))
    __radd__=__add__
    def __neg__(self): return P(-x for x in self)
    def __sub__(self,other): return self+(-P(other))
    def __rsub__(self,other): return P(other)+(-self)
    def __mul__(self,other):
        a=P(other)
        v=[Q(0)]*(len(a)+len(self)-1)
        for i,b in enumerate(a):
            for j,c in enumerate(self):
                v[i+j]+=b*c
        return P(v)
    __rmul__=__mul__
def lower(coeffs):
    return sum(min(Q(0),val)*Q(1,40)**k if k else val for k,val in enumerate(coeffs))

def check_mass(s0):
    s=Q(s0)
    z=P([0,1])
    den=P(1);num=P(0);mass=Q(0)
    for c,h in [(Q("0.93"),Q(1)),(Q(0),Q("0.028"))]:
        a=1+c
        A=a+Q("13.25")
        mass+=h*(s/a+1/a**2-s/A-1/A**2)
        w=A-2*z
        N=(a+4*z)*(a+6*z)-6*c*z
        D=(a+2*z)*N-4*c*z*(a+6*z)
        H=a*D-2*c*z*N
        assert all(lower(f)>0 for f in (w,N,D,H))
        B=H*w*w; U=(s*D+N)*w*w-(s*w+1)*H
        num,den=num*B+h*U*den,den*B
    L=num-(1+Q("0.308")*z)*mass*den
    assert L[0]==0 and mass>0
    # Bound L/z by direct interval evaluation on rational subintervals.
    for i in range(50):
        lo,hi=Q(i,2000),Q(i+1,2000)
        assert sum(t*(lo if t>=0 else hi)**k for k,t in enumerate(L[1:]))>0
    return mass

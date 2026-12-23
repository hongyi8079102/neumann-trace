"""Closed dyadic intervals. Ring operations and division are integer calculations.
Only elementary functions and the scaled Gaussian tail use directed MPFR.
No calls to FLINT, Arb, or the original certificate scripts."""
import gmpy2 as g
from fractions import Fraction
import os
if not __debug__: raise RuntimeError("Assertions required")
BITS=int(os.environ.get('CHECK_BITS','768'))
UNIT=g.mpz(1)<<BITS
DN=g.context(precision=BITS+96,round=g.RoundDown,trap_overflow=True,trap_underflow=True,trap_invalid=True)
UP=g.context(precision=BITS+96,round=g.RoundUp,trap_overflow=True,trap_underflow=True,trap_invalid=True)

class Box:
    __slots__=('l','r')
    def __init__(self,L,H):
        assert L<=H
        self.l,self.r=L,H
    def __neg__(a):return Box(-a.r,-a.l)
    def __add__(a,b):
        if isinstance(b,int):return Box(a.l+(b<<BITS),a.r+(b<<BITS))
        return Box(a.l+b.l,a.r+b.r)
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if isinstance(b,int):
            if b<0:return -a*(-b)
            return Box(a.l*b,a.r*b)
        if a.l>=0 and b.l>=0:
            return Box(a.l*b.l>>BITS,-((-a.r*b.r)>>BITS))
        u=a.l*b.l,a.l*b.r,a.r*b.l,a.r*b.r
        return Box(min(u)>>BITS,-((-max(u))>>BITS))
    __rmul__=__mul__
    def __truediv__(a,b):
        if isinstance(b,int):
            assert b>0
            return Box(a.l//b,-((-a.r)//b))
        assert b.l>0
        return a*Box((UNIT*UNIT)//b.r,-((-UNIT*UNIT)//b.l))
    def __rtruediv__(a,b):return Q(b)/a
    def __pow__(a,n):
        assert type(n)==int and n>=0
        if n==0:return Q(1)
        if n==1:return a
        u=a**(n//2)
        return u*u if n%2==0 else u*u*a
    def __lt__(a,b):return a.r<(b.l if isinstance(b,Box) else b*UNIT)
    def __gt__(a,b):return a.l>(b.r if isinstance(b,Box) else b*UNIT)
    def __repr__(a):return '['+decimal(a.l)+','+decimal(a.r,True)+']'
    def __abs__(a):
        return a if a.l>=0 else -a if a.r<=0 else Box(g.mpz(0),max(a.r,-a.l))
    def root(a):return apply(g.sqrt,a)
    def exp(a):return apply(g.exp,a)
def decimal(n,up=False,digits=22):
    k=(n*10**digits)//UNIT if not up else -((-n*10**digits)//UNIT)
    return ('-' if k<0 else '')+str(abs(k)//10**digits)+'.'+str(abs(k)%10**digits).zfill(digits)
def Q(x):
    if isinstance(x,Box):return x
    assert isinstance(x,(Fraction,int,str))
    q=Fraction(x)
    return Box(UNIT*q.numerator//q.denominator,-((-UNIT*q.numerator)//q.denominator))
def span(a,b):return Box(a.l,b.r)
def arg(n):
    # Every endpoint used as an argument must convert exactly.
    assert abs(n).bit_length()<=BITS+96
    return g.div_2exp(g.mpfr(n),BITS)
def rd(z):return g.mpz(g.rint(g.mul_2exp(z,BITS)))
def apply(f,a,increasing=True):
    with DN:lo=rd(f(arg(a.l if increasing else a.r)))
    with UP:hi=rd(f(arg(a.r if increasing else a.l)))
    return Box(lo,hi)
def pi():
    with DN:a=rd(g.const_pi())
    with UP:b=rd(g.const_pi())
    return Box(a,b)
def gaussian0(x):
    # decreasing B_0. Keep the product in floating point until final rounding.
    assert x.l>=0
    with DN: sqrt2lo=g.sqrt(g.mpfr(2))
    with UP:
        sqrt2hi=g.sqrt(g.mpfr(2))
        hi=arg(x.r)/sqrt2lo
    with DN:
        lo=arg(x.l)/sqrt2hi
        t=arg(x.r)
        L=rd(g.sqrt(g.const_pi()/2)*g.exp(t*t/2)*g.erfc(hi))
    with UP:
        t=arg(x.l)
        H=rd(g.sqrt(g.const_pi()/2)*g.exp(t*t/2)*g.erfc(lo))
    return Box(L,H)
def H(y,tau,i):
    m,b,h=map(Q,[('.198','.5','.1115'),('.220','.502','.116'),('.213','.4857','.110')][i])
    return (1-m)*(2-(-3*tau*y).exp())+m*(1+(8*b/9)*y*(2-b*y))*(-h*y).exp()
TARGET=Q(5000)/3617

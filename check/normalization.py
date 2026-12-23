"""Exact rational checks. The four band checks use Bernstein coefficients
on the entire interval, with subdivision only if needed."""
import sympy as sp
if not __debug__: raise RuntimeError("Assertions required")
from math import comb
from fractions import Fraction as F
bands=[(0,5,'0.23304'),(5,13,'0.23367'),(13,21,'0.23436'),(21,24,'0.23493')]
R=sp.Rational
z=sp.Symbol('z')
def bern(P,a=0,b=R(1,40),depth=0):
    assert depth<20
    u=sp.Poly(P.subs(z,a+(b-a)*z),z)
    n=u.degree()
    if all(sum(u.nth(i)*R(comb(j,i),comb(n,i)) for i in range(j+1))>0 for j in range(n+1)):
        return 1
    return bern(P,a,(a+b)/2,depth+1)+bern(P,(a+b)/2,b,depth+1)
def normalization(s, verbose=True):
    s=R(s); est=0; mass=0
    for c,h in [(R(93,100),1),(0,R(7,250))]:
        a=1+c; v=2*c*z; l=a+R(53,4)
        mass+=h*(s/a+1/a**2-s/l-1/l**2) if c!=0 else h*(s+1-s/l-1/l**2)
        T=sp.Matrix([[a,-v,0,0],[-1,a+2*z,-v,0],[0,-2,a+4*z,-v],[0,0,-3,a+6*z]])
        det=sp.expand(T.det(method="berkowitz"))
        bern(det); bern(l-2*z)
        U=T.adjugate(method='berkowitz')
        assert sp.expand(U[0,3]*v-v**4)==0 and sp.expand(U[1,3]*v-a*v**3)==0
        est+=h*((s*U[0,0]+U[1,0])/det-s/(l-2*z)-1/(l-2*z)**2)
    p,q=sp.fraction(sp.cancel((est-(1+R(77,250)*z)*mass)/z))
    if q.subs(z,0)<0:p,q=-p,-q
    assert mass>0 and mass.is_Rational
    bp,bq=bern(p),bern(q)
    if verbose:print(s,mass,'numerator,denominator subintervals',bp,bq)
    return F(int(mass.p),int(mass.q))
def identities():
    d=sp.Symbol('d')
    G=lambda t:1+1/(4*t)+1/(16*t**2)
    poly=sp.Poly(sp.cancel((d*(d+2)*G(d)**2-(d+1)**2*G(d+2)**2)*256*d**3*(d+2)**4),d)
    assert all(a>0 for a in poly.all_coeffs());print(poly)
    for a,b,t in bands:
        s=R(t)
        assert R('1.5')-R('.616')-s**2<R('.831')
        assert 4*s**3/3+R(1,16)+R(9,4)/(1-R(3,40))-R(1,2)+R('.308')**2<R('2.12')
        normalization(t)
    assert bands[0][0]==0 and bands[-1][1]*42>=1000
    assert all(x[1]==y[0] for x,y in zip(bands,bands[1:]))
    print('PASS')
if __name__=='__main__':identities()

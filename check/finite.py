"""Alternative cap normalization, separate polynomial moments and non-dyadic mesh."""
from boxes import *
from math import factorial
from multiprocessing import Pool
from functools import lru_cache
def endpoint_floor(l,r,tau,i):
    """The expression in PlaneWave.floorH, including a possible negative factor."""
    m,b,h=map(Q,[('.198','.5','.1115'),('.220','.502','.116')][i])
    def bump(x):return 1+16*b*x/9-8*b**2*x**2/9
    def minimum(x,y):return Box(min(x.l,y.l),min(x.r,y.r))
    q=minimum(bump(l),bump(r))
    return (1-m)*(2-(-3*tau*l).exp())+m*minimum(q*(-h*l).exp(),q*(-h*r).exp())

def finite(d, cells=None):
    i=int(d>=33)
    s,c,tau=(Q('.27515')+Q('.196')/d,Q('.7814')+Q('.562')/d,Q('.109')) if i else (
       Q('.276')+Q('.19')/d,Q('.782')+Q('.52')/d,Q('.1125')+Q('.18')/d)
    U=[Q(1)]
    for j in range(1,2*d+73):
        U.append(Q(d*j)/(d+2*j)*U[-1])
    M=sum(((-c)**j/factorial(j))*(s*U[j]+U[j+1]) for j in range(2*d+72))
    assert M>0
    norm=((1+2*s/d)**d).root()/M**2
    # v=cos(theta). V0 is int_0^theta sin^(d-2) / int_0^(pi/2) sin^(d-2).
    def cap(b,w):
        k=d%2
        t=(1-b if k else apply(g.acos,b,False))
        for j in range(k+2,d,2):t=((j-1)*t-b*w**(j-1))/j
        return t
    full=cap(Q(0),Q(1))
    C=Q(d).root()/((d-1)*full)
    N=2*d+54
    coeff=[(-2*c)**j/factorial(j) for j in range(N+1)]
    @lru_cache(64)
    def point(q):
        y=Q(q); w=(1-y/d).root()
        h=(y/d).root()
        v0=cap(h,(1-h**2).root())/full
        v1=C*y.root()*w**(d-1)-y*v0
        delta=d-y
        vols=[(delta*v0-v1)/d]
        for j in range(1,N+3):
            v0,v1=v1,y*(j*delta*v0-(d-1+2*j)*v1)/(d-1+j)
            vols.append((delta*(v0+j*vols[-1])-v1)/(2*j+d))
        b=s+y
        num=sum(a*(b**2*vols[j]+2*b*vols[j+1]+vols[j+2]) for j,a in enumerate(coeff))
        assert num>0
        return norm*num*(tau*y).exp()
    stack=[(Fraction(d*j,3),Fraction(d*(j+1),3)) for j in range(3)]
    count=0;covered=Fraction(0); gap=UNIT*100
    edge=Fraction(d); floor_gap=UNIT*100
    while stack:
        a,b=stack.pop()
        l,r=Q(a),Q(b); h=r-l
        upper=point(a)*((tau+c)*h).exp()*(1+h/(2*(s+l)))**2
        diff=TARGET*H(span(l,r),tau,i)-upper
        if diff>0:
            # The depth-first stack visits accepted intervals from right to left.
            assert b==edge and 0<=a<b
            if cells is not None: cells.append((a,b))
            edge=a
            test=TARGET*endpoint_floor(l,r,tau,i)-upper
            assert test>0,(d,a,b,test)
            floor_gap=min(floor_gap,test.l)
            gap=min(gap,diff.l)
            covered+=b-a;count+=1
        else:
            assert b-a>Fraction(1,2**39),(d,a,b,diff)
            m=(a+b)/2;stack.extend([(a,m),(m,b)])
    assert covered==d and edge==0
    return d,count,decimal(gap),decimal(floor_gap)
if __name__=='__main__':
    with Pool(4) as pool: rows=pool.map(finite,range(2,42),1)
    print('directed dyadic bits',BITS,'d leaves certified_min_margin endpoint_floor_margin')
    for row in rows:print(*row)
    print('PASS d=2..41 total',sum(x[1] for x in rows))

"""Second universal-dimension verification, polarized quartic and directed MPFR."""
from boxes import *
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import factorial,comb
from multiprocessing import Pool
from normalization import bands,normalization
a=Q('0.831'); b=Q('2.12'); tau=Q('0.10715')
exps=[(F(0),F(7,250)),(F(93,100),F(1)),(F(53,4),F(-7,250)),(F('14.18'),F(-1))]
# Integrate in t first, exactly.
T=[[Q(sum(factorial(l)*v*w/(1+c+h)**(l+1) for h,w in exps)) for l in range(9)] for c,v in exps]
@lru_cache(96)
def ends(u):
    result=[]
    for c,_ in exps:
        x=Q((1+2*c)*u)
        m=[gaussian0(x)]
        m.append(1-x*m[0])
        for k in range(2,15):m.append((k-1)*m[k-2]-x*m[k-1])
        assert all(t>0 for t in m)
        result.append(m)
    return result
def polar(x,y):
    # Evaluate the symmetric multi-affine blossom of each monomial.
    for j in range(5):
        r=[F(x,1000)]*(4-j)+[F(y,1000)]*j
        from math import prod
        yield [Q(F(sum(prod(t) for t in combinations(r,i)),comb(4,i))) for i in range(5)]
def cover(band):
    x,y,sp=band
    s=Q(sp); mass=Q(normalization(sp,verbose=False))
    norm=s.exp()*(2/pi()).root()/mass**2
    assert 9*mass**2*(1-a/40-b/1600)>s.exp()*Q('1.028')**2
    test=list(polar(x,y))
    def check(l,h):
        u=span(Q(l),Q(h))
        E=TARGET*H(u**2,tau,2)
        if not E>0:return None
        B=norm*((tau-Q('.5'))*Q(l)**2).exp()
        q=s+u*u
        B1,B2=ends(l),ends(h)
        @lru_cache(None)
        def moment(k,j):
            return sum(span(B2[r][k],B1[r][k])*T[r][j] for r in range(4))
        # Multiply polynomials using the square of the linear term
        # q+uv+t. Columns correspond to powers of t, rows to powers of v.
        row=[[q*q,2*q,Q(1)],[2*q*u,2*u],[u*u]]
        def integrate(p):
            return sum(e*moment(k,j) for k,w in enumerate(p) for j,e in enumerate(w))
        W=[integrate(row)]
        margin=E*(1-a*Q(y)/1000-b*Q(y*y)/1000000)-B*W[0]
        if margin>0:return (margin.l,0)
        for degree in range(1,7):
            new=[[Q(0)]*(max(2+degree-(k//2),0)+1) for k in range(len(row)+2)]
            for k,rr in enumerate(row):
                for j,v in enumerate(rr):
                    if v.l==v.r==0:continue
                    new[k][j]+=v*(u**2-3)
                    new[k][j+1]+=2*v
                    new[k+1][j]+=2*u*v
                    new[k+2][j]+=v
            row=new; W.append(integrate(row))
        # Compute expectation of 1-X+X^2/2 via mixed G,H moments.
        eg=W[2]/4;eh=(9*W[2]+2*W[3])/12
        egg=W[4]/16;egh=(9*W[4]+2*W[5])/48
        ehh=(81*W[4]+36*W[5]+4*W[6])/144
        minimum=UNIT
        for _,z,z2,z3,z4 in test:
            integral=W[0]-(z*eg+z2*eh)+(z2*egg+2*z3*egh+z4*ehh)/2
            diff=E*(1-a*z-b*z2)-B*integral
            if not diff>0:return None
            minimum=min(minimum,diff.l)
        return (minimum,1)
    stack=[(F(j),F(j+1)) for j in range(7)]
    done=F(0); counts=[0,0];gap=UNIT
    while stack:
        l,h=stack.pop(); testbox=check(l,h)
        if testbox is None:
            assert h-l>F(1,2**37),(sp,l,h)
            t=(l+h)/2
            stack.extend([(l,t),(t,h)])
        else:
            value,j=testbox
            counts[j]+=1;done+=h-l;gap=min(value,gap)
    assert done==7 and gap>0
    return sp,counts,decimal(gap)
def tails():
    # Independent of the u sweep. Check all three H even for y>d.
    for j,(t,m,c,h) in enumerate([('.1125','.198','.5','.1115'),('.109','.220','.502','.116'),('.10715','.213','.4857','.110')]):
        t,m,c,h=map(Q,(t,m,c,h))
        for k in range(49*16):assert H(span(Q(k)/16,Q(k+1)/16),t,j)>0
        assert 49*h>2 and 1-m-8*m*(49*c)**2*(-49*h).exp()/9>Q('.28')
    assert Q('.5')-tau>Q(2)/54 and 9*54**2*((tau-Q('.5'))*49).exp()<Q('.28')*TARGET
    print('PASS H and all tails')
if __name__=='__main__':
    tails()
    with Pool(4) as pool: rows=pool.map(cover,bands)
    print('bits',BITS,'s [constant, quartic] certified_min_margin')
    for row in rows:print(*row)
    print('PASS d>=42 total',sum(sum(x[1]) for x in rows))

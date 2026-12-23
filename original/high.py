"""All d >= 42 simultaneously. The comparison is quartic in 1/d."""
from phase import TARGET, envelope as finite_envelope
from mass import check_mass
from flint import arb as A, ctx
from functools import lru_cache
from math import factorial,comb
from multiprocessing import Pool

if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec = 320
alpha=A("0.831");beta=A("2.12")
zmax=A(1)/40
c=A("0.930");eta=A("13.25");h=A("0.028")
tau=A("0.10715");mu=A("0.213");b=A("0.4857");gap=A("0.110")
grid=1 << 29
bands=[(0,5,"0.23304"),(5,13,"0.23367"),(13,21,"0.23436"),(21,24,"0.23493")]
terms=[(c,A(1)),(A(0),h),(c+eta,A(-1)),(eta,-h)]

def envelope(y):
    return ((1-mu)*(2-(-3*tau*y).exp())
            + mu*(1+16*b*y/9-8*(b*y)**2/9)*(-gap*y).exp())

@lru_cache(1200)
def moments(u_num,j):
    x=(1+2*terms[j][0])*u_num/grid
    b0=(A.pi()/2).sqrt()*(x*x/2).exp()*(x/A(2).sqrt()).erfc()
    v=[b0,1-x*b0]
    for k in range(2,15):
        v.append((k-1)*v[k-2]-x*v[k-1])
    assert all(t>0 for t in v)
    return v

L=[[factorial(k)*aj*sum(ak*(1+cj+ck)**(-k-1) for ck,ak in terms)
    for k in range(9)] for cj,aj in terms]

def certify(index):
    lo_,hi_,s_str=bands[index]
    zlo=A(lo_)/1000; zhi=A(hi_)/1000
    s=A(s_str)
    m=check_mass(s_str)
    m0=A(m.numerator)/m.denominator
    assert m0.overlaps(sum(aj*(s/(1+cj)+1/(1+cj)**2) for cj,aj in terms))
    norm=s.exp()*(2/A.pi()).sqrt()/m0**2
    assert A("1.5")-2*A("0.308")-s**2 < alpha
    assert 4*s**3/3+A(1)/16+A("2.25")/(1-3*zmax)-A(1)/2+A("0.308")**2<beta
    assert 9*m0**2>s.exp()*(1+h)**2/(1-alpha*zmax-beta*zmax*zmax)
    assert all(1-m-m*8*(a*49)**2/9*(-g*49).exp()>A("0.28")
        for m,a,g in [(mu,b,gap),(A(99)/500,A(1)/2,A("0.1115")),(A("0.220"),A("0.502"),A("0.116"))])
    assert 9*54**2*((tau-A("0.5"))*49).exp()<TARGET()*A("0.28")
    def bound(i,j):
        lo,hi=A(i)/grid,A(j)/grid
        u=lo.union(hi)
        assert u.contains(lo) and u.contains(hi)
        E=envelope(u*u)
        if not (E>0 and finite_envelope(u*u,A("0.1125"))>0 and finite_envelope(u*u,A("0.109"))>0):
            return False
        base=norm*((tau-A("0.5"))*lo**2).exp()
        B=[[v.union(w) for v,w in zip(moments(i,r),moments(j,r))] for r in range(4)]
        v=s+u*u
        P={(0,0):v*v,(1,0):2*u*v,(0,1):2*v,(2,0):u*u,(1,1):2*u,(0,2):A(1)}
        @lru_cache(None)
        def mom(k,l):
            return sum(B[r][k]*L[r][l] for r in range(4))
        def integ():
            return sum(a*mom(k,l) for (k,l),a in P.items())
        W=[integ()]
        if base*W[0]<TARGET()*E*(1-alpha*zhi-beta*zhi**2):
            return True
        for power in range(1,7):
            D={}
            for (k,l),val in P.items():
                for x,t,f in [(0,0,u*u-3),(1,0,2*u),(2,0,1),(0,1,2)]:
                    key=k+x,l+t
                    D[key]=D.get(key,0)+val*f
            P=D
            W.append(integ())
        C=[W[0],-W[2]/4,W[4]/32-3*W[2]/4-W[3]/6,
           3*W[4]/16+W[5]/24,9*W[4]/32+W[5]/8+W[6]/72]
        # Bernstein coefficients on [zlo,zhi] of the upper-bound difference.
        T=TARGET()*E
        coeff=[base*x for x in C]
        coeff[0]-=T;coeff[1]+=alpha*T;coeff[2]+=beta*T
        mon=[sum(coeff[m]*comb(m,k)*zlo**(m-k) for m in range(k,5))*(zhi-zlo)**k for k in range(5)]
        return all(sum(mon[k]*comb(r,k)/comb(4,k) for k in range(r+1))<0 for r in range(5))
    stack=[(0,7*grid)]
    leaves=0
    narrow=7*grid
    while stack:
        i,j=stack.pop()
        if bound(i,j):
            leaves+=1
            narrow=min(narrow,j-i)
        else:
            mid=(i+j)//2
            assert i<mid<j,(s_str,i,j,i/grid)
            stack.extend([(i,mid),(mid,j)])
    return index,s_str,leaves,narrow

if __name__=="__main__":
    with Pool(4) as pool:
        data=pool.map(certify,range(len(bands)))
    assert [v[0] for v in data]==list(range(len(bands)))
    print("index s leaves min_width_numerator (/ 2^29)")
    for row in data:
        print(*row)
    print("high-dimensional intervals verified, leaves",sum(v[2] for v in data))

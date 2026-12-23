"""Exact polynomial comparison for 4 <= d <= 41. No subdivision."""
from math import factorial, isqrt
from flint import fmpq as Q, fmpq_poly as P, fmpz_poly as Z
if not __debug__:
    raise RuntimeError("Run without -O")

x = P([0, 1])



def params(d):
    z=Q(1,d)
    if d<33:
        return (Q(276,1000)+Q(19,100)*z,Q(782,1000)+Q(52,100)*z,
                Q(1125,10000)+Q(18,100)*z,Q(198,1000),Q(1,2),Q(1115,10000))
    return (Q(27515,100000)+Q(196,1000)*z,Q(7814,10000)+Q(562,1000)*z,
            Q(109,1000),Q(22,100),Q(502,1000),Q(116,1000))


def moments(d,s,c):
    # For each j, output the coefficient of the cap polynomial and the remaining polynomial
    # after factoring sin(alpha)^m/F out of I_j.
    m=d-1
    y=d*x*x
    D=d-y
    N=2*d+54
    def run(v,w):
        I=[]
        for j in range(N+3):
            prev=I[-1] if j else P()
            I.append((j*D*prev + D*v-w)/(d+2*j))
            a=j+1
            v,w=w,y*(a*D*v-(m+2*a)*w)/(m+a)
        b=s+y
        return sum(((-2*c)**j/factorial(j))*(b*b*I[j]+2*b*I[j+1]+I[j+2]) for j in range(N+1))
    return run(P([1]),-y),run(P(),d*x/m)


def root_hi(q):
    scale=10**16
    n=isqrt(int(q.p)*scale**2//int(q.q))+1
    hi=Q(n,scale)
    assert hi>0 and hi**2>=q
    return hi


def cap(m,A):
    # h=1-v, 0<=v<=1
    n=5*m+65
    t=Q(1)
    co=[]
    for i in range(n):
        co.append(t/(m+2*i))
        t*=Q(m+i,m+2*i)
    assert 0<t<1
    error=sum(abs(z) for z in A.coeffs())*sum(co)*t/(1-t)
    return P(co)(1-x),error,n


def lower(d,s,c):
    U=Q(1)
    M=Q(0)
    for j in range(2*d+72):
        V=U*Q(d*(j+1),d+2*(j+1))
        M+=(-c)**j/factorial(j)*(s*U+V)
        U=V
    F=Q(31415926,20000000) if d%2==0 else Q(1)
    for j in range(d%2+2,d,2):
        F*=Q(j-1,j)
    assert M>0 and F>0
    return M,F


def gap(d):
    assert 4<=d<=41
    s,c,tau,mu,b,delta=params(d)
    m=d-1
    M,F=lower(d,s,c)
    A,B=moments(d,s,c)
    p,err,K=cap(m,A)
    # A*p+B+err is nonnegative by the upper Taylor bound on the integral.
    fac=(1-x*x)**(m//2)
    if m%2:
        bnd=P([1])
        for _ in range(6):
            bnd+=(1-x*x-bnd*bnd)/2
        fac*=bnd
    upper=root_hi((1+2*s/d)**d)*fac*(A*p+B+err)/(F*M*M)
    y=d*x*x
    def cut(rate,k):
        return P([(-rate)**j/factorial(j) for j in range(k+1)])(y)
    phi=(1-mu)*(2*cut(tau,75)-cut(4*tau,88))+mu*((1+16*b*y/9)*cut(tau+delta,75)
             -8*b*b*y*y/9*cut(tau+delta,76))
    return Q(5000,3617)*phi-upper,K


def transform(p):
    # (1+t)^n p(t/(1+t)), using a single factorial convolution
    n=p.degree()
    a=p.numer()
    f=[factorial(i) for i in range(n+1)]
    z=Z([a[i]*f[n-i] for i in range(n+1)])*Z([f[n]//e for e in f])
    den=[f[n]*f[n-i] for i in range(n+1)]
    out=Z([z[i]//den[i] for i in range(n+1)])
    assert all(z[i]==out[i]*den[i] for i in range(n+1))
    assert out.degree()==n and out[0]>0 and out[n]>0
    return out


def test(a,j,r):
    if not j:
        return min(a.coeffs()) > 0
    a=P(a)
    assert r>0
    r=Q(r,10**8)
    b=(r*a.derivative()(r)-j*a(r))/r**(j+1)
    c=a(r)/r**j-r*b
    if not (r>0 and b>0 and c>0):
        return False
    z,rem=divmod(a-x**j*(c+b*x),(x-r)**2)
    return not rem and min(z.coeffs())>0 and a==x**j*(c+b*x)+(x-r)**2*z

# In order from d=4 to d=41. Each pair is (j, 10^8 * pivot).
# A zero pair asks the checker to prove positivity by coefficients alone.
PIVOTS = [
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (0, 0),
    (102, 36716361),
    (119, 35608176),
    (103, 34591162),
    (119, 33602709),
    (104, 32752745),
    (119, 31862880),
    (105, 31147211),
    (119, 30344093),
    (105, 29678731),
    (120, 29056519),
    (106, 28441241),
    (121, 27896409),
    (107, 27129345),
    (121, 26646517),
    (108, 26164715),
    (121, 25703974),
    (109, 25292462),
    (122, 24885601),
    (111, 24520112),
    (123, 24134234),
    (111, 23777038),
]


def verify(d):
    p,k=gap(d)
    a=transform(p)
    # Invert the projective substitution by Horner evaluation.
    n=a.degree()
    restored=Z([a[n]])
    w=Z([1])
    for i in range(n-1,-1,-1):
        w*=Z([1,-1])
        restored=restored.left_shift(1)+w*a[i]
    assert restored==p.numer() and p.denom()>0
    assert p(1)>0 and p(0)>0
    j,r=PIVOTS[d-4]
    assert test(a,j,r), d
    print(f"PASS d={d}, length={k}, degree={p.degree()}, j={j}, pivot={r}/10^8",flush=True)


if __name__=='__main__':
    assert len(PIVOTS)==38
    for d in range(4,42):
        verify(d)

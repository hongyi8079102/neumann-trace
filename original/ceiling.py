"""Upper certificate for the *method* constant.  All inputs are integers or rationals."""
from flint import arb as A, ctx
from pathlib import Path
ctx.prec=112
if not __debug__: raise RuntimeError("Run without -O")
pi=A.pi()
alpha=A(12)/25; gamma=A(3)/10; c=A(3)/20; y=A(31)/20
def hsroot(Y):
    return (Y.sqrt()*(-Y).exp()/(8*pi.sqrt()*c)).sqrt()
def coef(j):
    Y=y*(j*j)
    beta=2*(pi*j*alpha).sin()**2/(pi**2*alpha*j*j)
    return Y,beta
modes=[coef(j) for j in range(1,4)]
lower=alpha-sum(beta*hsroot(Y) for Y,beta in modes)
assert lower>gamma
print('lower bound for coercivity',lower,flush=True)
def grid():
    for x,z,n in [(A(0),c,30),(c,A(1),90),(A(1),A(3),90),(A(3),A(7),90),(A(7),A(16),90)]:
        r=(z-x)/(2*n)
        for j in range(n):
            m=x+(2*j+1)*r
            if m<c:
                yield m,r,c,A(0),A(0)
            else:
                assert m>c
                yield m,r,m,A(1),(r/(m-r))**2/2
tab=list(grid())
u=[A(int(t))/10**9 for t in Path(__file__).with_name('trial.txt').read_text().split()]
assert len(tab)==len(u)==390 and all(a>=0 for a in u)
cost=A(0)
cw=[(Y,beta*(-Y/2).exp()/(4*(8*pi*Y).sqrt()),1/(4*Y)+1/(2*Y**2)) for Y,beta in modes]
for (m,r,s,I,E),ui in zip(tab,u):
    a=(-m/2).exp()
    b=a*(1+r*r*(r/2).exp()/8)+(gamma-alpha)*ui
    d=-a/2
    upper=(alpha-gamma)*ui
    for (n,l,t,J,F),uj in zip(tab,u):
        if uj.is_zero():continue
        diff=m-n
        for Y,P,C in cw:
            H=s+t+2*Y
            K=P*(-(diff*diff)/(8*Y)).exp()*H**2/(s*t)
            k=-diff/(4*Y)+I*(2/H-1/s)
            h=diff/(4*Y)+J*(2/H-1/t)
            val=2*l*uj*K
            b-=val*(1-C*(r*r+l*l/3))
            d-=val*k
            upper+=val*(E+F+(k*k*r*r+h*h*l*l)/6).exp()
            assert upper.is_finite() and d.is_finite() and b.is_finite(), (m,n,k,h,diff)
    pos=A(0) if b+abs(d)*r<0 else (b*b+(d*d*r*r)/3)/gamma
    cost+=2*r*(ui*upper+pos)
print('dual bound on [0,16]',cost,flush=True)
cost+=A(-16).exp()/alpha
print('including tail',cost,flush=True)
assert cost < A(7326)/10000
print('verified 390 subintervals and three nonzero harmonics')

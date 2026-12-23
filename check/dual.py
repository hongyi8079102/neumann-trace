"""Symmetric triangular assembly with interval endpoints represented by integers."""
from boxes import *
from fractions import Fraction as F
from pathlib import Path
alpha=Q(12)/25;c=Q(3)/20
values=list(map(int,(Path(__file__).resolve().parents[1]/'original/trial.txt').read_text().split()))
assert len(values)==390 and min(values)>=0
def mesh():
    ends=[F(0),F(3,20),F(1),F(3),F(7),F(16)]
    ix=0
    for low,high,count in zip(ends,ends[1:],[30,90,90,90,90]):
        r=(high-low)/(2*count)
        for i in range(count):
            m=low+(2*i+1)*r
            moving=low>=F(3,20)
            S=Q(m) if moving else c
            curvature=Q((r/(m-r))**2/2) if moving else Q(0)
            yield Q(m),Q(r),S,int(moving),curvature,Q(F(values[ix],10**9))
            ix+=1
    assert ix==390
def solve():
    P=pi(); coercive=alpha; modes=[]
    for j,res in enumerate([12,1,11],1):
        Y=Q(31*j*j)/20
        assert res==min(12*j%25,25-12*j%25) and 2*res<25
        beta=2*apply(g.sin,P*res/25)**2/(P**2*j*j*alpha)
        coercive-=beta*((-Y).exp()*Y.root()/(8*c*P.root())).root()
        modes.append((Y,beta/(8*P*Y).root()/4,(Y+2)/(4*Y**2)))
    print('coercivity lower estimate',coercive)
    assert coercive>Q('.3316')
    cells=list(mesh()); mass=Q(0); interp=Q(0)
    intercept=[Q(0)]*390; slope=[Q(0)]*390
    for i,(m,r,S,I,e,u) in enumerate(cells):
        mass+=2*r*u**2
        ai=(-m/2).exp()
        intercept[i]+=ai*(1+(r/2).exp()*r**2/8)
        slope[i]-=ai/2
        for j,(n,t,T,J,f,w) in enumerate(cells[:i+1]):
            if u.r==w.r==0:continue
            for Y,beta,C in modes:
                D=S+T+2*Y
                value=beta*(-Y/2-(m-n)**2/(8*Y)).exp()*D**2/(S*T)
                g1=(n-m)/(4*Y)+I*(S-T-2*Y)/(S*D)
                g2=(m-n)/(4*Y)+J*(T-S-2*Y)/(T*D)
                interp+=(1 if i==j else 2)*4*r*t*u*w*value*(e+f+((g1*r)**2+(g2*t)**2)/6).exp()
                intercept[i]-=2*t*w*value*(1-C*(3*r*r+t*t)/3)
                slope[i]-=2*t*w*value*g1
                if i!=j:
                    intercept[j]-=2*r*u*value*(1-C*(r*r+3*t*t)/3)
                    slope[j]-=2*r*u*value*g2
    for gam in [Q('.30'),Q('.33')]:
        total=interp+(alpha-gam)*mass+Q(-16).exp()/alpha
        for (m,r,S,I,e,u),v,d in zip(cells,intercept,slope):
            v-=(alpha-gam)*u
            if not v+abs(d)*r<0:total+=2*r*(v**2+(d*r)**2/3)/gam
        print('gamma',gam,'bound including tail',total)
        assert total<Q('0.732552609759')
    print('PASS 390 cells, all modes j=1,2,3 and tail. Bits',BITS)
if __name__=='__main__':solve()

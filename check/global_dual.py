"""Exact polynomial moments for the global trial. Requires python-flint."""
import re
from pathlib import Path
from math import comb, factorial
from flint import fmpq as Q, fmpq_poly as Poly

x = Poly([0, 1])
a, c = Q(1, 5), Q(3, 20)
src = (Path(__file__).resolve().parents[1]/"formal"/"TrialCode.lean").read_text()
pairs = re.findall(r"\((\d+), (\d+)\)", src.split("def digits")[1].split("def encode")[0])
assert len(pairs) == 59
p = Poly([int(pos)-int(neg) for pos,neg in pairs]) / 10**90

def integral(f, lo, hi):
    F = f.integral()
    return F(hi) - F(lo)

def cutoff(z, n):
    return sum((-z)**i / factorial(i) for i in range(n+1))

# The t factor of the trial cancels the kernel denominator. Integrate
# (s-t)^(2k) t^b P(t) using the single list of raw moments of P.
M = [integral(p*x**i, a, 16) for i in range(161)]
def convolution(y, b):
    out = [Q(0)]*159
    for k in range(80):
        v = (-1/(8*y))**k / factorial(k)
        for i in range(2*k+1):
            out[i] += v*comb(2*k,i)*(-1)**i*M[2*k-i+b]
    return Poly(out)

A, B, C = Poly(), Poly(), Poly()
for j, weight in enumerate([775977920246, 149579766, 56500525], 1):
    y = Q(31,20)*j**2
    w = Q(weight,10**14)
    r, s, t = (convolution(y,b) for b in range(3))
    A += w*r
    B += w*(2*s+4*y*r)
    C += w*(t+4*y*s+4*y*y*r)

def approx(h):
    return h*cutoff(x/2,45) - (A*h*h+B*h+C)

R = approx(x) - Q(12,25)*x*x*p
S = integral((x*cutoff(x/2,45)+R)*p, a, 16)
def slack(h):
    return Q(25,1000)+Q(103,1000)*x-Q(83,100)*(h-c)
E = integral((approx(c)+slack(c))**2,0,c) + integral((approx(x)+slack(x))**2,c,a) + integral(R**2,a,16)
N = integral(p*p,a,16)
U = S + 300*E + Q(11,10**6)*6 + 16*Q(3,10**8)
for label, value in [('norm',N),('score',S),('residual squared',E),('majorant',U)]:
    print(label, int(value*10**16), 'in units of 1e-16, rounded toward zero')
assert N <= 2
assert S <= Q(73244,100000)
assert E <= Q(1,10**7)
assert U <= Q(73255,10**5)

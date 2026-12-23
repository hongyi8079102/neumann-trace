"""Rebuild the cleared rows in the power basis using explicit bivariate products.

Compare polynomial coefficients for the constant and all four independent
error terms. Uses the same rational arithmetic library as global_rows.
"""
from itertools import product
from math import comb, factorial, prod
from flint import fmpq as Q, fmpq_poly as P
from global_rows import certify, DEN

u = P([0, 1])
terms = [(Q(0), Q(28, 1000)), (Q(93, 100), Q(1)),
         (Q(53, 4), -Q(28, 1000)), (Q(709, 50), -Q(1))]


def seeds(x):
    # B_n = A_n B_0 + B'_n. Expand (2-v)^24 directly.
    a, b = [P([1]), -x], [P(), P([1])]
    for n in range(1, 24):
        for s in (a, b):
            s.append(n*s[-2]-x*s[-1])

    def shift(s):
        return sum(comb(24, n)*2**(24-n)*(-1)**n*v for n, v in enumerate(s))

    return a, b, shift(a), -shift(b)


tables = [seeds(u*(1+2*c)) for c, _ in terms]
common = prod(t[2] for t in tables)
assert common == DEN


def multiply(f, g):
    result = {}
    for ((i, j), a), ((k, l), b) in product(f.items(), g.items()):
        result[i+k, j+l] = result.get((i+k, j+l), 0)+a*b
    return result


def moments(s):
    amp = {(0, 0): s+u**2, (1, 0): u, (0, 1): 1}
    d = {(0, 0): u**2-3, (1, 0): 2*u, (2, 0): 1, (0, 1): 2}
    f = multiply(amp, amp)
    out = []
    for _ in range(7):
        row = [P() for _ in range(5)]
        for (k, l), v in f.items():
            for j, (c, b) in enumerate(terms):
                a, h, q, p = tables[j]
                t = sum(b*gain*factorial(l)/(1+c+rate)**(l+1) for rate, gain in terms)
                v0 = v*t*prod(tb[2] for i, tb in enumerate(tables) if i != j)
                row[0] += v0*(a[k]*p+h[k]*q)
                row[j+1] += v0*a[k]
        out.append(row)
        f = multiply(f, d)
    return list(zip(*out))


def envelope():
    tau, h = Q(2143, 20000), Q(4857, 10000)
    a, b, c = Q(1, 2)-tau, Q(1, 2)-4*tau, Q(1, 2)-tau-Q(11, 100)
    def coef(k):
        t = c**k+Q(16, 9)*h*k*c**(k-1)-Q(8, 9)*h*h*k*(k-1)*c**(k-2)
        return (787*(2*a**k-b**k)+213*t)/Q(1000*factorial(k))
    return sum(coef(k)*u**(2*k) for k in range(27))


def verify(i, lo, hi, s):
    m = sum(g*(s*(1+c)+1)/(1+c)**2 for c, g in terms)
    b = (sum(s**k/Q(factorial(k)) for k in range(10)) +
         s**10/Q(1814400))*Q(3989423, 5000000)/(m*m)
    w = Q(2, 5)**12*u**12
    target = Q(5000, 3617)*envelope()*common*(1+w)
    raw = [certify(i, k) for k in range(5)]
    rows = [[a, *v] for a, v in raw]
    for j, t in enumerate(moments(s)):
        # Integrate 1-X+X^2/2 using G and H_2 separately.
        eg, eh = t[2]/4, (9*t[2]+2*t[3])/12
        gg, gh = t[4]/16, (9*t[4]+2*t[5])/48
        hh = (81*t[4]+36*t[5]+4*t[6])/144
        g = target if j == 0 else P()
        direct = [g-b*(1+w)*t[0], b*eg-Q(831, 1000)*g,
                  b*(eh-gg/2)-Q(53, 25)*g, -b*gh, -b*hh/2]
        # Expand z = lo + (hi-lo)t. Invert the Bernstein representation.
        for n in range(5):
            lhs = sum(direct[k]*comb(k, n)*lo**(k-n)*(hi-lo)**n for k in range(n, 5))
            rhs = sum(comb(4, k)*comb(4-k, n-k)*(-1)**(n-k)*rows[k][j] for k in range(n+1))
            assert lhs == rhs, (i, j, n)


if __name__ == "__main__":
    for i, (lo, hi, s) in enumerate([(0,5,23304), (5,13,23367), (13,21,23436), (21,24,23493)]):
        verify(i, Q(lo, 1000), Q(hi, 1000), Q(s, 100000))
    print("PASS 100 power-basis identities in Q[u], including all four independent error terms")

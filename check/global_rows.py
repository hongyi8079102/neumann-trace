"""Produce the 20 RowWitness decompositions by exact arithmetic in Q[u].

This external proof uses no sampling, interval subdivision or root finding.
The shifts in PIVOTS are untrusted rational suggestions. Every polynomial
identity, sign and exact division used in the certificate is checked below.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod
from flint import fmpq as Q, fmpq_poly as P

if not __debug__:
    raise RuntimeError("Run without -O. The assertions check the certificate.")

U = P([0, 1])
BLEND = (2*U/5)**12
BANDS = [(0, 5, 23304), (5, 13, 23367), (13, 21, 23436), (21, 24, 23493)]
RATES = [Q(i, 100) for i in (0, 93, 1325, 1418)]
GAINS = [Q(i, 1000) for i in (28, 1000, -28, -1000)]
PIVOTS = [
    [(125087,447768), (124871,447760), (124657,447752), (124444,447744), (124234,447735)],
    [(124205,447742), (123879,447729), (123555,447715), (123232,447699), (122908,447683)],
    [(122892,447691), (122576,447674), (122257,447657), (121931,447638), (121595,447617)],
    [(121591,447624), (121467,447616), (121340,447608), (121211,447600), (121080,447591)],
]
ERROR = 8105503


def exp_cut(x, n):
    return sum(x**k / Q(factorial(k)) for k in range(n))


def envelope(y):
    """envCut y 25. The three distinct lengths align the last powers."""
    c = Q(28285, 100000)*y
    b = Q(4857, 10000)
    return (Q(787, 1000)*(2*exp_cut(Q(39285, 100000)*y, 27)
                         - exp_cut(Q(714, 10000)*y, 27))
            + Q(213, 1000)*(exp_cut(c, 27) + 16*b*y*exp_cut(c, 26)/9
                            - 8*b*b*y*y*exp_cut(c, 25)/9))


def factor(s):
    mass = sum(g*(s/(1+r) + 1/(1+r)**2) for r, g in zip(RATES, GAINS))
    assert mass > 0
    return (exp_cut(s, 10) + 2*s**10/factorial(10))*Q(7978846, 10**7)/mass**2


def tails(x):
    """After multiplication by q, each moment is base[k]+err[k]*e."""
    a, b, p, q = P(), P([1]), P([1]), x+2
    for k in range(1, 24):
        a, b, p, q = p, q, (x+2)*p+k*a+2**k, (x+2)*q+k*b
    assert q[0] > 0 and min(q.coeffs()) >= 0
    base, err = [p, q-x*p], [P([1]), -x]
    for k in range(2, 15):
        for v in (base, err):
            v.append((k-1)*v[-2]-x*v[-1])
    return base, err, q


TAIL = [tails((1+2*r)*U) for r in RATES]
DEN = prod(t[2] for t in TAIL)
H = (1+BLEND)*envelope(U**2)*5000/3617


@lru_cache(None)
def table(j, part, s):
    """Contribution from rate j to each of the seven moments, times q_j."""
    v = TAIL[j][part]
    t = [sum(GAINS[j]*g*factorial(l)/(1+RATES[j]+r)**(l+1)
             for g, r in zip(GAINS, RATES)) for l in range(9)]

    @lru_cache(None)
    def depth(k, l, i):
        if i == 0:
            return v[k]*t[l]
        return ((U**2-3)*depth(k, l, i-1) + 2*U*depth(k+1, l, i-1)
                + depth(k+2, l, i-1) + 2*depth(k, l+1, i-1))

    def lift(f, k, l, i):
        return (s+U**2)*f(k, l, i) + U*f(k+1, l, i) + f(k, l+1, i)

    return [lift(lambda k, l, i: lift(depth, k, l, i), 0, 0, d) for d in range(7)]


def powers(lo, hi, k):
    # Polarize the powers of z. There are five exact coefficients.
    a = [Q(lo, 1000)]*(4-k) + [Q(hi, 1000)]*k
    return [sum(prod(c) for c in combinations(a, i))/Q(comb(4, i)) for i in range(1, 5)]


def moment_row(z, v):
    p, q, r, t = z
    return ((1+BLEND)*v[0] - p*v[2]/4
            + q*(v[4]/32-3*v[2]/4-v[3]/6) + r*(3*v[4]/16+v[5]/24)
            + t*(9*v[4]/32+v[5]/8+v[6]/72))


def block(f, j, pivot):
    """Exact division gives f = u^j(a+bu)+(u-pivot)^2 R."""
    v = Q(pivot, 100000)
    b = (v*f.derivative()(v)-j*f(v))/v**(j+1)
    a = f(v)/v**j-b*v
    r, rem = divmod(f-U**j*(a+b*U), (U-v)**2)
    assert v > 0 and a > 0 and b >= 0 and not rem
    assert r[0] > 0 and min(r.coeffs()) >= 0
    result = U**j*(a+b*U)+(U-v)**2*r
    assert result == f
    return result


def certify(i, k):
    lo, hi, sp = BANDS[i]
    s = Q(sp, 100000)
    z = powers(lo, hi, k)
    reserve = 1-Q(831, 1000)*z[0]-Q(212, 100)*z[1]
    constant = DEN*H*reserve
    lower, upper, slopes = [], [], []
    for j in range(4):
        other, rem = divmod(DEN, TAIL[j][2])
        assert not rem and min(other.coeffs()) >= 0
        constant -= factor(s)*other*moment_row(z, table(j, 0, s))
        err = moment_row(z, table(j, 1, s))
        slopes.append(-factor(s)*other*err)
        lower.append(factor(s)*other*P([max(-v, 0) for v in err.coeffs()]))
        upper.append(factor(s)*other*P([max(v, 0) for v in err.coeffs()]))
    assert all(all(v >= 0 for v in a.coeffs()) for a in lower+upper)
    f = constant - ERROR*sum(upper)
    assert f.degree() == 160
    p, q = PIVOTS[i][k]
    low = block(P(f.coeffs()[:80]), 62, p)
    high = block(P(f.coeffs()[80:]), 26, q)
    # Equality of the constant and each independent error coefficient.
    assert constant == low + U**80*high + ERROR*sum(upper)
    assert slopes == [a-b for a, b in zip(lower, upper)]
    return constant, slopes


if __name__ == "__main__":
    for i, (lo, hi, sp) in enumerate(BANDS):
        for k in range(5):
            certify(i, k)
        print(f"PASS s={sp}/100000, {lo} <= 1000z <= {hi}, five polynomial identities")
    print("PASS 20 degree-160 identities, 40 square decompositions, 80 error slopes")

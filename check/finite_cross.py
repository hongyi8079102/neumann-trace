"""Coefficient-level cross-check of the finite lens polynomials in Q[h].

Use raw cosine moments, a binomial shift, and a backward summation for
the volume terms. This code shares python-flint with finite_global.
"""
from math import comb, factorial, prod
from flint import fmpq as Q, fmpq_poly as P
import finite_global as main

h = P([0, 1])


def by_cosine(d, s, c):
    m, N = d-1, 2*d+54
    y = d*h*h
    D = d-y
    # Upper Taylor sum rearranged by I_j, then eliminate I_j backwards.
    w = [(-2*c)**i/factorial(i) for i in range(N+1)] + [Q(0)]*4
    beta = [P() for _ in range(N+4)]
    for j in reversed(range(N+3)):
        q = w[j]*(s+y)**2
        if j >= 1:
            q += 2*w[j-1]*(s+y)
        if j >= 2:
            q += w[j-2]
        beta[j] = (q + (j+1)*D*beta[j+1])/(d+2*j)

    def component(first, boundary):
        # Integral of cos^k(theta) sin^(m-1)(theta), in the two bases
        # R_0 and sin(alpha)^m. Differentiate sin^m cos^(k-1).
        L = [P([first])]
        for k in range(1, N+4):
            prev = (k-1)*L[k-2] if k >= 2 else P()
            L.append((boundary*h**(k-1)+prev)/(m+k-1))
        ans = P()
        for j in range(N+4):
            v = sum(L[k].left_shift(j-k)*((-1)**(j-k)*comb(j, k))
                    for k in range(j+1)).left_shift(j)*d**j
            ans += (D*beta[j]-(beta[j-1] if j else P()))*v
        return ans
    return component(1, 0), component(0, 1)


def verify(d):
    s, c, tau, mu, b, delta = main.params(d)
    m = d-1
    A, B = by_cosine(d, s, c)
    assert (A, B) == main.moments(d, s, c)
    # Independent closed products for the cap coefficients and normalization.
    N = 5*d+60
    a = [Q(prod(range(m, m+i)), prod(range(m, m+2*i+1, 2))) for i in range(N)]
    t = (m+N-1)*a[-1]
    p = sum(q*(1-h)**i for i, q in enumerate(a))
    err = sum(map(abs, A.coeffs()))*sum(a)*t/(1-t)
    assert (p, err, N) == main.cap(m, A)
    def U(j):
        return Q(d**j*factorial(j), prod(range(d+2, d+2*j+1, 2)))
    M = sum((-c)**j*(s*U(j)+U(j+1))/factorial(j) for j in range(2*d+72))
    F = Q(prod(range(d-3, 0, -2)), prod(range(d-2, 0, -2)))
    if d%2 == 0:
        F *= Q(15707963, 10000000)
    assert (M, F) == main.lower(d, s, c)
    print(f'PASS d={d}: A, B, cap, error, M, F', flush=True)


if __name__ == '__main__':
    for d in range(4, 42):
        verify(d)

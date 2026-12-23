# Finite dimensions. All comparison endpoints are exact dyadic rationals.
from phase import envelope, TARGET
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Run without -O")
from functools import lru_cache


def finite(d):
    ctx.prec = 384 + 6 * d
    z = A(1) / d
    s = A("0.276") + A("0.19") * z
    c = A("0.782") + A("0.52") * z
    tau = A("0.1125") + A("0.18") * z
    if d>=33:
        s=A("0.27515")+A("0.196")*z
        c=A("0.7814")+A("0.562")*z
        tau=A("0.1090")
    p = A(d) / 2
    L = -c * p
    mass = s * L.hypgeom_1f1(1, p + 1) + (p / (p + 1)) * L.hypgeom_1f1(2, p + 2)
    assert mass > 0
    # Independent normalization check via the moments of t.
    # An odd and an even Taylor truncation sandwich the exact answer.
    a0 = A(1)
    z0 = A(0)
    for j in range(2 * d + 61):
        if j == 2 * d + 60:
            lower = z0
        z0 += a0 * (s + p * (j + 1) / (p + j + 1))
        a0 *= L / (p + j + 1)
    assert lower > 0 and not (mass < lower or mass > z0)
    # For the bound itself take the conservative lower Taylor estimate.
    mass = lower
    norm = (1 + 2 * s / d) ** p / mass**2
    C = 2 * (p + 1).gamma() / (A.pi() * d).sqrt() / (p + A(1) / 2).gamma()
    # The coefficient 2*omega_(d-1)/(sqrt(d)*omega_d) also follows
    # from the normalization integral on a hemisphere.
    bases = [A.pi() / 2] if d % 2 == 0 else [A(1)]
    for dim in range(4 if d % 2 == 0 else 5, d + 1, 2):
        bases.append(bases[-1] * (dim - 3) / (dim - 2))
    C2 = A(d) / (d - 1) / A(d).sqrt() / bases[-1]
    assert C.overlaps(C2)
    C = C2
    # Even Taylor upper bound through order 2*d+40.
    M = 2 * d + 40
    a = [A(1)]
    for j in range(1, M + 1):
        a.append(a[-1] * (-2 * c) / j)

    @lru_cache(None)
    def nu(n, l):
        # At y=0 and at all other nodes the same divergence identity applies.
        y = A(n) / (1 << l)
        w = 1 - y / d
        W = A(1) if n == 0 else w.beta_lower(p - A(1) / 2, A(1) / 2, regularized=True)
        # Independent check of W via elementary spherical-cap recurrence.
        b = (y / d).sqrt()
        side = b.acos() / bases[0] if d % 2 == 0 else 1 - b
        power = w.sqrt() if d % 2 == 0 else w
        for dim, I in zip(range(4 if d % 2 == 0 else 5, d + 1, 2), bases[1:]):
            side -= b * power / ((dim - 2) * I)
            power *= w
        assert side.overlaps(W)
        W = side
        V = C * y.sqrt() * w ** (p - A(1) / 2) - y * W
        D = d - y
        J = (D * W - V) / d
        R = s + y
        total = R * R * J
        for j in range(1, M + 3):
            W, V = V, (j * y * D * W - y * (2 * j + d - 1) * V) / (j + d - 1)
            J = (j * D * J + D * W - V) / (d + 2 * j)
            h = a[j - 2] if j >= 2 else A(0)
            if j <= M + 1:
                h += 2 * R * a[j - 1]
            if j <= M:
                h += R * R * a[j]
            total += h * J
        ratio = norm * total * (tau * y).exp()
        assert ratio > 0 and ratio < TARGET() * envelope(y, tau), (
            d,
            n,
            l,
            y,
            ratio,
            total,
        )
        return y, ratio

    # nu at a left endpoint is independent of the interval length.
    count = 0
    maxdep = 0

    def cover(n, l, depth):
        nonlocal count, maxdep
        k, j = n, l
        while j > 0 and k % 2 == 0:
            k //= 2
            j -= 1
        y, x = nu(k, j)
        delta = A(d) / (1 << depth)
        E = envelope(y.union(y + delta), tau)
        if (
            E > 0
            and x * ((c + tau) * delta).exp() * (1 + delta / (2 * (s + y))) ** 2
            < TARGET() * E
        ):
            maxdep = max(maxdep, depth)
            count += 1
            return
        assert depth < 35
        cover(n * 2, l + 1, depth + 1)
        cover(n * 2 + d, l + 1, depth + 1)

    cover(0, 0, 0)
    return d, count, maxdep


if __name__ == "__main__":
    from multiprocessing import Pool

    with Pool(4) as pool:
        table = pool.map(finite, range(2, 42))
    assert [row[0] for row in table] == list(range(2, 42))
    print("dimension leaves max_depth")
    for row in table:
        print(*row)
    print("finite dimensions verified, leaves", sum(row[1] for row in table))

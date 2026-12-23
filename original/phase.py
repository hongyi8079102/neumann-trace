"""K majorant Phi(y) = exp(-tau*y) * envelope(y,tau)."""

from flint import arb as A


def TARGET():
    return A(5000) / 3617


def envelope(y, tau):
    if tau < A("0.11"):
        b=A("0.502");m=A("0.220")
        return (1-m)*(2-(-3*tau*y).exp())+m*(1+16*b*y/9-8*(b*y)**2/9)*(-A("0.116")*y).exp()
    return (
        A(401) / 500 * (2 - (-3 * tau * y).exp())
        + A(99) / 500 * (1 + 8 * y / 9 - 2 * y * y / 9) * (-(A(223) / 2000) * y).exp()
    )

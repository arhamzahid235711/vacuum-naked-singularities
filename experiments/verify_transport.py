"""Exact identities for HZ/TJ. Run with Python 3 and SymPy.

These checks cover coefficient extraction, the regular radial reduction in
two forms, spectral factors, and endpoint functionals on polynomial tests.
No vacuum PDE is solved here. Normalizations agree with bridge.tex.
"""
from functools import lru_cache
import sympy as sp


r, n, nu, x, s = sp.symbols("r n nu x s")
D = 1 - 1/r
mu = 1/(2*r**2)
P = r*(r-1)


def regular(X):
    return (2*r**2*X.diff(r, nu) + P*X.diff(r, 2)
            + (7-4*r)*X.diff(r) + (6-n-15/r)*X)


def radial_identities():
    # Direct constraint elimination in advanced coordinates.
    k = sp.Function("k")(nu, r)
    bprime = 2*r**2*k.diff(r, nu) + 2*r*k.diff(nu) + (P*k.diff(r)).diff(r)
    L = (r**2*bprime.diff(r, 2) + 2*r*bprime.diff(r) - 2*bprime
         - (n-2)*(r**2*k.diff(r)).diff(r))
    F = -(k.diff(r, 2) + 2*k.diff(r)/r)/2
    assert sp.cancel(regular(r**5 * F) + r**3*L/2) == 0

    # Independent conversion from DHR, Eq. (193).
    def u(f):
        return -D*f.diff(r)

    def v(f):
        return 2*f.diff(nu) + D*f.diff(r)
    X = sp.Function("X")(nu, r)
    b = D*X/r**5
    E = (u(v(b)) + (2*mu-5*D/r)*v(b) + (D/r+2*mu)*u(b)
         + (D*(n-2-4*D)/r**2 + 4*mu*mu)*b)
    assert sp.cancel(regular(X) + E*r**7/D**2) == 0


@lru_cache(maxsize=None)
def b(i, k):
    h = i-k
    assert h >= 0
    monomial = x**k
    operator = (x/(1+x)*monomial.diff(x, 2)
                + (3-4*x)/(1+x)**2*monomial.diff(x)
                + ((6-n)/(1+x)**2 - 15/(1+x)**3)*monomial)
    exact = -sp.expand(sp.series(operator, x, 0, i+1).removeO()).coeff(x, i)/(i+1)
    closed = (k*(k-1) + k*(3*(h+2)+4*(h+1)) + (n-6)*(h+1)
              + sp.Integer(15)*(h+2)*(h+1)/2)/(h+k+1)
    assert sp.expand(exact - (-1)**h * closed) == 0
    return exact


def coefficients():
    Q = n*(n-2)
    system = sp.Matrix([[(n-3)/2, -1], [-2*Q, 2*(n+1)]])
    assert sp.expand(system.det()+Q+3) == 0
    for j in range(1, 7):
        c = [sp.Integer(1)]
        for i in range(j):
            c.append(sp.factor(sum(b(i, k)*c[k] for k in range(i+1))
                               / (-(j-i-1) if i < j-1 else 1)))
        alpha = (-1)**(j-1)*c[-1]
        assert sp.degree(alpha, n) == j
        assert all(v > 0 for v in sp.Poly(alpha.subs(n, n+6), n).all_coeffs())
        print(f"j={j} |Y_j(2)/I_0| = {alpha}")
        for sign in (-1, 1):
            a = (sign*Q - 3*(j+2)).subs(n, 6)
            assert (a == 0) == (sign == 1 and j == 6)
            assert sign*a >= 0


def primitive(f):
    p = sp.Poly(sp.expand(f), s).integrate().as_expr()
    return p-p.subs(s, 1)


def endpoint_tests():
    # A profile from (j+1) integrations by parts has vanishing moments
    # through j. This is independent of solving the adjoint recurrence.
    for j in range(1, 7):
        k = ((s-1)**(j+3) * (s-2)**(j+3)).diff(s, j+1).expand()
        assert all(primitive(k*s**h).subs(s, 2) == 0 for h in range(j+1))
        moment = primitive(k*s**(j+1)).subs(s, 2)
        assert moment != 0
        for ell in (2, 3, 6):
            lam = ell*(ell+1)
            for sign in (-1, 1):
                C = sp.Rational(sign*lam*(lam-2) - 3, 2)
                ys = [primitive(C*primitive(k)+sp.Rational(3, 2)*s*k)]
                for i in range(j):
                    assert ys[i].subs(s, 2) == 0
                    rhs = sum(b(i, h).subs(n, lam)*s**(i-h)*ys[h] for h in range(i+1))
                    ys.append(primitive(rhs))
                I0 = primitive(s**(j-1)*ys[0]).subs(s, 2)
                assert I0 == (C-sp.Rational(3, 2)*(j+1))*moment/(j*(j+1))
                assert (ys[-1].subs(s, 2) == 0) == (j == 6 and sign == 1 and ell == 2)


if __name__ == "__main__":
    radial_identities()
    coefficients()
    endpoint_tests()
    print("Both radial identities and 36 independent polynomial endpoint tests passed.")


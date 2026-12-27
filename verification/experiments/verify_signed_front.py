"""Component checks for MS-6, GC-017c, MS-R5a and MS-R6.

No evolution, PDE bound, convergence or causal conclusion is tested.
Run with python3 experiments/verify_signed_front.py and SymPy.
"""
from sympy import Matrix, cancel, eye, expand, symbols


def check(value):
    for expression in list(value) if isinstance(value, Matrix) else [value]:
        assert cancel(expand(expression)) == 0, expression


def squared(A):
    return (A.T * A).trace()


def signed_front():
    # Normal coordinates for g_0. P has entries nabla_i B^j.
    P = Matrix(2, 2, symbols("p0:4"))
    D = P.trace()
    kappa, eps, plateau, integral = symbols("kappa eps a I")
    tracefree = P + P.T - D * eye(2)
    m, n, dm, dn = symbols("m n dm dn")
    M = Matrix([[m, n], [n, -m]])
    dM = Matrix([[dm, dn], [dn, -dm]])  # covariant derivative along B
    lie = dM + P * M + M * P.T
    frozen = lie - (tracefree * M + M * tracefree)/2 - (D/2 + 2*kappa)*M
    check(frozen.trace())
    # MS-6 independent coefficient from the reversed null row (SD4)
    v_hL, v_trl = -2*kappa, 2-D
    real = 1 - v_hL + 2*v_hL - v_trl/2
    check(real - D/2 + 2*kappa)
    skew = (P-P.T)/2
    check(frozen - dM - (skew*M+M*skew.T) - real*M)
    # Differential cancellation before integration on the closed sphere.
    energy_rate = 2*(M.T*frozen).trace()
    divergence = 2*(M.T*dM).trace() + D*squared(M)
    check(energy_rate - divergence + 4*kappa*squared(M))
    D2 = eps**2 * (plateau**2 - integral/2)/2
    k2 = eps**2 * integral/16
    check(D2/2 - 2*k2 - eps**2*(plateau**2-integral)/4)
    print("MS-6 and GC-017c: real coefficient, skew slots, angular divergence and axial leading coefficient agree.")


def affine_curvature():
    # Regular cut. J maps Lie labels to a parallel screen. J' = X J.
    # X is symmetric, its trace-free part is the shear. X' = -X^2 - A.
    J = Matrix(2, 2, symbols("j0:4"))
    h, s, t, a, b = symbols("h s t a b")
    X = Matrix([[h+s, t], [t, h-s]])
    A = Matrix([[a, b], [b, -a]])
    dX = -X*X-A
    Y, dY = X-eye(2)*h, dX-eye(2)*dX.trace()/2
    dJ = X*J
    inv = J.inv()
    S = inv*Y*J
    der = -inv*dJ*S + inv*dY*J + inv*Y*dJ
    check(-der - 2*h*S - inv*A*J)
    # Exponents in z. d/dt = -z d/dz, d||M||^2/dt = -4 kappa ||M||^2.
    kappa = symbols("kappa", positive=True)
    m_sq, velocity = 4*kappa, 2*kappa
    a_sq = m_sq + 2*(velocity-1)
    check(a_sq + (-2*kappa) - (-2 + 6*kappa))
    check(a_sq/2 + (-2*kappa) - (-1 + 2*kappa))
    # Jacobi field representation includes a cut with a variable affine offset.
    shift = Matrix(3, 3, [symbols("lapse2"), *symbols("o0:2"),
                           0, 1, 0, 0, 0, 1])
    check(shift.det()-symbols("lapse2"))
    print("MS-R6: Lie-screen Riccati identity and marked exponents -2+6κ and -1+2κ agree.")


def optical_range():
    # Frame in order u, x, theta1, theta2. All coefficients at one event.
    v0, omega, Jac = symbols("V0 omega Jac", positive=True)
    a = symbols("a")
    b, c, p = [Matrix(symbols(x+"0:2")) for x in ("b", "c", "p")]
    E = Matrix(2, 2, symbols("e0:4"))
    N, L = Matrix([1,0,0,0]), Matrix([a,1,*b])
    screens = c.row_join(Matrix.zeros(2,1)).row_join(E)
    gbar_inv = -(N*L.T + L*N.T)/2 + screens.T*screens
    H = a-b.dot(p)-(c-E*p).dot(c-E*p)
    level = Matrix([1, -H, *(-p)])
    check(level.dot(gbar_inv*level))
    # dU = d(u-F)/Jac, V_R=V0/(1-x), g = V0^2 Omega^{-2} gbar.
    dVR = Matrix([0,v0/omega**2,0,0])
    check(-2*(level/Jac).dot(omega**2/v0**2*gbar_inv*dVR)-1/(Jac*v0))
    print("MS-R5a: null graph Hamiltonian and inverse squared lapse 1/(V0 J) agree.")


if __name__ == "__main__":
    signed_front()
    affine_curvature()
    optical_range()

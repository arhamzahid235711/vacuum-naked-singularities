"""Diagnostics for the fixed profile of GC-017 and limiting degree-two mode of GC-030.

The sample geometry and radial scale below are for the displayed leading equations.
There is no numerical assertion about the nonlinear smallness thresholds.
"""
import numpy as np
from scipy.integrate import cumulative_trapezoid, quad, solve_ivp
from scipy.special import expit
import sympy as sp


def projection():
    # theta, phi components in round coordinates. A constant axial rotation c
    # cancels from S_q. The only nonzero entries are T_{theta,phi}=T_{phi,theta}.
    th, c = sp.symbols("theta c", real=True)
    s, t = sp.sin(th), -sp.cos(th)
    T = sp.simplify(s**2*sp.diff(t+c, th))
    assert sp.simplify(T - s**3) == 0
    # D_theta T_{theta,phi} + D_phi T_{phi,phi}/sin^2(theta).
    div = sp.diff(T, th) - sp.cot(th)*T + 2*sp.cot(th)*T
    assert sp.trigsimp(div + 4*t*s**2) == 0
    assert sp.trigsimp(sp.diff(-s**4/4, th) - t*s**3) == 0
    assert sp.integrate(t**2*s**3, (th, 0, sp.pi)) == sp.Rational(4, 15)


def leading(gamma):
    # Symmetric smooth plateau. Split out the transitions for quadrature.
    def a(x):
        z = x / gamma
        if z <= 1:
            return 0.
        if z >= 2:
            return 1.
        return expit(1/(2-z) - 1/(z-1))

    def integral(func):
        return 2 * quad(func, 0, np.pi/2, points=[gamma, 1.5*gamma, 2*gamma],
                        epsabs=1e-14, epsrel=1e-13)[0]

    A = integral(lambda x: a(x)**2*np.sin(x))
    # Integration by parts using the primitive -sin^4(theta)/4 above.
    b = 15/16*integral(lambda x: a(x)*np.sin(x)**3)
    print(f"gamma={gamma:g}, A={A:.12f}, b2={b:.12f}, "
          f"max leading coefficient={(1-A)/4:.10f}, H'_a(pi/2)={(2-A)/4:.3e}")
    assert b > 0 and (1-A)/4 < -.2
    return b


def mode(a0, b, npts):
    # GC-030 (1), per unit twist. Exact integrating factors (r+v)^3 for n,
    # (r+v) for y. Subtract and integrate the log part of h analytically.
    rstar = a0**2
    v = 1.15*rstar*np.linspace(0, 1, npts+1)**4
    logv = np.zeros_like(v)
    logv[1:] = np.log(v[1:]/a0)
    f, n0, y0 = -1.5*b, -b, .5*b

    def rhs(tau, H):
        r = np.exp(-tau)
        z = r + v
        sing = f*(logv + tau)

        def moment(j):
            return v**(j+1) * (sing - f/(j+1))/(j+1)

        def integral(q):
            return cumulative_trapezoid(q, v, initial=0.)

        n = (r**3*n0 - 4*(integral(z*z*H)
                           + r*r*moment(0) + 2*r*moment(1) + moment(2)))/z**3
        y = (r*y0 + integral(H-n) + moment(0))/z
        # At v=0, v*sing is zero and n0-y0=f.
        return (-v*(H+sing) + r*(n-y))/z - f

    stop = -np.log(rstar)
    sol = solve_ivp(rhs, [0., stop], np.zeros_like(v), method="DOP853",
                    rtol=2e-11, atol=5e-13, t_eval=[stop])
    assert sol.success
    return sol.y[-1, -1] + f*(logv[-1]+stop)


if __name__ == "__main__":
    projection()
    b2 = leading(1.e-3)
    a0 = 1/200
    print(f"a0={a0:g}, r*=a0^2, limiting h(-log r*,1.15 r*)")
    values = []
    for count in [128, 256, 512, 1024]:
        values.append(mode(a0, b2, count))
        print(f"{count:>5} intervals   {values[-1]:.10f}")
    # Check refinement of this sample. No numerical lower bound is used in MS.
    assert np.all(np.isfinite(values))
    assert abs(values[-1]-values[-2]) < .3*abs(values[-2]-values[-3])

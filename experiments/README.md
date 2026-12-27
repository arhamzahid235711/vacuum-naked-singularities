# Reproducing the calculations

Run `make experiments` at the root. The recorded environment was Python 3.12.14, SymPy 1.14.0, NumPy 2.3.5 and SciPy 1.17.0. The scripts use no external data.

* `verify_transport.py` checks the two radial reductions, the signed coefficients, HZ determinant and 36 polynomial endpoint tests of TJ.
* `verify_horizon.py` checks the graph transformation, algebraic curvature model, scalar matrix inverse (opposite graph sign convention), and 32 finite harmonic tests.
* `verify_optics.py` checks identities in the alternative optical controls.
* `referee1-check.py` and `referee2_radial.py` are independent algebra checks. The latter prints three zero residuals.
* `verify_fixed_scale.py` tests the exact scalar-loop identity, then a numerical cell approximation and the first control derivative. With 20 pulse groups, the illustrative maximum error decreased from 9.25 × 10⁻³ for 8 cells to 1.43 × 10⁻⁴ for 512 cells. The numerical model uses piecewise constant intensities. The proof uses smooth pulses.

* `verify_multiscale.py` checks the real null-frame contractions of the two Weyl spinor blocks, the corrected Gauss and normal curl trace, the physical and conformal Sachs equations, the coefficients in the two front transport cancellations and the flat conformal current. Separately it solves the plane-wave profile equations of GC-019 with a normalized smooth compactly supported bump and amplitude 0.3. Reparametrizing the transition by $u=\delta s^3$ smooths the fractional weight in quadrature. At layer half-widths $2^{-4},2^{-7},2^{-10},2^{-13},2^{-16}$, the weighted squared extreme integral drops by a factor two per step while the unweighted signed integral stays at $-0.3$. The analytic expression for this cost is $0.09\delta^{1/3}\int |t|^{4/3}\rho(t)^2\,dt$. A direct quadrature of the fractional weight failed the requested tolerance at $2^{-13}$. The cubic parametrization resolves this quadrature issue.

* `verify_signed_front.py` compares the two screen slots in the frozen shear operator with the real coefficient in (SD4), checks the local angular divergence identity of MS-R6, and computes the powers after changing the affine measure. It checks the Jacobi matrix calculation in an arbitrary invertible Lie basis and the MS-R5a graph and lapse identities for general screen coefficients in (S12). The checks are local symbolic equalities. They do not prove the flow bound, small error estimates or the existence of a trace.

* `verify_marked_cut.py` checks the magnetic moment identity and the two quadratic Weyl contractions for arbitrary symmetric trace-free electric and magnetic matrices. It checks the Lorentz generator on bivectors and the two commutator blocks in MS-R7a, then the affine inverse, connection entries, and null graph, shift and lapse formulas used in MS-R7. It does not establish the compactness or the comparison arguments.

* `verify_short_cone.py` checks the degree-two divergence and radial projection primitive in [GC-030](../research/multiscale/GC-030-short-nonidentity.md). It samples one [GC-017](../research/multiscale/GC-017-reference.md) plateau with $\gamma=10^{-3}$. For the limiting system (1), the integrating factors for $n$ and $y$ are $(r+v)^3$ and $r+v$. It integrates the logarithmic part analytically and uses trapezoids for the remainder with DOP853 in $\tau$. The calculation at $a_0=1/200$ uses four increasingly fine grids. It does not certify the nonlinear thresholds or a pointwise lower bound for the physical solution.

These computations do not integrate the vacuum Einstein field equations in spacetime and provide no direct evidence of global regularity.

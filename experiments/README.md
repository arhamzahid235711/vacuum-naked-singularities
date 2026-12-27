# Reproducing the calculations

Run `make experiments` at the root. The recorded environment was Python 3.12.14, SymPy 1.14.0, NumPy 2.3.5 and SciPy 1.17.0. All six programs completed successfully in the same run as the PDF and Lean builds. The scripts use no external data.

* `verify_transport.py` checks the two radial reductions, the signed coefficients, HZ determinant and 36 polynomial endpoint tests of TJ.
* `verify_horizon.py` checks the graph transformation, algebraic curvature model, scalar matrix inverse (opposite graph sign convention), and 32 finite harmonic tests.
* `verify_optics.py` checks identities in the alternative optical controls.
* `referee1-check.py` and `referee2_radial.py` are independent algebra checks. The latter prints three zero residuals.
* `verify_fixed_scale.py` tests the exact scalar-loop identity, then a numerical cell approximation and the first control derivative. With 20 pulse groups, the illustrative maximum error decreased from 9.25 × 10⁻³ for 8 cells to 1.43 × 10⁻⁴ for 512 cells. The numerical model uses piecewise constant intensities. The proof uses smooth pulses.

These computations do not integrate the vacuum Einstein field equations in spacetime and provide no direct evidence of global regularity.

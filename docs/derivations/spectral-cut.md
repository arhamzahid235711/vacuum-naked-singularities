# Spectral cut formula and fixed-point witnesses

The eleven modules listed in [the source inventory](../../verification/records/geometric.sha256) extend the batches described in [the marked inverse](marked-inverse.md) and [the meridian calculation](meridian.md). Import Vacuum.Fixed.Geometric. References are to prescriptions.tex of 75bcb67.

## What is proved

In Legendre.lean the polynomials \(L_n=n!P_n\) are constructed by the first-order recurrence \(L_{n+1}=(n+1)tL_n-(1-t^2)L'_n\). The proof gives the round eigenvalue equation, the normalization at 1, parity, degree and polynomial span. Pairing, Green and Moment define the actual measure \(2\pi\,dt\), Green's formula with endpoint flux zero, normalized even and odd harmonics and their coefficients. Only interior derivatives and continuous extensions of both value and slope are required for the integration by parts. Residual and Parseval prove Parseval's equality by finite orthogonal subtraction and Weierstrass approximation. These implications include uniqueness of continuous even functions from their even coefficients.

In Coordinates, Represents m c f means that entry \(i\) divided by \((1+2i(2i+1))^{m/2}\) is the round moment of f against the normalized harmonic of degree \(2i\). The three arrays at a trial represent \(C-2,C'-2,\delta\), with orders \(k+1,k+1,2\), in that order. For even \(\delta\) the squared norm of its order-two array is precisely \(\int(\delta-\Delta\delta)^2dA_q\). Error, Coordinates and GeometricCut integrate the **local** meridional estimate from (10), before setting \(C=C'\), to obtain (11) with bound \(176e\) in terms of the component bound e in meridian.md. The proof uses Bessel for the output and Parseval for the displacement. No estimate on the Laplacian beyond membership is imposed. The threshold \(e\le1/256\) leaves room below the multiplier gap \(8/7\). Cut detection gives pointwise vanishing throughout the closed height interval, including the poles. TrialLimit derives equality of both expansions throughout the interval and continuity of individual moments from uniform convergence of the returned expansion.

Vacuum.Fixed.geometric_fixed_points in Geometric.lean proves the two conclusions for all sufficiently small radii d and then all sufficiently small positive amplitudes. It includes the two pointwise conclusions above, the exact spectral prescriptions and the original high-order bounds for the two fixed points. It uses the Schauder argument of Closure and the uniform amplitude estimates of Radii. It omits both the spectral cut remainder hypothesis and the coefficient continuity hypothesis of the earlier result. See TrialCuts, GeometricData and BothExact for the exact hypotheses and conclusions.

## Remaining inputs

This chain starts at the scalar component formula (10) and component bounds on every trial. It presupposes a cap construction on the trial domain, twice differentiable displacement in the indicated meridional sense, continuous expansion fields, continuity in the parameters, recording of the three arrays, the chart estimates, the metric estimate and the two ray limits. It does not yet construct fields from all high-order arrays, derive the spacetime origin of (10) or prove the chart and ray estimates. There is no statement of unconditional spacetime existence.

## Checks

Lean 4.37.1 accepted all eleven modules. The imported declarations audit for Vacuum.Fixed.Geometric checked 599 declarations, including 388 proof constants, with only propext, Classical.choice and Quot.sound. The local logs are [declaration audit](../../verification/records/geometric-audit.txt) and [Lean replay](../../verification/records/geometric-replay.txt).
Lean kernel replay accepted all 28 modules in the local Vacuum.Fixed build. The parent repository’s separate Model module was excluded from this local search path.

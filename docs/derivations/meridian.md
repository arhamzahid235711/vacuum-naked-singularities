# Geometric cut detection in Lean

This independent batch proves the implication from the scalar coordinate form of (10) in GC-027b (75bcb67 prescriptions.tex, lines 3480–3484) to the full pointwise conclusion (12). Import Vacuum.Fixed.Detection. The main theorem is Vacuum.Fixed.Meridian.Cut.detect. It does not take (11) or spectral estimates as an input.

Write \(t=-\cos\theta\), \(R=1-t^2\) and \(g=e^{2\phi}(dt^2/R+R\,d\psi^2)\). Let \(P=Ra=B^t,\ D=P'+2P\phi',\ y=\eta_t,\ d=\delta,\ p=d',\ w=(Rp)',\ h=1+Pp\), where a prime denotes a height derivative. For invariant functions \(k=(p/h)dt\), \(\mathcal L_B k\) has component \((Pp/h)'\) in the t direction and \(Y_{ee}=-1+P'+(t+R\phi')a\) on the unit meridian. Meridian.Data.changed records (10) with each contraction separate. The algebraic reduction in Data.changed_eq gives
\[
 C'=e^{-2d}\left[hC+e^{-2\phi}
 \left(-2\,\frac{w-a'(Rp)^2}{h^2}-4yRp-(D+4\kappa)\frac{Rp^2}{h}\right)\right].
\]
In particular the fraction in the first differentiated term equals \((Rp/h)'\).

Assume the absolute values of \(C-2,\phi,D,\kappa,d,\sqrt R\,p,\sqrt R\,a,Ra',\sqrt R\,y\) are at most \(e\le1/16\) on the open upper meridian. Small.estimate gives
\[
 |C'-C+2(w+2d)|\le88e(|w|+\sqrt R\,|p|+|d|).
\]
The proof controls the lapse denominator and both exponential factors. No smallness of w is imposed. At \(e\le1/256,\ C'=C\) the quantity \(J=4(w+2d)^2-d^2-Rp^2-w^2\) is nonpositive.

For an even cut, \(p(0)=0\). The derivative identity in flux_deriv is
\[
 \left(112 R(1-3t^2)p(p/t)+544dRp\right)' =
 49J-15(d^2+w^2)-79Rp^2-112R^2(p'-p/t)^2-20(w+6d)^2.
\]
The divided difference at zero is assigned the derivative there. Assuming only d and p continuous on the closed interval with the two indicated derivatives in the open interval, the primitive extends continuously and vanishes at both endpoints of the half-interval. It is constant by monotonicity. Its derivative vanishes in the open half, which forces d to be zero. Evenness and continuity give the assertion everywhere. The equatorial Neumann condition is proved from evenness.

The passage from spacetime data to these coordinates, the connection calculation deriving (10) itself and the smallness of the listed coefficients are external inputs. The theorem gives a pointwise alternative to the spectral detection argument. Linking geometric coefficient arrays to the abstract spectral cut estimate in Vacuum.Fixed.Cut is separate. There is no formal cap existence result in this batch.

## Verification

The five files in [the source inventory](../../verification/records/meridian.sha256) passed Lean 4.37.1. The imported declarations audit for Vacuum.Fixed.Detection covered 117 declarations, including 59 proof constants, with only propext, Classical.choice and Quot.sound. Lean's kernel replay accepted the seventeen modules in Vacuum.Fixed. See [declaration audit](../../verification/records/meridian-audit.txt) and [Lean replay](../../verification/records/meridian-replay.txt). This is a local verification.

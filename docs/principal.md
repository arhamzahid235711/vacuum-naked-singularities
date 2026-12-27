# Reading the principal statement

[Section 2](../paper/sections/statement.tex) · [Lean statement](../formalization/Vacuum/Instability/Statement.lean) · [Completion ledger](manuscript-index.md)

**Open.** `Vacuum.Instability.Principal` defines the proposition under investigation. No declaration proves it. Neither kernel replay of the definition nor the two local Comparator checks verify this proposition. The translation itself is undergoing review.

## Order of choices

For each set of regularity orders the statement chooses the axial seed, angular cutoff and parameter reserves once. The [direct and supplied inputs](../formalization/Vacuum/Instability/Trials.lean) have separate quantifiers.

1. In the direct assertion, one estimate constant works for all sufficiently small positive amplitudes. For each amplitude and each prescription the interior and change of angles must be constructed. The [two prescriptions](../formalization/Vacuum/Instability/Prescription.lean) use the physical marking for the first and the conformal normalization for the second. There is no equality or inequality condition on the two witnesses.
2. For each supplied bound and required length, a constant and then a smallness threshold must work for every eligible supplied interior. Existence of these interiors is not the proof of the direct assertion.
3. For each application, the auxiliary data, overlap and long outgoing continuation are chosen at fixed amplitude. The additional quantifier over retained designs tests the specified continuation, including the finite-order alternative. The [reference and family](../formalization/Vacuum/Instability/Approximation.lean) for each such design are fixed before taking the limit in the repair radius.

## Meaning and proof obligations

* [Physical geometry](../formalization/Vacuum/Instability/Interior.lean) uses four-dimensional coordinate metrics and their Levi-Civita symbols. The distributional vacuum test contracts the curvature. The local integrability requirement for every curvature component and the affine tidal test are separate. Construct these metrics, boundary charts and joins and prove the field equations and all three interface assertions.
* [Marked cones](../formalization/Vacuum/Instability/Cone.lean) require an actual tetrad and radial null geodesics. Prove the regular vertex construction, the stationarity estimates and both exact marking identities, starting with the constraint repair, local Einstein launch, uniform evolution, compactness and uniqueness. A bare fixed point in the angular library does not provide any of these spacetimes.
* [Convergence](../formalization/Vacuum/Instability/Convergence.lean) and all completeness conclusions use the same family at every sufficiently small positive radius. Derive the optical and curvature estimates in the fixed charts and the joint divergence near the moving cut. Check equivalence of chart and covariant norms, including the change of frames for the measured curvature.
* [Global conclusions](../formalization/Vacuum/Instability/Normal.lean) test every future null initial vector separately from the inward affine lengths at the designated end. Construct the full exterior and conformal region, prove continuation for all exit cases and identify the reference end. Prove [maximality and universality](../formalization/Vacuum/Instability/Development.lean) and the [product comparisons](../formalization/Vacuum/Instability/Identification.lean) in their respective classes.

Outstanding translation checks include independence of auxiliary choices for supplied designs, finite derivative budgets on both sides of the moving interface, and the representative conditions for weak exterior competitors. In the collared class the Lean vertex patch uses a twice differentiable extension near the regular event. Justify this choice in the maximality test by transporting the source collar, or quantify over the more general attached competitor directly. For regular competitors one must use the adapted Sobolev atlas and identify canonical time traces before appealing to classical comparison theorems. None of these equivalences is certified by the correspondence index.

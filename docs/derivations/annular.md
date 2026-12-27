# Positive-side comparison on physical annuli, stage one

The manifest annular.sha256 covers thirteen modules. I compiled these using Lean 4.37.1 with the existing Geometry and Shell sources. The declaration audit in work/AnnularAudit.log checked 3,039 project declarations including 2,176 proof constants in the import closure. The replay in work/AnnularReplay.log passed for all 28 Vacuum.Cap modules present at the time. This is a local audit and independent kernel replay, subject to the principal tree's own import and build checks.

## Actual statement

The entry point is Vacuum.Cap.Comparison.annular in Vacuum/Cap/Annular.lean. It takes two normalized classical Lorentz vacuum charts of order at least one and an interior point in their positive annuli. It assumes individual Geometry.geometrySum bounds for both, the weightedLow bound for solution two, a bound on the background speed and a shell cutoff. It computes a divergence for the first geometry of a genuine signed difference current and proves

    div current + (μ/256) bulk ≤ 16·10¹¹(1+(2(1+K))²) cost.

Here bulk is the positive spacetime density of the curvature difference with exponents 4/3, 0, −1/2, −1/2, −1/2, in order W₀ through W₄. The current uses the actual Weyl differences and the difference δP in the W₂−P slot only in pair 1. The cost has exactly three contributions.

1. ε² bulk.
2. ε² times the squared angular derivatives of δBm and |s|^(−1/3) times those of δCbar, summed before multiplication by ε².
3. The squared differences of all scaled connection entries and all frame velocities, multiplied by ε²|s|^(−5/6) plus the order-one mixed extreme integrand of solution two. The frame velocities here are temporal components divided by u and the remaining components unchanged.

The error from the second solution's differentiated W₀ occurs in item 3 with its true 4/3 weight. No small difference, bounded pointwise extreme term, gap field or additional curvature equation is supplied as an assumption. The proof differentiates the correction using the optical equations and vacuum, avoiding a forbidden derivative along L. The bounds then come from the individual shell sums.

## Remaining obligation

This is the pointwise estimate in the positive region. Recovering the connection, frame and angular gaps, integrating across the core and proving decay, uniqueness and realization still require further work. No global comparison follows from this module alone.

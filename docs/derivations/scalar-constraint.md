# Scalar constraint and moving-clock calibration

These are additions after the review in [the fixed version](../reviews/75bcb67/band.md). The five files in [the source inventory](../../verification/records/band.sha256) are new and require no edits to the imported modules. Import Vacuum.Band.Constraint for the theorem or Vacuum.Band.Witness for it and the calibration.

## One-sided application

Vacuum.Band.marked_constraint (Band/Constraint.lean 33–47) has exactly the conclusions and cover hypotheses of marked_optics. Its remaining input asks that the reference satisfy Optical.Ray.ConstraintAt at every strictly positive affine parameter except at most one per ray. This is the actual differential equation (MS.1) on the regular intervals. Both shear and area are computed from the given positive cut metric. The equation is a HasDerivAt statement about the area derivative. It is not merely an equality of totalized derivatives at points where differentiation might fail. The vertex normalization and vacuum realizability of the profiles are separate geometric facts. They are not needed to deduce these estimates.

In Optical/Scalar.lean 29–48, Ray.VacuumAt.constraint shows that the earlier open-chart hypothesis implies the new input. Lines 50–99 differentiate the physical metric using the two compactified factors. The derivative is symmetric by symmetry of the actual metric in a neighborhood of each positive affine parameter. The shear is the mixed trace-free part of half the derivative. The explicit two-dimensional identity in Geometry/ShearEnergy.lean gives nonnegative trace of its square. Positive definiteness is derived directly from the profile in Band/Constraint.lean 39–41. The scalar equation now implies concavity. Lines 101–147 prove the lower slope bound through the exceptional parameter and the common lower bound for the entire reference and all sufficiently late members. The result relies on the positive, continuous endpoint ratio on the compact sky and on uniform first-jet convergence.

The new theorem avoids an assumption of a two-sided vacuum extension for the late initial cone. It does not construct a one-sided spacetime. The stronger input in Optical.AffineTrace and Rough.Separation remains explicit there.

## A nonempty instance

In Band/FlatPatch.lean 22–99 the flat sky is injective in the stereographic labels. The differential of the sky, orthonormal angular frame and cut metric \(s^2 I\) are proved over the entire chart. In Clock/Calibration.lean 22–145 the label set is the closed unit square in the sup norm on two coordinates. Its interior has positive Haar measure. The clocks \(h_i(t,y)=2t-1/2+y_0/(8(i+1))\) satisfy Stable with radial lower bound 2 and full upper bound 3. Each image of the middle cut is nonconstant in direction. The motion is artificial on a regular, genuinely realized cone. Band/Witness.lean 23–88 applies Stable.moving to the fixed profiles \((I,I,1)\), proves Cover for every \(0<\sigma\le1\), realizes each ray by the Minkowski launch with the corresponding label and orthonormal screen, and applies the stronger original marked_optics. The scalar implication then follows also from Ray.VacuumAt.constraint. This instance uses one positive-area angular patch. It is neither a singular example nor a construction of a global atlas.

## Checks

All five modules elaborated with Lean 4.37.1. Kernel replay accepted the five individual modules. The imported declaration audit of Vacuum.Band.Witness covered 1464 declarations, including 1104 proof constants, with only propext, Classical.choice and Quot.sound. The local logs are [Lean replay](../../verification/records/band-replay.txt) and [declaration audit](../../verification/records/band-audit.txt). No external replay is claimed.

module

public import Vacuum.Instability.Seam

/-!
# The central world line, normalized frame and product class

The same direction labels are used at each axis time. The launch
condition is stated in the affine coordinate, not in a nonaffine
incoming clock. The outgoing cones have a common family of dilations
on the homogeneous side.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Product
variable {M : Cone} (P : Product M)

def axisRay (u : ℝ) (ξ : Sky) (t : ℝ) : M.B :=
  P.site u (P.V u (t - P.seam u ξ) ξ) ξ

def normalization : Prop :=
  ∀ u ∈ Uset, ∃ (C : Observation M) (x : ℝ → Vec) (E : Vec ≃L[ℝ] Vec),
    P.axisLine u ∈ C.domain ∧
    (∀ᶠ t in 𝓝[Uset] u, P.axisLine t ∈ C.domain ∧ C.read (P.axisLine t) = x t) ∧
    ContDiffAt ℝ 8 x u ∧ ContDiffAt ℝ 8 C.coord.g (x u) ∧
    (∀ v w, C.coord.g (x u) (E v) (E w) = minkowski v w) ∧
    C.coord.timelike (x u) (E timeAxis) ∧
    HasDerivAt x (2 • E timeAxis) u ∧
    ∀ ξ : Sky, HasDerivWithinAt (C.read ∘ P.axisRay u ξ) (E ξ.val) (Ici 0) 0

def markingOrder (n : ℕ) : Prop :=
  ∀ o t, 0 < t → ∀ y, ∃ j, M.point t (skyChart o y) ∈ (M.face j).U ∧
    ContDiffAt ℝ n ((M.face j).trace o) (t,y) ∧
    Function.Injective (fderiv ℝ ((M.face j).trace o) (t,y))

structure Admissible : Prop where
  optical : P.fields 8
  clock : P.clockLaw
  boundary : P.marked
  axes : P.normalization
  scaling : P.homogeneous
  seam : P.joined 64
  rank : markingOrder (M := M) 7

/-- No equality of affine seam positions, auxiliary clocks, or
earlier homogeneous geometries is assumed here. -/
def identified : Prop :=
  ∀ (N : Cone) (Q : Product N), Q.Admissible → M.sameData N →
    M.comparable N ∧ N.incomplete ∧ N.maximal

end Product
end Vacuum.Instability

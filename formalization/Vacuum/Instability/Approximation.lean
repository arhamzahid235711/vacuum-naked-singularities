module

public import Vacuum.Instability.Identification

/-!
# The conclusions for one prescribed physical cone

Only the reference has access to the puncture, the incoming trace
and the prescribed outgoing continuation. The single family P
carries every optical, curvature, and global conclusion.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Exterior

def smoothResult (N : Cone) :=
  N.smooth ∧ N.constrained ∧ N.development ∧ N.futureComplete ∧ N.maximal ∧ N.universal

structure Approximation (M : Cone) (Λ : Sky → ℝ) (σ r : ℝ) (P : ℝ → Cone) : Prop where
  radius : 0 < r
  repairs : ∀ a ∈ Ioo 0 r, smoothResult (P a)
  optical : opticalLimit M P
  slopes : slopeLimit M P r
  shear : ∀ p : ℝ, 1 ≤ p → p < 6 →
    MovingCut.RayLimit small (Ioi 0) p (fun a => (P a).S) M.S
  strong : strongLimit M P σ
  curvature : tidalLimit M P
  rough : separation M P r Λ

/-- Existence of the complete geometric reference with a specified
marked metric, including the comparison assertions. -/
structure Realization (I : InteriorInput) (W : Auxiliary) (D : Design)
    (a : ℝ) (n N : ℕ) (M : Cone) (P : Product M) : Prop where
  prescribed : P.prescribed I W D a
  classOf : P.Admissible
  exterior : ∀ o x, x ∈ positiveRegion → (P.A o).regularAt n x
  seam : P.joined (max N 64)
  range : P.fullRange
  constraints : M.constrained
  noSurface : M.noImpulse
  noPulse : M.noTidalImpulse
  short : M.incomplete
  maximal : M.maximal
  identity : P.fixedGauge
  sameMark : Product.identified (M := M)
  comparison : P.comparison

def Design.instability (D : Design) (I : InteriorInput) (W : Auxiliary)
    (a ε : ℝ) (n N : ℕ) :=
  ∃ (M : Cone) (P : Product M), Realization I W D a n N M P ∧
    ∃ (r : ℝ) (repairs : ℝ → Cone), Approximation M P.Λ (ε^2/64) r repairs

end Vacuum.Instability

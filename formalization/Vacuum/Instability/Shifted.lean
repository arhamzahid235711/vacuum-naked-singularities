module

public import Vacuum.Instability.Completion

/-!
# Shifted gauge on the complete physical overlap

The new angle is transported from u = −v. The old label map F
takes the selected initial labels into the marked directions.
Beyond the overlap the raw triple and the radial multiplier fix
the same affine metric and the same clock.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

def directionVelocity (o : Sky) (y v : Label) := Geometry.D v o.sky y

def transported (A : Fields) (v r : ℝ) (ξ ζ : Sky) :=
  ∃ ψ : ℝ → Sky, ψ (-r) = ξ ∧ ψ (-v) = ζ ∧
    ∀ u ∈ Icc (-v) (-r), HasDerivWithinAt (fun t => (ψ t).val)
      (directionVelocity (ψ u) 0 ((values A u v).b (ψ u) 0)) (Icc (-v) (-r)) u

structure Raw where
  Θ : ℝ → Sky ≃ₜ Sky
  h : ℝ → AngleField
  l : ℝ → Sky → ℝ
  b : ℝ → Sky → Vec
  multiplier : ℝ → ℝ

namespace Raw
variable (R : Raw)

def overlap (W : Auxiliary) (F : Sky ≃ₜ Sky) (a : ℝ) :=
  ∀ v ∈ Icc (a/2) a, R.multiplier v = 1 ∧
    ∀ ξ, transported W.A v (rStar a) ξ (F (R.Θ v ξ))

def realizes (D : Design) (a : ℝ) :=
  let r := rStar a
  ∀ v ≥ a/2, 0 < R.multiplier v ∧
    (∀ ξ, 0 < R.l v (R.Θ v ξ) ∧
      HasDerivWithinAt (fun w => r*D.clock (w/r) ξ) (R.l v (R.Θ v ξ)) (Ici (a/2)) v ∧
      HasDerivWithinAt (fun w => (R.Θ w ξ).val) (R.b v (R.Θ v ξ)) (Ici (a/2)) v) ∧
    ∀ o y p z, R.Θ v (skyChart o y) = skyChart p z →
      let L := fderiv ℝ (transition (R.Θ v) o p) y
      let aff := D.clock (v/r) (skyChart o y)
      Function.Bijective L ∧
      ∀ w t, r^2 * form (D.metric o aff y) w t =
        (R.multiplier v)^2 * form (R.h v p z) (L w) (L t)

def terminal (a : ℝ) :=
  ∃ α > (0:ℝ), ∀ v ≥ (2:ℝ),
    R.multiplier v = α*v + rStar a ∧ R.h v = (fun _ => round) ∧
    R.l v = (fun _ => 1) ∧ R.b v = 0 ∧ R.Θ v = R.Θ 2

end Raw
end Vacuum.Instability

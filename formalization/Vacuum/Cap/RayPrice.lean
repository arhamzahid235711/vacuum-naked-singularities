module

public import Vacuum.Cap.CutEstimate
public import Vacuum.Geometry.FrameLaws

/-! The exposure on one incoming ray used in the positive comparison.
The stronger integrable singularity in the metric term permits the
weighted transverse estimate at the last step. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round

variable (P : Face)

def exposure (ε : ℝ) (x : Vec) :=
  P.curvature x + ε^2 * (envelope (x 0/x 1) * P.difference x + P.gradients x)

def activated (ε : ℝ) (x : Vec) := P.exposure ε x + full P.incoming x

theorem exposure_nonneg (ε : ℝ) (x : Vec) : 0 ≤ P.exposure ε x :=
  add_nonneg (P.curvature_nonneg x) (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg (Shell.envelope_nonneg _) (P.difference_nonneg _))
      (P.gradients_nonneg _)))

theorem exposure_curvature (ε : ℝ) (x : Vec) : P.curvature x ≤ P.exposure ε x :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg (Shell.envelope_nonneg _) (P.difference_nonneg _))
      (P.gradients_nonneg _)))

theorem exposure_angle (ε : ℝ) (x : Vec) : ε^2*P.gradients x ≤ P.exposure ε x :=
  le_add_of_nonneg_of_le (P.curvature_nonneg _)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (Shell.envelope_nonneg _) (P.difference_nonneg _))) (sq_nonneg _))

theorem exposure_metric (ε : ℝ) (x : Vec) :
    ε^2*(envelope (x 0/x 1)*P.difference x) ≤ P.exposure ε x :=
  le_add_of_nonneg_of_le (P.curvature_nonneg _)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (P.gradients_nonneg _)) (sq_nonneg _))

theorem exposure_basic (ε : ℝ) {x : Vec} (h : Annular x) :
    ε^2*P.weighted x ≤ P.exposure ε x :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show loss x ^ 2 ≤ envelope (x 0/x 1) from weak_sq h.band) (P.difference_nonneg x))
      (sq_nonneg ε)).trans (P.exposure_metric ε x)

theorem activated_le (ε : ℝ) (x : Vec) : P.exposure ε x ≤ P.activated ε x :=
  le_add_of_nonneg_right (add_nonneg (angular_nonneg ..) (normSq_nonneg _))

theorem activated_nonneg (ε : ℝ) (x : Vec) : 0 ≤ P.activated ε x :=
  (P.exposure_nonneg _ _).trans (P.activated_le _ _)

theorem price_cut (ε : ℝ) {x : Vec} (h : Annular x) :
    P.spend ε x ≤ P.exposure ε x + P.first x :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (weak_sq h.band) (P.difference_nonneg x))
    (P.gradients x)) (sq_nonneg ε)) (P.curvature x)) (P.first x)

theorem term_square (ε : ℝ) {x : Vec} (h : Annular x) :
    P.difference x * loss x * bound x ε ≤ P.exposure ε x := by
  have ht := P.exposure_basic ε h
  unfold weighted at ht
  unfold bound
  linarith only [ht]

theorem exposure_weak (ε : ℝ) {x : Vec} (h : Annular x) :
    P.exposure ε x ≤ loss x * P.exposure ε x :=
  le_mul_of_one_le_left (P.exposure_nonneg _ _) (loss_large h)

theorem activated_incoming (ε : ℝ) (x : Vec) :
    full P.incoming x ≤ P.activated ε x :=
  le_add_of_nonneg_left (P.exposure_nonneg _ _)

theorem Sample.exposure_cont {P : Face} {n : ℕ} {x : Vec} {ε : ℝ}
    (h : P.Sample n x ε) : ContinuousAt (P.exposure ε) x := by
  have he := (mag_reg (n:=0) (-(5/6)) h.left.chart.inside h.left.chart.off).continuousAt
  exact h.curvature_cont.add (continuousAt_const.mul ((he.mul h.gap_cont).add h.gradients_cont))

end Vacuum.Cap.Comparison.Face

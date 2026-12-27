module

public import Vacuum.Fixed.InverseLaplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse transport at orders zero and one
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change.Reverse
open Meridian

variable {m k : ℕ} {a : Axis k} {r : Relabel} {d e c f : ℝ → ℝ} {p w : Fields k} {A : ℝ}
variable (h : Reverse m a r d e c p w)
include h

theorem inverse_point (hf : Test f) (t) (ht : t ∈ heights) :
    inverseSlope r d f t * (R t*inverseSlope r d f t) =
      reciprocal d e c (r.F t)*(deriv f (r.F t)*(R (r.F t)*deriv f (r.F t))) := by
  have hw := h.regular.maps ht
  have he := h.factors.square _ hw
  have hr := h.factors.radius _ hw
  rw [h.inverse ht] at he hr
  rw [hr,← hf.identity]
  unfold inverseSlope slopeField reciprocal
  linear_combination 4*R (r.F t)*c (r.F t)*(D f (r.F t))^2*((d (r.F t))⁻¹)^2 * he

theorem gradient (hm : 4 ≤ m) (hf : Test f) :
    gradientMass (inverseSlope r d f) ≤ 36*gradientMass (deriv f) := by
  have hu := h.inverse_cont hm hf
  have hd := (smooth_deriv hf.smooth).continuous
  have hr : Continuous R := by unfold R; fun_prop
  have hn (t) (ht : t ∈ heights) : 0 ≤ deriv f t*(R t*deriv f t) := by
    rw [mul_left_comm,← sq]
    exact mul_nonneg (radius_nonneg ht) (sq_nonneg _)
  have hi := h.map.integral (f := fun t => deriv f t*(R t*deriv f t))
    (hd.mul (hr.mul hd)) hn (hu.fun_mul (radius_cont.fun_mul hu)) (fun t ht =>
      (h.inverse_point hf t ht).trans_le (mul_le_mul_of_nonneg_right
        (h.factors.reciprocal_bound _ (h.regular.maps ht)) (hn _ (h.regular.maps ht))))
  unfold gradientMass pair
  rw [mul_left_comm (36:ℝ)]
  exact mul_le_mul_of_nonneg_left hi area_pos.le

theorem zero : Controls 0 r.F 6 := by
  intro f A hf he
  have hc := hf.smooth.continuous.comp_continuousOn h.regular.cont
  have hi := h.height.even hf.even
  apply of_total hc hi (mul_nonneg (by norm_num) he.nonneg) (zero_sum hc hi)
  nlinarith only [h.map.l2 hf,total_le he (zero_sum he.cont he.invariant)]

theorem one (hm : 5 ≤ m) (hk : m ≤ k) : Controls 1 r.F 6 := by
  intro f A hf he
  have hu := h.inverse_laplace hm hk hf
  have hi := h.height.even hf.even
  apply of_total hu.val hi (mul_nonneg (by norm_num) he.nonneg) (one_sum hu hi)
  nlinarith only [h.map.l2 hf,h.gradient (by omega) hf,
    total_le he (one_sum (smooth_laplace hf.smooth).2 hf.even)]

end Vacuum.Fixed.Zonal.Change.Reverse

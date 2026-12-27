module

public import Vacuum.Fixed.RoundEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform pullback at orders zero and one
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change.Symbol
open Meridian

variable {m k : ℕ} {a : Axis k} {p w : Fields k} {b f : ℝ → ℝ} {A : ℝ}
variable (h : Symbol m a p w b)
include h

theorem gradient (hf : Test f) :
    gradientMass (fun t => along k (D f) a t*p a t) ≤ 36*gradientMass (deriv f) := by
  have hu := (hf.flux h.flux a).slope
  have hd := (smooth_deriv hf.smooth).continuous
  have hr : Continuous R := by unfold R; fun_prop
  have hi := h.integral (f := fun t => deriv f t*(R t*deriv f t))
    (hd.mul (hr.mul hd))
    (fun t ht => by
      rw [mul_left_comm,← sq]
      exact mul_nonneg (radius_nonneg ht) (sq_nonneg _))
    (hu.fun_mul (radius_cont.fun_mul hu))
  have hb (t) (ht : t ∈ heights) : along k (D f) a t*p a t *
      (R t * (along k (D f) a t*p a t)) ≤ 9 * (deriv f (a.F t)*(R (a.F t)*deriv f (a.F t))) := by
    have he : along k (D f) a t*p a t*(R t*(along k (D f) a t*p a t)) =
        b t*(deriv f (a.F t)*(R (a.F t)*deriv f (a.F t))) := by
      rw [← hf.identity]
      unfold along
      linear_combination (D f (a.F t))^2 * h.exact_sq t ht
    rw [he]
    apply mul_le_mul_of_nonneg_right (h.bound t ht)
    rw [mul_left_comm,← sq]
    exact mul_nonneg (radius_nonneg (a.maps ht)) (sq_nonneg _)
  unfold gradientMass pair
  rw [mul_left_comm (36:ℝ)]
  exact mul_le_mul_of_nonneg_left (hi hb) area_pos.le

theorem zero (hf : Test f) (he : Estimate 0 f A) : Estimate 0 (along k f a) (6*A) := by
  have hc := (hf.along_uniform _).cont a
  have hi := hf.along_even _ a
  apply of_total hc hi (mul_nonneg (by norm_num) he.nonneg) (zero_sum hc hi)
  nlinarith only [h.l2 hf,total_le he (zero_sum he.cont he.invariant)]

theorem one (hf : Test f) (he : Estimate 1 f A) : Estimate 1 (along k f a) (6*A) := by
  have hu := hf.flux h.flux a
  have hi := hf.along_even _ a
  apply of_total hu.val hi (mul_nonneg (by norm_num) he.nonneg) (one_sum hu hi)
  nlinarith only [h.l2 hf,h.gradient hf,
    total_le he (one_sum (smooth_laplace hf.smooth).2 hf.even)]

end Vacuum.Fixed.Zonal.Change.Symbol

module

public import Vacuum.Repair.Mollifier

/-!
# A quantitative Hölder approximation preserving the spare derivative margin
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Newton MeasureTheory

variable {m : ℕ} {a b α t C R : ℝ} {f : Scalar}

lemma translate_simple (hl : ∀ x y, |f x-f y| ≤ C*‖x-y‖)
    (hc : 0 ≤ C) (x z : Space) (hz : ‖z‖ ≤ t) : |f (x-z)-f x| ≤ C*t := by
  apply (hl _ _).trans
  simpa using mul_le_mul_of_nonneg_left hz hc

lemma translate_holder (hl : ∀ x y, |f x-f y| ≤ C*‖x-y‖)
    (hc : 0 ≤ C) (hα : 0 < α) (hα' : α < 1) (ht : 0 < t)
    (x y z : Space) (hz : ‖z‖ ≤ t) :
    |f (x-z)-f x - (f (y-z)-f y)| ≤ 2*C*t^(1-α)*‖x-y‖^α := by
  apply interpolate hα hα' (norm_nonneg _) ht.le (by positivity)
  · apply (abs_sub _ _).trans
    linarith [translate_simple hl hc x z hz, translate_simple hl hc y z hz]
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have hh := hl (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at hh
  linarith [hl x y]

lemma error_estimate (hf : Continuous f) (hl : ∀ x y, |f x-f y| ≤ C*‖x-y‖)
    (hc : 0 ≤ C) (hα : 0 < α) (ht : 0 < t) (ht' : t ≤ 1) (x : Space) :
    |mollify t f x - f x| ≤ massL1*(2*C)*t^(1-α) := by
  rw [mollify_error ht hf, mul_assoc massL1]
  apply mass_integral_bound ht
  intro z hz
  apply (translate_simple hl hc x z hz).trans
  have he : t ≤ t^(1-α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith : 1-α ≤ 1)
  exact mul_le_mul (by linarith) he ht.le (by positivity)

lemma error_holder (hf : Continuous f) (hl : ∀ x y, |f x-f y| ≤ C*‖x-y‖)
    (hc : 0 ≤ C) (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) (x y : Space) :
    |mollify t f x - f x - (mollify t f y - f y)| ≤
      massL1*(2*C)*t^(1-α)*‖x-y‖^α := by
  rw [mollify_error ht hf,mollify_error ht hf, ← integral_sub
    (mollify_error_integrable ht hf x) (mollify_error_integrable ht hf y),
    mul_assoc massL1,mul_assoc massL1]
  simp_rw [← mul_sub]
  apply mass_integral_bound ht
  exact translate_holder hl hc hα hα' ht x y

def rateCost (m : ℕ) (f : Scalar) (R b : ℝ) :=
  massL1*(2*(3*jetPeak f (m+1))) * compactCost m b R

theorem error_weighted (hf : ContDiff ℝ (m+1:ℕ) f) (hc : HasCompactSupport f)
    (he : ∀ x, R < ‖x‖ → f x = 0) (hR : 1 ≤ R)
    (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) (ht' : t ≤ 1) :
    Weighted m α b a (rateCost m f (a+R+1) b * t^(1-α)) (mollify t f-f) := by
  have hp := jetPeak_pos f (m+1)
  have hp' := massL1_nonneg
  have hr : 1 ≤ a+R+1 := by linarith
  have hf' : ContDiff ℝ m f := hf.of_le (by simp)
  unfold rateCost
  rw [mul_right_comm _ (compactCost m b _)]
  apply compact_weighted (f := mollify t f-f) ha hα hα' hb hr (by positivity)
    ((contDiff_infty.mp (mollify_smooth ht hf.continuous) m).sub hf')
  · intro x hx
    unfold radius at hx
    rw [Pi.sub_apply, mollify_exterior ht he _ (by linarith), he _ (by linarith), sub_zero]
  · intro w hw x
    rw [jet_error ht hf' hc w hw, Pi.sub_apply]
    exact error_estimate (jet_continuous hf' w hw) (jet_lipschitz hf hc w hw)
      (by positivity) hα ht ht' x
  intro w hw x y
  rw [jet_error ht hf' hc w hw, Pi.sub_apply,Pi.sub_apply]
  exact error_holder (jet_continuous hf' w hw) (jet_lipschitz hf hc w hw)
    (by positivity) hα hα' ht x y

end Vacuum.Repair

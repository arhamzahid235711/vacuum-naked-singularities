module

public import Vacuum.Repair.Pointwise

/-!
# Transforming pointwise derivative estimates under different spatial scales
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {x : Space} {f : Scalar} {b R s K Q : ℝ}

lemma compare_rpow {j J : ℝ} (hs : 0 < s) (hR : 0 < R) (hQ : 1 ≤ Q)
    (hle : R ≤ Q*s) (hj : 0 ≤ j) (hJ : j ≤ J) :
    s^(-j) ≤ Q^J * R^(-j) := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  rw [Real.rpow_neg hs.le, Real.rpow_neg hR.le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm (s^j)]
  exact (Real.rpow_le_rpow hR.le hle hj).trans (by
    rw [Real.mul_rpow hp.le hs.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hJ) (by positivity))

namespace Pointwise

lemma changeScale (hs : 0 < s) (hR : 0 < R) (hQ : 1 ≤ Q) (hle : R ≤ Q*s) (hb : 0 ≤ b)
    (h : Pointwise m b s K x f) : Pointwise m b R (K*Q^(b+(m:ℝ))) x f := by
  have hk := h.nonneg
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨by positivity,h.regular,fun w hw => (h.bound w hw).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (compare_rpow hs hR hQ hle (by positivity)
      (add_le_add_right (by exact_mod_cast hw) _)) hk

lemma atOne (h : Pointwise m 0 1 K x f) (w : Word) (hw : w.length ≤ m) :
    |jet w f x| ≤ K := by simpa using h.bound w hw

lemma undilate (hs : 0 < s)
    (h : Pointwise m 0 1 K (s⁻¹ • x) (dilate s (s^b) f)) : Pointwise m b s K x f := by
  have hp : 0 < s^b := by positivity
  have he : dilate s⁻¹ (s^b)⁻¹ (dilate s (s^b) f) = f := by
    rw [dilate_dilate, mul_inv_cancel₀ hs.ne', inv_mul_cancel₀ hp.ne']
    funext y
    simp [dilate]
  have hf : ContDiffAt ℝ m f x := he ▸ dilate_regular_at h.regular (s^b)⁻¹
  refine ⟨h.nonneg,hf,fun w hw => ?_⟩
  have hh := h.atOne w hw
  have hx : s • s⁻¹ • x = x := smul_inv_smul₀ hs.ne' x
  rw [jet_dilate_at (t := s) (x := s⁻¹ • x) (by rwa [hx]) (s^b) w hw,
    hx,abs_mul,abs_of_pos (by positivity : 0 < s^b * s^w.length)] at hh
  rw [Real.rpow_neg hs.le,Real.rpow_add hs,Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  exact hh

lemma of_scaled (hk : 0 ≤ K) (hf : ContDiffAt ℝ m f x)
    (h : ∀ w : Word, w.length ≤ m → |jet w f x| ≤ K) : Pointwise m 0 1 K x f :=
  ⟨hk,hf,fun w hw => by simpa using h w hw⟩

end Pointwise
end Vacuum.Repair

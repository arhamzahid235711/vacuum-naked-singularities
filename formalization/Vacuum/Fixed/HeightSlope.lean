module

public import Vacuum.Fixed.RegularFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative orientation on the open meridian

Continuity and the value at the north endpoint fix the sign of
F on the positive half. The argument at zero uses the derivative
of F itself and a two-sided limit of its difference quotient.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change

variable {m k : ℕ} {a : Axis k} {d e c : ℝ → ℝ}

theorem Axis.left_endpoint (h : a.F 1 = 1) : a.F (-1) = -1 := by
  rw [a.odd 1 (by norm_num),h,mul_one]

namespace Factors
variable (h : Factors m a d e c) (h₁ : a.F 1 = 1)
include h h₁

theorem positive {t : ℝ} (ht : t ∈ heights) (hp : 0 < t) : 0 < a.F t := by
  by_contra! hu
  have hc : ContinuousOn a.F (Icc t 1) :=
    a.cont.mono (Icc_subset_Icc_left ht.1)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.2 hc
    (show (0:ℝ) ∈ Icc (a.F t) (a.F 1) from ⟨hu,h₁.symm ▸ zero_le_one⟩)
  have hw : s ∈ heights := ⟨ht.1.trans hs.1,hs.2⟩
  have hs' := hp.trans_le hs.1
  have he' : 0 < e s := lt_of_lt_of_le (by norm_num) (h.equator.bounds s hw).1
  have ha : 0 < a.F s^2 := (h.square s hw).symm ▸ mul_pos (by positivity) he'
  rw [he] at ha
  norm_num at ha

theorem quotient {t : ℝ} (ht : t ∈ heights) (hn : t ≠ 0) :
    1/2 ≤ t⁻¹*a.F t ∧ t⁻¹*a.F t ≤ 2 := by
  have hp : 0 < t⁻¹*a.F t := by
    rcases lt_or_gt_of_ne hn with hn|hn
    · have hw : -t ∈ heights := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr ht)
      have hu := h.positive h₁ hw (by linarith)
      rw [a.odd _ (abs_le.mpr ht)] at hu
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hn) (by linarith)
    exact mul_pos (inv_pos.mpr hn) (h.positive h₁ ht hn)
  have he : (t⁻¹*a.F t)^2 = e t := by
    rw [mul_pow,h.square t ht]
    field_simp
  obtain ⟨hu,hv⟩ := h.equator.bounds t ht
  constructor <;> nlinarith

theorem lower_slope (t : ℝ) (ht : t ∈ strip) : 1/4 ≤ deriv a.F t := by
  by_cases hz : t = 0
  · subst t
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := 1/4))
      (a.regular 0 ht).hasDerivAt.tendsto_slope_zero
    have hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ heights :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hw,self_mem_nhdsWithin] with t hs hn
    rw [zero_add,a.zero,sub_zero,smul_eq_mul]
    exact le_trans (by norm_num) (h.quotient h₁ hs hn).1
  obtain ⟨hu,hv⟩ := h.quotient h₁ (Ioo_subset_Icc_self ht) hz
  have hp : 0 < t⁻¹*a.F t := lt_of_lt_of_le (by norm_num) hu
  apply le_of_mul_le_mul_left _ hp
  rw [mul_assoc _ _ (deriv a.F t),h.derivative t ht,inv_mul_cancel_left₀ hz]
  linarith only [hv,(h.slope.bounds _ (Ioo_subset_Icc_self ht)).1]

end Factors
end Vacuum.Fixed.Zonal.Change

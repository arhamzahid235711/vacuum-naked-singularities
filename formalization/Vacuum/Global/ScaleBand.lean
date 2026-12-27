module

public import Vacuum.Global.AffineBounds

/-!
# Running the two outgoing scale equations backwards (MS-R3)

In the central band the coordinate v is the parameter and χ = −u.
The monotone quantities χ²/v and vχ² avoid fractional powers. In the
outer band x is the parameter. All estimates are per ray and need no
choice of a common angular chart over the ray.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- A ray in 0 < χ/v ≤ 1/2. The derivative hypothesis is the
pointwise drift bound |v a/u| ≤ 1/2. -/
structure CentralRay (χ : ℝ → ℝ) (lo v : ℝ) : Prop where
  nonneg : 0 ≤ lo
  start : 0 < v
  inside : lo ≤ v
  drift : ∀ s ∈ Icc lo v, 0 < s →
    0 < χ s ∧ 2 * χ s ≤ s ∧ ∃ r, HasDerivAt χ r s ∧ |2 * s * r| ≤ χ s

namespace CentralRay
variable {χ : ℝ → ℝ} {lo v s : ℝ} (H : CentralRay χ lo v)
include H

theorem ratio (hs : s ∈ Icc lo v) (hp : 0 < s) :
    χ v ^ 2 / v ≤ χ s ^ 2 / s := by
  have hm : AntitoneOn (fun u => χ u ^ 2 / u) (Icc s v) := by
    apply antitone_of_slope (convex_Icc _ _)
    intro u hu
    have hu' := hp.trans_le hu.1
    obtain ⟨hχ,_,r,hr,hb⟩ := H.drift u ⟨hs.1.trans hu.1,hu.2⟩ hu'
    refine ⟨_,(hr.pow 2).fun_div (hasDerivAt_id' _) hu'.ne',?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hχ.le]
  exact hm (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2

theorem product (hs : s ∈ Icc lo v) (hp : 0 < s) :
    s * χ s ^ 2 ≤ v * χ v ^ 2 := by
  have hm : AntitoneOn (fun u => -(u * χ u ^ 2)) (Icc s v) := by
    apply antitone_of_slope (convex_Icc _ _)
    intro u hu
    obtain ⟨hχ,_,r,hr,hb⟩ := H.drift u ⟨hs.1.trans hu.1,hu.2⟩ (hp.trans_le hu.1)
    refine ⟨_,((hasDerivAt_id' _).mul (hr.pow 2)).neg,?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hχ.le]
  exact neg_le_neg_iff.mp (hm (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2)

/-- No trajectory can remain in this band all the way back to v = 0.
The lower estimate uses only the band cut-off and the upper drift. -/
theorem margin : 4 * (χ v ^ 2 / v) ≤ lo := by
  have hχ := (H.drift v (right_mem_Icc.mpr H.inside) H.start).1
  have hA := div_pos (sq_pos_of_pos hχ) H.start
  have hs₀ (s : ℝ) (hs : s ∈ Icc lo v) (hp : 0 < s) : 4 * (χ v ^ 2 / v) ≤ s := by
    obtain ⟨hc,hb,_⟩ := H.drift s hs hp
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * χ s by positivity) hb 2
    have hfrac : χ s ^ 2 / s ≤ s / 4 := by
      rw [div_le_iff₀ hp]
      linarith only [hsq]
    linarith only [(H.ratio hs hp).trans hfrac]
  rcases H.nonneg.eq_or_lt with he|hp
  · let s := min v (χ v ^ 2 / v)
    have hs : 0 < s := lt_min H.start hA
    have hs' : s ∈ Icc lo v := ⟨he ▸ hs.le,min_le_left _ _⟩
    have hle := min_le_right v (χ v ^ 2 / v)
    exact (False.elim (by unfold s at *; linarith only [hs₀ _ hs' hs,hle,hA]))
  exact hs₀ lo (left_mem_Icc.mpr H.inside) hp

theorem positive : 0 < lo := by
  have hχ := (H.drift v (right_mem_Icc.mpr H.inside) H.start).1
  exact lt_of_lt_of_le (mul_pos (by norm_num) (div_pos (sq_pos_of_pos hχ) H.start)) H.margin

/-- If positive-scale continuation stops at the transverse crossing,
the intersection scale obeys both quantitative bounds. -/
theorem crossing (h : 0 < lo → 2 * χ lo = lo) :
    0 < lo ∧ 4 * (χ v ^ 2 / v) ≤ lo ∧ lo ^ 3 ≤ 4 * v * χ v ^ 2 := by
  have hc : χ lo = lo / 2 := by linarith only [h H.positive]
  have hp := H.product (left_mem_Icc.mpr H.inside) H.positive
  rw [hc] at hp
  exact ⟨H.positive,H.margin,by linarith only [hp]⟩

end CentralRay

/-- Outer scale comparison with χ = −u in the fixed outer units.
The parameter length is bounded by one. -/
theorem outer_ray {χ : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hC : 0 ≤ C) (hd : ∀ s ∈ Icc a b, 0 < χ s ∧
      ∃ r, HasDerivAt χ r s ∧ |r| ≤ C * χ s) :
    χ a ≤ χ b * Real.exp C ∧ χ b ≤ χ a * Real.exp C := by
  have hm : AntitoneOn (fun u => -Real.log (χ u) - C*u) (Icc a b) := by
    apply antitone_of_slope (convex_Icc _ _)
    intro u hu
    obtain ⟨hχ,r,hr,hb⟩ := hd u hu
    refine ⟨_,(hr.log hχ.ne').neg.sub ((hasDerivAt_id' _).const_mul C),?_⟩
    rw [mul_one,sub_nonpos,← neg_div,div_le_iff₀ hχ]
    linarith only [(abs_le.mp hb).1]
  have hp : AntitoneOn (fun u => Real.log (χ u) - C*u) (Icc a b) := by
    apply antitone_of_slope (convex_Icc _ _)
    intro u hu
    obtain ⟨hχ,r,hr,hb⟩ := hd u hu
    refine ⟨_,(hr.log hχ.ne').sub ((hasDerivAt_id' _).const_mul C),?_⟩
    rw [mul_one,sub_nonpos,div_le_iff₀ hχ]
    exact (abs_le.mp hb).2
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have h₁ := (hd a ha).1
  have h₂ := (hd b hb).1
  rw [← Real.log_le_log_iff h₁ (mul_pos h₂ (Real.exp_pos _)),
      ← Real.log_le_log_iff h₂ (mul_pos h₁ (Real.exp_pos _)),
      Real.log_mul h₂.ne' (Real.exp_pos _).ne',Real.log_mul h₁.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  constructor <;> linarith only [hm ha hb hab,hp ha hb hab,mul_le_mul_of_nonneg_left hlen hC]

end Vacuum.Global

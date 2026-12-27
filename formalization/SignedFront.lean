import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory Topology

/-!
MS-6c–d and MS-R6. Only the scalar integration steps are formalized.
Exponent α may be σ, or 1 - p * (1 - σ) for the pth power of a density.
The scale-independent bound on that density is a hypothesis.
-/
namespace Vacuum.SignedFront
noncomputable section

private theorem one_side (g : ℝ → ℝ) (C α h : ℝ) (hα : 0 < α)
    (hh : 0 ≤ h) (hc : ContinuousOn g (Icc 0 h))
    (hb : ∀ r ∈ Ioo (0 : ℝ) h, g r ≤ C * r ^ (α - 1)) :
    (∫ r in (0 : ℝ)..h, g r) ≤ C * (h ^ α / α) := by
  have hp : -1 < α - 1 := by linarith
  have hint : IntervalIntegrable g volume 0 h :=
    (show ContinuousOn g (uIcc 0 h) by rwa [uIcc_of_le hh]).intervalIntegrable
  calc
    _ ≤ ∫ r in (0 : ℝ)..h, C * r ^ (α - 1) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hh hint
        ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul C) hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp)]
      simp [Real.zero_rpow hα.ne']

/-- No condition is put on the pointwise value at the front c. -/
theorem moving_strip (f : ℝ → ℝ) (C α c h : ℝ) (hα : 0 < α)
    (hh : 0 ≤ h) (hc : ContinuousOn f (Icc (c-h) (c+h)))
    (hb : ∀ x : ℝ, 0 < |x-c| → |x-c| < h → |f x| ≤ C * |x-c| ^ (α-1)) :
    (∫ x in (c-h)..(c+h), |f x|) ≤ 2 * C * (h ^ α / α) := by
  have left : (∫ x in (c-h)..c, |f x|) ≤ C * (h ^ α / α) := by
    have H : ContinuousOn (fun r => |f (c - r)|) (Icc 0 h) := by
      apply hc.abs.comp (continuous_const.sub continuous_id).continuousOn
      intro r hr
      simp only [mem_Icc] at hr
      change c - r ∈ Icc (c-h) (c+h)
      constructor <;> linarith
    have H' := one_side _ C α h hα hh H (by
      intro r hr
      have he : |(c - r) - c| = r := by
        rw [show c - r - c = -r by ring, abs_neg, abs_of_pos hr.1]
      simpa only [he] using hb (c-r) (by rw [he]; exact hr.1) (by rw [he]; exact hr.2))
    rw [intervalIntegral.integral_comp_sub_left (fun x => |f x|) c, sub_zero] at H'
    exact H'
  have right : (∫ x in c..(c+h), |f x|) ≤ C * (h ^ α / α) := by
    have H : ContinuousOn (fun r => |f (c + r)|) (Icc 0 h) := by
      apply hc.abs.comp (continuous_const.add continuous_id).continuousOn
      intro r hr
      simp only [mem_Icc] at hr
      change c + r ∈ Icc (c-h) (c+h)
      constructor <;> linarith
    have H' := one_side _ C α h hα hh H (by
      intro r hr
      have he : |(c + r) - c| = r := by rw [add_sub_cancel_left, abs_of_pos hr.1]
      simpa only [he] using hb (c+r) (by rw [he]; exact hr.1) (by rw [he]; exact hr.2))
    rw [intervalIntegral.integral_comp_add_left (fun x => |f x|) c, add_zero] at H'
    exact H'
  have hi : IntervalIntegrable (fun x => |f x|) volume (c-h) c :=
    (hc.abs.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have hj : IntervalIntegrable (fun x => |f x|) volume c (c+h) :=
    (hc.abs.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  linarith

/-- Centers can vary arbitrarily, for instance by selecting a different
direction on every member. No convergence of the centers is needed. -/
theorem no_concentration (f : ℕ → ℝ → ℝ) (c h : ℕ → ℝ) (C α : ℝ)
    (hα : 0 < α) (hh : ∀ n, 0 ≤ h n) (hto : Tendsto h atTop (𝓝 0))
    (hc : ∀ n, ContinuousOn (f n) (Icc (c n - h n) (c n + h n)))
    (hb : ∀ n (x : ℝ), 0 < |x - c n| → |x - c n| < h n →
      |f n x| ≤ C * |x - c n| ^ (α - 1)) :
    Tendsto (fun n => ∫ x in (c n - h n)..(c n + h n), |f n x|) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => 2 * C * ((h n) ^ α / α)) atTop (𝓝 0) := by
    have hp := hto.rpow_const (Or.inr hα.le)
    rw [Real.zero_rpow hα.ne'] at hp
    simpa only [zero_div, mul_zero] using (hp.div_const α).const_mul (2*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro n
    exact intervalIntegral.integral_nonneg (by linarith [hh n]) fun x _ => abs_nonneg _
  · exact fun n => moving_strip _ _ _ _ _ hα (hh n) (hc n) (hb n)

/-- MS-R6. At positive twist and 6 κ < 1 the exponent for the angular
L² norm integrated against the affine measure is integrable. The lower
bound for the *squared* density prevents its integrability. -/
theorem affine_threshold {κ R c : ℝ} (hk : 0 < κ) (hk' : 6 * κ < 1)
    (hR : 0 < R) (hc : 0 < c) (density : ℝ → ℝ)
    (lower : ∀ z ∈ Ioo 0 R, c * z ^ (-2 + 6 * κ) ≤ density z) :
    IntegrableOn (fun z : ℝ => z ^ (-1 + 2 * κ)) (Ioo 0 R) ∧
    ¬ IntegrableOn density (Ioo 0 R) := by
  constructor
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  intro hi
  have hp : IntegrableOn (fun z : ℝ => z ^ (-2 + 6 * κ)) (Ioo 0 R) := by
    apply (hi.const_mul c⁻¹).mono'
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz.1.le _)]
      exact (le_inv_mul_iff₀ hc).mpr (lower z hz)
  have bad := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hp
  linarith

#print axioms moving_strip
#print axioms no_concentration
#print axioms affine_threshold
end
end Vacuum.SignedFront

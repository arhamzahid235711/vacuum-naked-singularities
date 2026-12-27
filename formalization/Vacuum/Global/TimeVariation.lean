module

public import Vacuum.Global.Lorentz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time variation of absolutely continuous causal curves

These elementary estimates allow arbitrary local parametrizations.
In particular no differentiability at a corner, no strictly positive
lower bound on the parameter speed, and no prior existence of an
endpoint are needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Vacuum.Global

theorem deriv_le_in_chart {X : Type*} [MetricSpace X] {t B : ℝ} {v : R4}
    {γ : ℝ → X} {u : ℝ → R4} (a : X) (hd : HasDerivAt u v t)
    (hh : ∀ᶠ s in 𝓝 t, dist (γ s) (γ t) ≤ B*‖u s - u t‖) :
    deriv (fun s => dist (γ s) a) t ≤ B*‖v‖ := by
  let f : ℝ → ℝ := fun s => dist (γ s) a
  by_cases h : DifferentiableAt ℝ f t
  · apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply le_of_tendsto_of_tendsto h.hasDerivAt.tendsto_slope.norm
      (hd.tendsto_slope.norm.const_mul B)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    rw [slope_def_module,slope_def_module,norm_smul,norm_smul,mul_left_comm B]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact (abs_dist_sub_le _ _ a).trans hs
  change deriv f t ≤ _
  rw [deriv_zero_of_not_differentiableAt h]
  have hlim := hd.tendsto_slope.norm.const_mul B
  apply ge_of_tendsto hlim
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module,norm_smul,mul_left_comm B]
  exact mul_nonneg (norm_nonneg _) (dist_nonneg.trans hs)

/-- Integrate an almost-everywhere inequality without imposing a
positive lower bound on the derivative of the clock. -/
theorem ac_increment {a b B : ℝ} {f T : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (ht : AbsolutelyContinuousOnInterval T a b)
    (he : ∀ᵐ t, t ∈ Icc a b → deriv f t ≤ B * deriv T t) :
    f b - f a ≤ B * (T b - T a) := by
  have hle := intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv
    (ht.intervalIntegrable_deriv.const_mul B) ((ae_restrict_iff' measurableSet_Icc).mpr he)
  rw [hf.integral_deriv_eq_sub,intervalIntegral.integral_const_mul,ht.integral_deriv_eq_sub] at hle
  exact hle

theorem ac_decrease {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (he : ∀ᵐ t, t ∈ Icc a b → deriv f t ≤ 0) :
    f b ≤ f a := by
  have h := ac_increment (B := 0) hab hf hf (by simpa only [zero_mul] using he)
  simpa only [zero_mul,sub_nonpos] using h

theorem ac_distance {X : Type*} [MetricSpace X] {a b B : ℝ} {γ : ℝ → X}
    {T : ℝ → ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (ht : AbsolutelyContinuousOnInterval T a b)
    (he : ∀ᵐ t, t ∈ Icc a b →
      deriv (fun s => dist (γ s) (γ a)) t ≤ B * deriv T t) :
    dist (γ a) (γ b) ≤ B * (T b - T a) := by
  have hd : LipschitzWith 1 (fun x => dist x (γ a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using abs_dist_sub_le x y (γ a)
  have h := ac_increment hab (hd.comp_absolutelyContinuousOnInterval hγ) ht he
  simpa [Function.comp_apply,dist_comm] using h

end Vacuum.Global

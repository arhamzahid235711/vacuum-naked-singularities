module

public import Vacuum.Repair.Harmonic
public import Vacuum.Repair.Jets
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Regularized Newton kernel

Its Laplacian is smooth, compactly supported, and has mass one. The
normalization and sign come from the radial flux identity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

def normalization : ℝ := (4 * π)⁻¹

theorem normalization_pos : 0 < normalization := by unfold normalization; positivity

def profile (r : ℝ) : ℝ := -normalization * Real.smoothTransition (2 * r - 1) * r⁻¹

def fundamental : Scalar := radial profile
def source : Scalar := lap fundamental
def kernel : Scalar := fun x => -normalization * ‖x‖⁻¹

theorem profile_core {r : ℝ} (h : r ≤ 1 / 2) : profile r = 0 := by
  unfold profile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profile_outer {r : ℝ} (h : 1 ≤ r) : profile r = -normalization * r⁻¹ := by
  unfold profile
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem fundamental_outer {x : Space} (h : 1 ≤ ‖x‖) : fundamental x = kernel x :=
  profile_outer h

theorem fundamental_bound (x : Space) : |fundamental x| ≤ normalization * ‖x‖⁻¹ := by
  have hn := normalization_pos
  change |profile ‖x‖| ≤ _
  unfold profile
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
  gcongr
  exact mul_le_of_le_one_right hn.le (Real.smoothTransition.le_one _)

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)] with r hr
    exact profile_core hr.le
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hh : ContDiff ℝ ∞ (fun t : ℝ => 2*t-1) := by fun_prop
  exact (contDiffAt_const.mul ((hc.comp hh).contDiffAt)).mul
    (contDiffAt_id.inv hr)

theorem fundamental_smooth : ContDiff ℝ ∞ fundamental := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:Space) (by norm_num : (0:ℝ) < 1/2)] with y hy
    rw [mem_ball, dist_zero_right] at hy
    exact profile_core hy.le
  exact profile_smooth.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem source_smooth : ContDiff ℝ ∞ source := lap_smooth fundamental_smooth

lemma profile_two : ContDiff ℝ 2 profile := profile_smooth.of_le (by norm_cast)

theorem source_radial {x : Space} (hx : x ≠ 0) :
    source x = radialLaplacian profile ‖x‖ := lap_radial profile_two hx

theorem flux_outer {r : ℝ} (hr : 1 < r) : flux profile r = normalization := by
  have h : profile =ᶠ[𝓝 r] fun t => -normalization * t⁻¹ := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact profile_outer ht.le
  have hr0 : 0 < r := by linarith
  unfold flux
  rw [h.deriv_eq, ((hasDerivAt_inv hr0.ne').const_mul (-normalization)).deriv]
  field_simp

theorem flux_zero_deriv {r : ℝ} (hr : 1 < r) : deriv (flux profile) r = 0 := by
  have h : flux profile =ᶠ[𝓝 r] fun _ => normalization := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact flux_outer ht
  rw [h.deriv_eq]
  simp

theorem source_exterior (x : Space) (hx : 1 < ‖x‖) : source x = 0 := by
  have hn : 0 < ‖x‖ := by linarith
  rw [source_radial (norm_pos_iff.mp hn)]
  exact (mul_eq_zero.mp ((flux_deriv profile_two hn).symm.trans
    (flux_zero_deriv hx))).resolve_left (by positivity)

lemma compact_of_exterior {f : Scalar} {R : ℝ} (h : ∀ x : Space, R < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) R)
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact h x hx

theorem source_compact : HasCompactSupport source := compact_of_exterior source_exterior

theorem source_integrable : Integrable source :=
  source_smooth.continuous.integrable_of_hasCompactSupport source_compact

lemma flux_integral : (∫ r in Ioi (0:ℝ), deriv (flux profile) r) = normalization := by
  have hf := (flux_regular profile_two).differentiable one_ne_zero
  have hi : IntegrableOn (deriv (flux profile)) (Ioi (0:ℝ)) := by
    have hd := (flux_regular profile_two).continuous_deriv le_rfl
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
    exact IntegrableOn.union
      ((hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_zero.congr_fun (fun _ hr => (flux_zero_deriv hr).symm) measurableSet_Ioi)
  have hl : Tendsto (flux profile) atTop (𝓝 normalization) :=
    tendsto_const_nhds.congr' (show (fun _ => normalization) =ᶠ[atTop] flux profile from
      (eventually_gt_atTop 1).mono fun _ hr => (flux_outer hr).symm)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => (hf r).hasDerivAt) hi hl]
  simp [flux]

theorem source_mass : (∫ x, source x) = 1 := by
  have he : source =ᵐ[volume] radial (radialLaplacian profile) := by
    have hh : ∀ᵐ y : Space, y ≠ 0 := by simp [ae_iff]
    exact hh.mono fun _ hx => source_radial hx
  rw [integral_congr_ae he]
  unfold radial
  rw [polar, setIntegral_congr_fun measurableSet_Ioi
    (g := deriv (flux profile)) (fun _ hr => (flux_deriv profile_two hr).symm), flux_integral]
  unfold normalization
  field_simp

end Vacuum.Repair.Newton

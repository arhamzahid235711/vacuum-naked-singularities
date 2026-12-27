module

public import Vacuum.Repair.Convolution

/-!
# Identification of the inverse and both endpoint limits
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

variable {t : ℕ → ℝ} {f g : Scalar}

def potential (f : Scalar) : Scalar := conv kernel f

lemma kernel_locallyIntegrable : LocallyIntegrable kernel := by
  intro x
  have hr : 0 < ‖x‖ + 1 := by positivity
  refine ⟨ball (0:Space) (‖x‖+1), isOpen_ball.mem_nhds (by simp), ?_⟩
  have h := integrable_singular_ball (p := 1) (by norm_num) hr
  simp only [Real.rpow_neg_one] at h
  exact h.const_mul (-normalization)

lemma potential_integrable (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    Integrable (fun y => kernel y * f (x-y)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) kernel_locallyIntegrable hf x

theorem potential_sub (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hk : HasCompactSupport g) :
    potential (f-g) = potential f - potential g := by
  funext x
  simp only [potential, conv_apply, Pi.sub_apply, mul_sub]
  rw [integral_sub (potential_integrable hf hc x) (potential_integrable hg hk x)]

theorem potential_zero : potential 0 = 0 := by
  funext x
  simp [potential, conv_apply]

theorem kernel_abs (x : Space) : |kernel x| = normalization * ‖x‖⁻¹ := by
  unfold kernel
  rw [abs_mul, abs_neg, abs_of_pos normalization_pos, abs_of_nonneg (by positivity)]

theorem trunc_tends (hf : Continuous f) (hc : HasCompactSupport f) (x : Space)
    (ht : ∀ n, 0 < t n) (hg : ∀ y, Tendsto (fun n => trunc (t n) y) atTop (𝓝 (g y))) :
    Tendsto (fun n => conv (trunc (t n)) f x) atTop (𝓝 (conv g f x)) := by
  simp only [conv_apply]
  apply tendsto_integral_of_dominated_convergence (fun y => |kernel y * f (x-y)|)
  · intro n
    exact (conv_integrable' (trunc_smooth _).continuous hf hc x).1
  · exact (potential_integrable hf hc x).abs
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, kernel_abs]
    exact mul_le_mul_of_nonneg_right (trunc_bound (ht n) y) (abs_nonneg _)
  · filter_upwards with y
    exact (hg y).mul_const _

lemma trunc_origin (r : ℝ) : trunc r 0 = 0 := by
  simp [trunc, dilate, fundamental, radial, profile_core (r := 0) (by norm_num)]

lemma kernel_origin : kernel 0 = 0 := by simp [kernel]

theorem trunc_small (hf : Continuous f) (hc : HasCompactSupport f) (x : Space)
    (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => conv (trunc (t n)) f x) atTop (𝓝 (potential f x)) := by
  apply trunc_tends hf hc x ht
  intro y
  by_cases hy : y = 0
  · simp [hy, trunc_origin, kernel_origin]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl.eventually (gt_mem_nhds (norm_pos_iff.mpr hy))] with n hn
  exact (trunc_outer (ht n) hn.le).symm

theorem trunc_large (hf : Continuous f) (hc : HasCompactSupport f) (x : Space)
    (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop atTop) :
    Tendsto (fun n => conv (trunc (t n)) f x) atTop (𝓝 0) := by
  have he : conv 0 f x = 0 := by simp [conv_apply]
  rw [← he]
  apply trunc_tends hf hc x ht
  intro y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (2 * ‖y‖))] with n hn
  have hm : ‖(t n)⁻¹ • y‖ ≤ 1/2 := by
    rw [inverse_norm (ht n), div_le_div_iff₀ (ht n) (by norm_num : (0:ℝ) < 2)]
    linarith
  simp [trunc, dilate, fundamental, radial, profile_core hm]

lemma mass_rescaled {r : ℝ} (hr : 0 < r) (f : Scalar) (x : Space) :
    conv (mass r) f x = ∫ y, source y * f (x - r • y) := by
  have hh := dilate_integral hr (r⁻¹^3) (fun y => source y * f (x - r • y))
  rw [conv_apply]
  simpa [dilate, mass, smul_inv_smul₀ hr.ne', ← mul_assoc, inv_pow, hr.ne'] using hh

theorem mass_small (hf : Continuous f) (hc : HasCompactSupport f) (x : Space)
    (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => conv (mass (t n)) f x) atTop (𝓝 (f x)) := by
  have he : (∫ y, source y * f x) = f x := by rw [integral_mul_const, source_mass, one_mul]
  simp_rw [fun n => mass_rescaled (ht n)]
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun y => |source y| * peak f)
  · intro n
    have h : Continuous (fun y => source y * f (x - t n • y)) :=
      source_smooth.continuous.mul (hf.comp (continuous_const.sub (continuous_const_smul _)))
    exact h.aestronglyMeasurable
  · exact source_integrable.abs.mul_const _
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (peak_bound hf hc _) (abs_nonneg _)
  · filter_upwards with y
    have h : Tendsto (fun n => x - t n • y) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds (x := x) |>.sub (hl.smul_const y)
    exact (hf.continuousAt.tendsto.comp h).const_mul _

theorem mass_large (hf : Continuous f) (hc : HasCompactSupport f) (x : Space)
    (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop atTop) :
    Tendsto (fun n => conv (mass (t n)) f x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => peak source * ((t n)⁻¹)^3 * ∫ y, |f y|) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp hl).pow 3).const_mul
      (peak source)).mul_const (∫ y, |f y|)
  apply squeeze_zero_norm (fun n => ?_) h
  rw [conv_swap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hf.integrable_of_hasCompactSupport hc).abs.const_mul _) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (mass_bound (ht n) _) (abs_nonneg _)

end Vacuum.Repair.Newton

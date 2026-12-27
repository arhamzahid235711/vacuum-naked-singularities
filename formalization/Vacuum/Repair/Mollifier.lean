module

public import Vacuum.Repair.Defect

/-!
# Compactly supported mollifiers from the regularized Newton source
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Newton

def mollify (t : ℝ) (f : Scalar) := conv (mass t) f

def massL1 := ∫ x, |source x|

lemma massL1_nonneg : 0 ≤ massL1 := integral_nonneg (fun _ => abs_nonneg _)

variable {m : ℕ} {t R : ℝ} {f g : Scalar}

lemma mass_integrable (ht : 0 < t) : Integrable (mass t) :=
  (mass_smooth t).continuous.integrable_of_hasCompactSupport (mass_compact ht)

lemma mass_norm (ht : 0 < t) : (∫ x, |mass t x|) = massL1 := by
  have he : (fun x => |mass t x|) = dilate t⁻¹ (t⁻¹^3) (fun x => |source x|) := by
    funext x
    simp only [mass,dilate,abs_mul,abs_of_pos (by positivity : 0 < t⁻¹^3)]
  rw [he,dilate_integral ht]
  unfold massL1
  field_simp

lemma mollify_zero (t : ℝ) : mollify t 0 = 0 := by
  funext x
  simp [mollify, conv_apply]

lemma mollify_exterior (ht : 0 < t) (he : ∀ x, R < ‖x‖ → f x = 0)
    (x : Space) (hx : R+t < ‖x‖) : mollify t f x = 0 := by
  have hh : (fun y => mass t y * f (x-y)) = 0 := by
    funext y
    by_cases hy : t < ‖y‖
    · rw [mass_exterior ht y hy,zero_mul]
      rfl
    have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    rw [he _ (by linarith),mul_zero]
    rfl
  rw [mollify,conv_apply,hh]
  exact integral_zero _ _

lemma mollify_compact (ht : 0 < t) (hc : HasCompactSupport f) :
    HasCompactSupport (mollify t f) := by
  obtain ⟨R,_,he⟩ := compact_radius hc
  exact compact_of_exterior (mollify_exterior ht he)

lemma mollify_smooth (ht : 0 < t) (hf : Continuous f) : ContDiff ℝ ∞ (mollify t f) :=
  conv_smooth (mass_smooth t) (mass_compact ht) hf

lemma jet_error (ht : 0 < t) (hf : ContDiff ℝ m f) (hc : HasCompactSupport f)
    (w : Word) (hw : w.length ≤ m) :
    jet w (mollify t f-f) = mollify t (jet w f) - jet w f := by
  rw [jet_sub (contDiff_infty.mp (mollify_smooth ht hf.continuous) m) hf w hw]
  exact congrArg (· - jet w f) (jet_conv_right (mass_smooth t).continuous hf hc w hw)

lemma mollify_error (ht : 0 < t) (hf : Continuous f) (x : Space) :
    mollify t f x - f x = ∫ y, mass t y * (f (x-y)-f x) := by
  rw [show (∫ y, mass t y * (f (x-y)-f x)) = conv (mass t) (f-fun _ => f x) x from rfl,
    conv_sub_right (mass_smooth t).continuous (mass_compact ht) hf continuous_const,conv_const,
    Pi.sub_apply,mass_one ht,one_mul]
  rfl

lemma mollify_error_integrable (ht : 0 < t) (hf : Continuous f) (x : Space) :
    Integrable (fun y => mass t y * (f (x-y)-f x)) :=
  conv_integrable (mass_smooth t).continuous (mass_compact ht)
    (hf.sub (continuous_const (y := f x))) x

lemma mass_integral_bound {C : ℝ} (ht : 0 < t)
    (h : ∀ z, ‖z‖ ≤ t → |g z| ≤ C) : |∫ z, mass t z * g z| ≤ massL1 * C := by
  rw [← mass_norm ht, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((mass_integrable ht).abs.mul_const C)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hz : t < ‖z‖
  · simp [mass_exterior ht _ hz]
  exact mul_le_mul_of_nonneg_left (h z (le_of_not_gt hz)) (abs_nonneg _)

end Vacuum.Repair

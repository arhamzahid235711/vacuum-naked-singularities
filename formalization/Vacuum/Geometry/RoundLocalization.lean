module

public import Vacuum.Geometry.RoundAtlasGain
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Quantitative localization. We use two closed coordinate squares
and prove the area Jacobian of the actual transition. Hence the
right side of the global angular estimates can be measured on
bounded tiles. The estimate in the reverse direction has cost 9/4.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex Set MeasureTheory Filter

variable {f g : Section} {m : ℕ} {z : Point}

theorem weight_invert (h : z ∈ punctured) :
    weight (invert z) = weight z / radialSq z := by
  have he (p : Point) : weight p = (1 + radialSq p) / 2 := by
    unfold weight radialSq
    ring
  rw [he,he,radialSq_invert h]
  field_simp [(show 0 < radialSq z from h).ne']
  ring

theorem scale_invert (h : z ∈ punctured) :
    scale (invert z) = radialSq z * scale z := by
  rw [scale,weight_invert h,inv_div,div_eq_mul_inv]
  rfl

theorem invert_det (h : z ∈ punctured) :
    (fderiv ℝ invert z).det = (radialSq z ^ 2)⁻¹ := by
  have hp := (show 0 < radialSq z from h).ne'
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  change D (dir 0) invert z 0 * D (dir 1) invert z 1 -
      D (dir 1) invert z 0 * D (dir 0) invert z 1 = _
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hp),sq,mul_sub,mul_mul_mul_comm,mul_mul_mul_comm (radialSq z)
    (radialSq z)]
  simp only [d_invert _ h,d_radialSq]
  simp [dir,invert]
  field_simp
  unfold radialSq
  ring

theorem overlap.change (h : overlap m f g) (hz : z ∈ punctured) :
    |(fderiv ℝ invert z).det| • density g (invert z) = density f z := by
  have hp := (show 0 < radialSq z from hz).ne'
  rw [invert_det hz,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),smul_eq_mul,
    density,density,scale_invert hz,h _ hz,normSq_eq_norm_sq,norm_mul,
    norm_pow,norm_unit hz,one_pow,one_mul,normSq_eq_norm_sq]
  field_simp

theorem disk_measurable : MeasurableSet disk := measurableSet_Icc

theorem invert_disk_compl (h : z ∈ diskᶜ) : z ∈ punctured ∧ invert z ∈ disk :=
  (cover z).resolve_left h

theorem overlap.tail (h : overlap m f g) :
    (∫ z in diskᶜ, density f z) = ∫ z in invert '' diskᶜ, density g z := by
  have hd : ∀ z ∈ diskᶜ, HasFDerivWithinAt invert (fderiv ℝ invert z) diskᶜ z := fun _ hz =>
    ((invert_reg (invert_disk_compl hz).1 1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn invert diskᶜ := by
    intro a ha b hb hab
    simpa only [invert_involutive (invert_disk_compl ha).1,
      invert_involutive (invert_disk_compl hb).1] using congrArg invert hab
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume disk_measurable.compl hd hi]
  exact setIntegral_congr_fun disk_measurable.compl fun _ hz => (h.change (invert_disk_compl hz).1).symm

def patch (f : Section) := ∫ z in disk, ‖f z‖ ^ 2

theorem patch_nonneg (f : Section) : 0 ≤ patch f :=
  setIntegral_nonneg disk_measurable fun _ _ => sq_nonneg _

theorem disk_scale (h : z ∈ disk) : 2/3 ≤ scale z ∧ scale z ≤ 2 := by
  have ha (i : Fin 2) : z i ^ 2 ≤ 1 := by
    have hi : |z i| ≤ 1 := abs_le.mpr ⟨h.1 i,h.2 i⟩
    nlinarith [sq_abs (z i),abs_nonneg (z i)]
  rw [scale,← one_div]
  rw [le_div_iff₀ (weight_pos _),div_le_iff₀ (weight_pos _)]
  unfold weight
  constructor
  · linarith [ha 0,ha 1]
  · linarith [sq_nonneg (z 0),sq_nonneg (z 1)]

theorem finite.patch_le (hf : finite f) : patch f ≤ 9/4 * mass f := by
  have hi : IntegrableOn (fun z => ‖f z‖ ^ 2) disk volume := (hf.1.norm.pow 2).integrableOn_Icc
  have he : ∫ z in disk, density f z ≤ mass f :=
    setIntegral_le_integral hf.2 (Eventually.of_forall (density_nonneg f))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 9/4))
  rw [patch,← integral_const_mul]
  apply setIntegral_mono_on hi (hf.2.integrableOn.const_mul _) disk_measurable
  intro z hz
  rw [density,normSq_eq_norm_sq,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [(disk_scale hz).1])

theorem compact_mass (hf : Continuous f) :
    (∫ z in disk, density f z) ≤ 4 * patch f := by
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun z =>
    (scale_reg z 1).continuousAt
  have hi : IntegrableOn (density f) disk volume :=
    ((hs.pow 2).mul (continuous_normSq.comp hf)).integrableOn_Icc
  have hj : IntegrableOn (fun z => ‖f z‖ ^ 2) disk volume := (hf.norm.pow 2).integrableOn_Icc
  rw [patch,← integral_const_mul]
  apply setIntegral_mono_on hi (hj.const_mul _) disk_measurable
  intro z hz
  rw [density,normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(disk_scale hz).1,(disk_scale hz).2]) (sq_nonneg _)

theorem overlap.localize (h : overlap m f g) (hf : finite f) (hg : Continuous g) :
    mass f ≤ 4 * patch f + 4 * patch g := by
  rw [mass,← integral_add_compl disk_measurable hf.2,h.tail]
  refine add_le_add (compact_mass hf.1) (le_trans ?_ (compact_mass hg))
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun z =>
    (scale_reg z 1).continuousAt
  have hi : IntegrableOn (density g) disk volume :=
    ((hs.pow 2).mul (continuous_normSq.comp hg)).integrableOn_Icc
  apply setIntegral_mono_set hi (Eventually.of_forall (density_nonneg g))
  exact Eventually.of_forall fun _ ⟨_,hz,he⟩ => he ▸ (invert_disk_compl hz).2

end Vacuum.Geometry.Spin.Spherical.Round

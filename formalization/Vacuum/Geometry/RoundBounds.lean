module

public import Vacuum.Geometry.RoundHodgeLocal
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The actual angular surface measure is scale² times Lebesgue measure.
A qualitative bound on the field and its orthonormal first derivatives
gives all the integrability and decay needed in the global calculation.
That bound does not occur in the final coercivity constant.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Complex Filter

structure Bounded (m : ℝ) (f : Section) (B : ℝ) : Prop where
  regular : ∀ z, ContDiffAt ℝ 2 f z
  value : ∀ z, ‖f z‖ ≤ B
  derivative : ∀ i z, ‖cov m i f z‖ ≤ B * scale z

variable {f : Section} {m B : ℝ}

theorem norm_sq_le (z : Point) : ‖z‖^2 ≤ z 0 ^ 2 + z 1 ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),Real.norm_eq_abs,sq_abs]
  fin_cases i <;> simp <;> positivity

theorem area_finite : Integrable (fun z => scale z ^ 2) volume := by
  have hh := integrable_rpow_neg_one_add_norm_sq (E:=Point) (μ:=volume) (r:=4)
    (by norm_num)
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun _ =>
    (scale_reg _ 0).continuousAt
  apply (hh.const_mul 4).mono' (hs.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  change ‖scale z ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),show (-4:ℝ)/2 = -2 by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_two]
  have ht : 1 + ‖z‖^2 ≤ 2 * weight z := by
    unfold weight
    linarith only [norm_sq_le z]
  have hp := weight_pos z
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  unfold scale
  field_simp
  linarith only [hu]

theorem density_finite (hf : Continuous f) (hh : ∀ z, ‖f z‖ ≤ B) :
    Integrable (density f) volume := by
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun _ =>
    (scale_reg _ 0).continuousAt
  apply (area_finite.mul_const (B^2)).mono'
    ((hs.pow 2).mul (continuous_normSq.comp hf)).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  change ‖scale z ^ 2 * normSq (f z)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _))]
  rw [normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh z) 2) (sq_nonneg _)

namespace Bounded

variable (h : Bounded m f B)
include h

theorem nonneg : 0 ≤ B := (norm_nonneg _).trans (h.value 0)

theorem continuous : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => (h.regular z).continuousAt

theorem cov_cont (i : Fin 2) : Continuous (cov m i f) :=
  continuous_iff_continuousAt.mpr fun z => (cov_diff _ _ (h.regular z)).continuousAt

theorem lower_cont : Continuous (lower m f) := by
  have hh : Continuous weight := continuous_iff_continuousAt.mpr fun z =>
    (weight_reg z 0).continuousAt
  exact (continuous_ofReal.comp hh).mul
    ((h.cov_cont 0).sub (continuous_const.mul (h.cov_cont 1)))

theorem lower_norm (z : Point) : ‖lower m f z‖ ≤ 2*B := by
  rw [lower,norm_mul,norm_real,Real.norm_of_nonneg (weight_pos _).le]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (weight_pos z).le).trans
  rw [norm_mul,norm_I,one_mul]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (h.derivative 0 z) (h.derivative 1 z)) (weight_pos z).le).trans_eq
  rw [← two_mul,← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_left_comm (weight z),
    weight_scale,mul_one]

theorem integrable : Integrable (density f) volume := density_finite h.continuous h.value

theorem lower_integrable : Integrable (density (lower m f)) volume :=
  density_finite h.lower_cont h.lower_norm

theorem cov_integrable (i : Fin 2) : Integrable (fun z => normSq (cov m i f z)) volume := by
  apply (area_finite.const_mul (B^2)).mono'
    (continuous_normSq.comp (h.cov_cont i)).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  change ‖normSq (cov m i f z)‖ ≤ _
  rw [Real.norm_of_nonneg (normSq_nonneg _),normSq_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.derivative _ _) 2

theorem gradient_integrable : Integrable (gradient m f) volume :=
  (h.cov_integrable 0).add (h.cov_integrable 1)

theorem flux_bound (i : Fin 2) (z : Point) : |potential m i f z| ≤ B^2 * scale z := by
  apply (abs_im_le_norm _).trans
  rw [pairing,norm_mul,norm_conj,sq,mul_assoc]
  exact mul_le_mul (h.value _) (h.derivative i _) (norm_nonneg _) h.nonneg

theorem current_bound (i : Fin 2) (z : Point) : |current m f z i| ≤ B^2 * scale z := by
  fin_cases i
  · exact h.flux_bound 1 z
  · change |-potential m 0 f z| ≤ _
    rw [abs_neg]
    exact h.flux_bound 0 z

end Bounded
end Vacuum.Geometry.Spin.Spherical.Round

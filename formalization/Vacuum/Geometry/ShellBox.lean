module

public import Vacuum.Geometry.ProjectedCorrection
public import Vacuum.Geometry.ShellFront
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The most singular nonlinear source |s|^(−5/6) is integrable on every
bounded angular box times the normalized annulus, uniformly as the
front is approached. A volume bound suffices on arbitrary subregions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex Set Real MeasureTheory Filter

def envelopeField (x : Vec) := envelope (x 0)

theorem envelope_le (δ u v : ℝ) (hv : 1 ≤ v) :
    sourceBound δ v (u/v) ≤ δ^4 * envelope u := by
  have hp : 0 < v := by linarith
  have hd : v^(5/6:ℝ) ≤ v^4 := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hv (by norm_num)
  have he : envelope (u/v) = envelope u * v^(5/6:ℝ) := by
    unfold envelope
    rw [abs_div,abs_of_pos hp,Real.div_rpow (abs_nonneg u) hp.le,Real.rpow_neg hp.le,div_inv_eq_mul]
  rw [sourceBound,he,amplitude]
  calc
    _ = (δ^4 * envelope u) * (v^(5/6:ℝ)/v^4) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by positivity) (envelope_nonneg u))
      ((div_le_one (by positivity : 0 < v^4)).mpr hd)

theorem envelope_box {a b : Vec} (hab : a ≤ b) :
    IntegrableOn envelopeField (Icc a b) volume := by
  let f : Fin 4 → ℝ → ℝ := fun i => if i=0 then envelope else fun _ => 1
  let μ : Fin 4 → Measure ℝ := fun i => volume.restrict (Icc (a i) (b i))
  have hf (i : Fin 4) : Integrable (f i) (μ i) := by
    by_cases hi : i=0
    · rw [show f i = envelope by simp [f,hi]]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hab i)).mp
        (abs_rpow_integrable (by norm_num : (-1:ℝ)< -(5/6)) _ _)
    · simp only [f,ite_eq_right hi]
      exact (continuous_const (y:=(1:ℝ))).integrableOn_Icc
  have he : envelopeField = (fun x : Vec => ∏ i, f i (x i)) := by
    funext x
    simp [Fin.prod_univ_four,f,envelopeField]
  unfold IntegrableOn
  rw [he,volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hf

variable {a b : Vec} {D : ℝ} {ν : Measure Vec}

/-- The upper density bound on a normalized shell patch. ν may be
the physical volume restricted to any one of its subregions. -/
structure InBox (ν : Measure Vec) (a b : Vec) (D : ℝ) : Prop where
  ordered : a ≤ b
  positive : 0 ≤ D
  bound : ν ≤ ENNReal.ofReal D • volume.restrict (Icc a b)

namespace InBox

variable (h : InBox ν a b D)
include h

theorem integrable_envelope : Integrable envelopeField ν :=
  ((envelope_box h.ordered).smul_measure ENNReal.ofReal_ne_top).mono_measure h.bound

theorem uniform_envelope :
    ∫ x, envelopeField x ∂ν ≤ D * ∫ x in Icc a b, envelopeField x := by
  apply (integral_mono_measure h.bound (Eventually.of_forall (fun x => envelope_nonneg (x 0)))
    ((envelope_box h.ordered).smul_measure ENNReal.ofReal_ne_top)).trans_eq
  rw [integral_smul_measure,ENNReal.toReal_ofReal h.positive,smul_eq_mul]
  rfl

theorem ae_not_front : ∀ᵐ x ∂ν, x 0 ≠ 0 := by
  have he : ∀ᵐ x : Vec, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  apply (ae_mono h.bound)
  change ∀ᵐ x ∂(ENNReal.ofReal D • volume.restrict (Icc a b)), x 0 ≠ 0
  rw [ae_iff,smul_apply,(ae_iff.mp (ae_restrict_of_ae he : ∀ᵐ x ∂volume.restrict
    (Icc a b), x 0 ≠ 0))]
  simp

end InBox
end Vacuum.Geometry.Spin.Shell

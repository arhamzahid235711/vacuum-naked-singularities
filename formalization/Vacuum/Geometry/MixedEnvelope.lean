module

public import Vacuum.Geometry.MixedNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Paying the low singular terms on the physical annulus by a single
integrable radial envelope, including both sides of the front. No
regularization scale enters the envelope or the resulting constant.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Real MeasureTheory Filter Shell Set

def kernel (u : ℝ) := (Icc (-1:ℝ) 1).indicator envelope u

def kernelMass : ℝ := ∫ u, kernel u

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u :=
  indicator_nonneg (fun v _ => envelope_nonneg v) _

theorem kernel_finite : Integrable kernel volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (abs_rpow_integrable (by norm_num : (-1:ℝ)< -(5/6)) _ _)

theorem kernel_measurable : Measurable kernel := by
  exact (continuous_abs.measurable.pow_const (-(5/6):ℝ)).indicator measurableSet_Icc

theorem kernelMass_nonneg : 0 ≤ kernelMass := integral_nonneg kernel_nonneg

theorem Annular.kernel_le {x : Vec} (h : Annular x) :
    mag (-(5/6)) x ≤ 2*kernel (x 0) := by
  have hv := h.inside.2
  have hs := h.band.upper
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv] at hs
  have hi : x 0 ∈ Icc (-1:ℝ) 1 := abs_le.mp (by linarith [h.scale.2])
  have hh : (x 1)^(5/6:ℝ) ≤ 2 := by
    apply le_trans _ h.scale.2
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h.scale.1
      (by norm_num : (5/6:ℝ) ≤ 1)
  rw [kernel,indicator_of_mem hi]
  have he : mag (-(5/6)) x = envelope (x 0) * (x 1)^(5/6:ℝ) := by
    unfold envelope mag
    rw [abs_div,abs_of_pos hv,Real.div_rpow (abs_nonneg _) hv.le,Real.rpow_neg hv.le,div_inv_eq_mul]
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (envelope_nonneg _)

def enlarged (F : ℝ → ℝ → ℝ) (ε : ℝ) (v u : ℝ) := F v u + 4*ε^2 * kernel u

theorem MixedLow.enlarge {F : ℝ → ℝ → ℝ} {ε : ℝ} (hf : MixedLow F (ε^2)) :
    MixedLow (enlarged F ε) ((1+4*kernelMass)*ε^2) := by
  refine ⟨hf.measurable.add (measurable_const.mul (kernel_measurable.comp measurable_snd)),
    fun v u => add_nonneg (hf.nonneg _ _) (mul_nonneg (by positivity) (kernel_nonneg _)),
    mul_nonneg (by linarith [kernelMass_nonneg]) (sq_nonneg _),?_⟩
  filter_upwards [hf.slices] with v hv
  have ht := kernel_finite.const_mul (4*ε^2)
  refine ⟨hv.1.add ht,?_⟩
  unfold enlarged
  rw [integral_add hv.1 ht,integral_const_mul]
  unfold kernelMass
  linarith only [hv.2]

end Vacuum.Geometry.Spin.Spherical.Calc

module

public import Vacuum.Geometry.UniformDensity
import Mathlib.Tactic.Linarith

/-!
Uniform upper and lower conversion between physical integrals,
coordinate integrals and restricted angular pieces. Only almost
everywhere inequalities on the two open signs are required.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell

variable {M : Lorentz} {S : Set Vec} {F : Vec → ℝ} {A : ℝ}

theorem density_bound (h : ∀ᵐ x ∂volume.restrict S, M.volumeDensity x ≤ 256) :
    M.volumeOn S ≤ ENNReal.ofReal 256 • volume.restrict S := by
  rw [Lorentz.volumeOn,← withDensity_const]
  exact withDensity_mono (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem annular_bound (h : ∀ᵐ x ∂volume.restrict S, M.volumeDensity x ≤ 256) :
    M.volumeOn S ≤ ENNReal.ofReal 256 • volume := by
  apply (density_bound h).trans
  rw [Measure.le_iff]
  intro U _
  simp only [smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self U) _

theorem annular_integral (hc : IsCompact S) (hd : S ⊆ M.domain)
    (hv : ∀ᵐ x ∂volume.restrict S, M.volumeDensity x ≤ 256)
    (hf : IntegrableOn F S) (hn : 0 ≤ᵐ[volume.restrict S] F)
    (he : (∫ x in S, F x) ≤ A) :
    Integrable F (M.volumeOn S) ∧ (∫ x, F x ∂M.volumeOn S) ≤ 256*A := by
  have hi := ((show Integrable F (volume.restrict S) from hf).smul_measure
    (c:=ENNReal.ofReal 256) ENNReal.ofReal_ne_top).mono_measure (density_bound hv)
  refine ⟨hi,?_⟩
  rw [M.physical_integral hc.measurableSet hd]
  have hh := (M.physical_integrable hc.measurableSet hd).mp hi
  apply (integral_mono_ae hh (hf.const_mul 256) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  exact (hv.and hn).mono fun _ hx => mul_le_mul_of_nonneg_right hx.1 hx.2

theorem coordinate_integral (hc : IsCompact S) (hd : S ⊆ M.domain)
    (hv : ∀ᵐ x ∂volume.restrict S, 1/64 ≤ M.volumeDensity x)
    (hf : IntegrableOn F S) (hn : 0 ≤ᵐ[volume.restrict S] F) :
    (∫ x in S, F x) ≤ 64 * (∫ x, F x ∂M.volumeOn S) := by
  rw [M.physical_integral hc.measurableSet hd]
  have hi := hf.continuousOn_mul (M.volumeContinuous hd) hc
  rw [← integral_const_mul]
  apply integral_mono_ae hf (hi.const_mul 64)
  filter_upwards [hv,hn] with x hx hu
  change F x ≤ 64 * (M.volumeDensity x * F x)
  linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ F x from hu)]

theorem MixedLow.mono {F : ℝ → ℝ → ℝ} {B : ℝ} (h : MixedLow F A) (hle : A ≤ B) :
    MixedLow F B :=
  ⟨h.measurable,h.nonneg,h.bound.trans hle,h.slices.mono fun _ hv => ⟨hv.1,hv.2.trans hle⟩⟩

end Vacuum.Geometry.Spin.Spherical.Calc

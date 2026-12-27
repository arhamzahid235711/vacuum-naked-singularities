module

public import Vacuum.Geometry.VolumeDivergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Lorentz volume on measured subregions of the chart. The definition uses
the nonnegative density and does not require regularity of the metric
away from its domain.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Set Filter MeasureTheory

variable (M : Lorentz) {S : Set Vec} {f : Vec → ℝ}

def volumeOn (S : Set Vec) : Measure Vec :=
  (volume.restrict S).withDensity fun x => ENNReal.ofReal (M.volumeDensity x)

theorem volumeContinuous (h : S ⊆ M.domain) : ContinuousOn M.volumeDensity S :=
  fun _ hx => (M.volume_diff (h hx)).continuousAt.continuousWithinAt

theorem volumeMeasurable (hs : MeasurableSet S) (h : S ⊆ M.domain) :
    AEMeasurable (fun x => ENNReal.ofReal (M.volumeDensity x)) (volume.restrict S) :=
  ((M.volumeContinuous h).aemeasurable hs).ennreal_ofReal

theorem physical_integral (hs : MeasurableSet S) (h : S ⊆ M.domain) (g : Vec → ℝ) :
    ∫ x, g x ∂M.volumeOn S = ∫ x in S, M.volumeDensity x * g x := by
  rw [volumeOn,integral_withDensity_eq_integral_toReal_smul₀ (M.volumeMeasurable hs h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [volumeDensity,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul]

theorem physical_integrable (hs : MeasurableSet S) (h : S ⊆ M.domain) :
    Integrable f (M.volumeOn S) ↔ IntegrableOn (fun x => M.volumeDensity x * f x) S volume := by
  rw [volumeOn,integrable_withDensity_iff_integrable_smul₀' (M.volumeMeasurable hs h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [volumeDensity,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul]
  rfl

theorem volume_bound (hs : MeasurableSet S) {D : ℝ} (hd : ∀ x ∈ S, M.volumeDensity x ≤ D) :
    M.volumeOn S ≤ ENNReal.ofReal D • volume.restrict S := by
  rw [volumeOn,← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hs] with x hx
  exact ENNReal.ofReal_le_ofReal (hd x hx)

theorem volume_mem (hs : MeasurableSet S) : ∀ᵐ x ∂M.volumeOn S, x ∈ S :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hs)

end Vacuum.Geometry.Lorentz

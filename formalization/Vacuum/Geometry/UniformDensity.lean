module

public import Vacuum.Geometry.WeightedRecovery
public import Vacuum.Geometry.FrameDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
An explicit uniform physical four-volume comparison from the
conormal frame norm. The upper bound works on every angular region.
The lower bound on the unit square is independent of the ratio or
the distance to the shifted null front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {a b : ℝ}

theorem Annular.speed_min (h : Annular x) : 1/8 ≤ speed x := by
  have hv := h.scale.2
  have hu : -(1:ℝ) ≤ x 0 / x 1 := (abs_le.mp h.band.magnitude).1
  have hr := (le_div_iff₀ h.inside.2).mp hu
  rw [speed,le_div_iff₀ (radius_pos h.inside.1),radius,factor]
  linarith only [hr,hv,sq_nonneg (x 2),sq_nonneg (x 3)]

theorem RatioBand.speed_max (hx : x ∈ RatioBand.full) : |speed x| ≤ 3 := by
  obtain ⟨hv,hs,h₂,h₃⟩ := strip_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  have hu := (div_le_iff₀ hp).mp hs.2
  have hh := included hx
  rw [abs_of_pos (speed_pos hh.1),speed,div_le_iff₀ (radius_pos hh.1),radius,factor]
  have hz₂ : x 2 ^ 2 ≤ 1 := by nlinarith only [h₂.1,h₂.2]
  have hz₃ : x 3 ^ 2 ≤ 1 := by nlinarith only [h₃.1,h₃.2]
  linarith only [hu,hv.1,hz₂,hz₃]

theorem GeometrySmall.area_min (h : GeometrySmall n M E x (1/32)) : 1/128 ≤ Spin.cross E x := by
  have h₂ := h.drift 2 2
  have h₃ := h.drift 3 3
  have ha := h.drift 2 3
  have hb := h.drift 3 2
  simp [velocity,field] at h₂ h₃ ha hb
  have hv : 3/32 ≤ E 2 x 2 := by linarith only [(abs_le.mp h₂).1,h.annular.speed_min]
  have hu : 3/32 ≤ E 3 x 3 := by linarith only [(abs_le.mp h₃).1,h.annular.speed_min]
  have hm := mul_le_mul hv hu (by norm_num) ((by norm_num : (0:ℝ)≤3/32).trans hv)
  have hl := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hl
  unfold Spin.cross
  linarith only [hm,(le_abs_self _).trans hl]

theorem GeometrySmall.density_upper (h : GeometrySmall n M E x (1/32))
    (hc : NormalizedAt M E x) : M.volumeDensity x ≤ 256 := by
  have hh := mul_le_mul_of_nonneg_right ((h.area_min).trans (le_abs_self _))
    (M.volume_pos hc.here.inside).le
  rw [hc.density] at hh
  linarith only [hh]

theorem GeometrySmall.density_lower (h : GeometrySmall n M E x (1/32))
    (hc : NormalizedAt M E x) (hx : x ∈ RatioBand.full) : 1/64 ≤ M.volumeDensity x := by
  have hb := h.angular (by norm_num) (speed_max hx)
  have hv := hc.density_lower hb
  have hh : 1 ≤ x 1 ^ 2 := one_le_pow₀ hc.scale
  linarith only [hh,hv]

end Vacuum.Geometry.Spin.Spherical.Calc

module

public import Vacuum.Geometry.DoubledWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted hierarchy estimate on a measured normalized annulus.
The error cost remains quartic, paid by the same mixed majorants. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

theorem weighted_integral (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {ε : ℝ},
      ShellNorms n M E ν RatioBand.full 256 ε → ∀ {C : Cutoff} {q : ℝ}, gain C q →
      Integrable (M.divergence (scaledCurrent q (hierarchy n C M E))) ν →
      (∫ x, M.divergence (scaledCurrent q (hierarchy n C M E)) x ∂ν) +
        (C.μ/512) * (∫ x, hierarchyDensity n M E x ∂ν) ≤ A * ε^4 := by
  have hc := RatioBand.compact (-1) (1/3)
  have hk := RatioBand.included
  have hD : (0:ℝ) ≤ 256 := by norm_num
  obtain ⟨B,hB,hb⟩ := cutoff_bound hc hk
  obtain ⟨A,hA,ha⟩ := hierarchy_point n hc hk
  refine ⟨2*A*majorantFactor B 256,mul_nonneg (by positivity) (majorantFactor_nonneg B hD),?_⟩
  intro M E ν ε h C q hq hd
  obtain ⟨G,F,hg,hf,ht⟩ := h.mixed
  obtain ⟨hi,he⟩ := h.majorant_le hD hg hf B
  have hu := h.hierarchy_integrable hc hk
  rw [mul_assoc (2*A)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) hA))
  rw [← integral_const_mul,← integral_add hd (hu.const_mul _),← integral_const_mul]
  apply integral_mono_ae (hd.add (hu.const_mul _)) (hi.const_mul _)
  filter_upwards [h.region,ht] with x hx hy
  have hp : 0 ≤ majorant n B ε M E G F x := by
    have hg' := hg.nonneg x
    have hf' := hf.nonneg (x 1) (x 0)
    have hc' := curvatureSum_nonneg n (W M E) hy.point.annulus
    have hd' := derivativeInput_nonneg n M E x
    have hm := kernel_nonneg (x 0)
    unfold majorant mixedField enlarged
    positivity
  rw [mul_assoc 2 A]
  exact weighted_point hy.point (RatioBand.bounds hx).1.2 (mul_nonneg hA hp) hq
    (ha hx hy h.nonneg h.small hB (hb x hx) C)

end Vacuum.Geometry.Spin.Spherical.Launch

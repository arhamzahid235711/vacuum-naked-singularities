module

public import Vacuum.Geometry.AnnularCurvature
import Mathlib.Tactic.Positivity

/-! Ordinary off-front transfer of the actual rotation deviations
and the conormal drift coefficients. The velocity entries with a
transverse denominator are used here only off the front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.AnnularTail

open MeasureTheory RatioBand Round Filter Set Shell Complex
open scoped Topology

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {n k : ℕ}
  {K : Set Vec} (s : AnnularTail M E a b B n k)
  (hc : IsCompact K) (hs : K ⊆ RatioBand.strip a b) (hx : ∀ x ∈ K, x 0 ≠ 0)

include s hc hs hx

theorem drift (i j : Slot) : Ordinary (k+3) (fun p => velocity (E p) i j) K := by
  apply ordinary_of_sumSq (f:=fun p => Defect.velocities.field (i,j) (velocity (E p)))
    reCLM hc hx
  · filter_upwards [s.point] with p hp x h
    have := s.order
    exact ofRealCLM.contDiff.contDiffAt.comp _
      (((hp _ (hs h) (hx x h)).1.velocity_reg i j).of_le (Nat.cast_le.mpr (by omega)))
  refine ⟨geometryCost (k+3)*B^2,?_⟩
  filter_upwards [s.point] with p hp x h
  exact (velocity_ge ..).trans (hp _ (hs h) (hx x h)).2

theorem deviations (i : Entry) (L : ℂ →L[ℝ] ℝ) :
    Ordinary (k+3) (fun j => L ∘ connectionField (M j) (E j) i) K := by
  apply ordinary_of_sumSq L hc hx
  · filter_upwards [s.point] with p hp x h
    have := s.order
    exact ((hp _ (hs h) (hx x h)).1.entry_reg i).of_le (Nat.cast_le.mpr (by omega))
  have hr (x : Vec) (h : x ∈ K) := RatioBand.annulus (RatioBand.subset s.left s.right
    (hs h)) (hx x h)
  have hr' (x : Vec) (h : x ∈ K) : ContDiffAt ℝ (↑(k+3:ℕ)) (radial (-i.exponent)) x :=
    radial_reg _ (hr x h).inside (hx _ h)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f:=sumSq (k+3) (radial (-i.exponent)))
    (fun x h => (sumSq_cont (hr' x h)).continuousWithinAt)
  refine ⟨productConstant (k+3)*(D*(geometryCost (k+3)*B^2)),?_⟩
  filter_upwards [s.point] with j hj x h
  obtain ⟨h₁,h₂⟩ := hj _ (hs h) (hx x h)
  have he : connectionField (M j) (E j) i =ᶠ[𝓝 x]
      fun y => radial (-i.exponent) y * scaledField (M j) (E j) i y := by
    filter_upwards [(mag_reg i.exponent (hr x h).inside (hx _ h) (n:=1)).continuousAt.eventually_ne
      (mag_pos (hr x h) i.exponent).ne'] with y hy
    rw [scaledField,← mul_assoc,radial,radial,← ofReal_mul,mag,Real.rpow_neg (abs_nonneg _)]
    change _ = (((mag i.exponent y)⁻¹ * mag i.exponent y : ℝ) : ℂ) * _
    rw [inv_mul_cancel₀ hy,ofReal_one,one_mul]
  have hm : sumSq (k+3) (radial (-i.exponent)) x ≤ D :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hD _ h)
  rw [sumSq_congr he]
  have := s.order
  exact (sumSq_rough (hr' _ h) ((h₁.scaled_reg i).of_le (Nat.cast_le.mpr (by omega)))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hm ((geometrySum_ge ..).trans h₂)
      (sumSq_nonneg ..) ((sumSq_nonneg ..).trans hm)) (productConstant_nonneg _))

end Vacuum.Geometry.Spin.Spherical.Calc.AnnularTail

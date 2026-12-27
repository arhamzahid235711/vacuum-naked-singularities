module

public import Vacuum.Geometry.LaunchCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical flux transfer from the two measured unit squares to
the angular partition on the larger stereographic windows. The
transition is a true spacetime isometry. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ} {z w : Slopes}
  {n : ℕ} {e c A a b : ℝ} {x : Vec}

def axialCovector (τ : Covec) :=
  ∀ x : Vec, angles x ∈ punctured → ∀ y : Vec, τ (D y changeChart x) = τ y

theorem axial_one : axialCovector (coord 1) := by
  intro x hx y
  rw [chart_derivative hx]
  change y 1 + 0 = y 1
  rw [add_zero]

theorem axial_slope (s : ℝ) : axialCovector (sloped s) := by
  intro x hx y
  rw [chart_derivative hx]
  change y 0 + 0 - s * (y 1 + 0) = y 0 - s*y 1
  rw [add_zero,add_zero]

theorem collar_jacobian :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ window (-1) (1/3) ∩ Round.collar,
      |(fderiv ℝ changeChart x).det| ≤ D := by
  have hc : IsCompact (window (-1) (1/3) ∩ Round.collar) :=
    (Wedge.ratio.strip_compact ..).inter_right collar_closed
  have hh : ContinuousOn (fun x => (fderiv ℝ changeChart x).det)
      (window (-1) (1/3) ∩ Round.collar) := by
    intro x hx
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp (f:=fderiv ℝ changeChart)
      ((chart_smooth (collar_point hx.2) 1).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hh
  exact ⟨max 1 D,le_max_left ..,fun x hx =>
    (Real.norm_eq_abs _).symm.trans_le ((hD _ hx).trans (le_max_right ..))⟩

theorem cover_bound {τ : Covec} (hτ : axialCovector τ) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ x ∈ window (-1) (1/3) ∩ Round.collar, |(fderiv ℝ changeChart x).det| ≤ D)
    (h : Window n M N E F a b) (ha : -1 ≤ a) (hb : b ≤ 1/3)
    (C : Cutoff) (hA : 0 ≤ A) (hx : x ∈ window a b)
    (hp : x ∈ unitSquare → M.volumeDensity x * τ (hierarchy n C M E x) ≤ A)
    (hq : changeChart x ∈ RatioBand.strip a b →
      N.volumeDensity (changeChart x) * τ (hierarchy n C N F (changeChart x)) ≤ A) :
    M.volumeDensity x * τ (localize (hierarchy n C M E) x) ≤ D*A := by
  have he : M.volumeDensity x * τ (localize (hierarchy n C M E) x) =
      partition x * (M.volumeDensity x * τ (hierarchy n C M E x)) := by
    simp only [localize,map_smul,smul_eq_mul,mul_left_comm]
  rw [he]
  have hp' := partition_range x
  have hA' := mul_nonneg (zero_le_one.trans hD) hA
  by_cases hs : x ∈ unitSquare
  · exact (mul_le_mul_of_nonneg_left (hp hs) hp'.1).trans
      (mul_le_mul_of_nonneg_right (hp'.2.trans hD) hA)
  by_cases hm : x ∈ Round.collar
  · have hy : changeChart x ∈ unitSquare := by
      change angles (changeChart x) ∈ disk
      rw [change_angles]
      exact ((cover (angles x)).resolve_left hs).2
    have hy' := h.box.change_strip ⟨hx,hm⟩
    have hz : changeChart x ∈ RatioBand.strip a b :=
      (window_square a b).subset ⟨hy,hy'.1⟩
    have hu := h.covered ⟨hx,hm⟩
    have hv := hq hz
    rw [hu.hierarchy_transfer C,hτ x hu.point] at hv
    rw [hu.overlap.isometry.volume_change,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hp'.1).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hd x ⟨window_mono ha hb hx,hm⟩) hA) hp'.1).trans
    exact mul_le_of_le_one_left hA' hp'.2
  have hn : partition x = 0 := by
    have ht := outer_off hm
    rwa [outerWeight,indicator_of_mem (show x ∈ unitSquareᶜ from hs)] at ht
  rw [hn,zero_mul]
  exact hA'

end Vacuum.Geometry.Spin.Spherical.Launch

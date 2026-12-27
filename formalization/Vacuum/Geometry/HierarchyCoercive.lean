module

public import Vacuum.Geometry.InverseEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Coercive integrated form of MS-2d, damping the original conormal
components of the actual metric curvature. The constant multiplying
the geometric bulk is uniform in the regularization, measure and data.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Filter Shell

def rawBulk (n : ℕ) (M : Lorentz) (E : Tetrad) (ν : Measure Vec) :=
  ∫ x, curvatureSum n (W M E) x ∂ν

variable {K : Set Vec} {D : ℝ}

theorem comparison_integral (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {D ε : ℝ},
      ShellNorms n M E ν K D ε → ∀ C : Cutoff,
      C.μ/(256*H) * rawBulk n M E ν ≤ C.μ/256 * (∫ x, hierarchyDensity n M E x ∂ν) := by
  obtain ⟨H,hH,hh⟩ := hierarchy_equivalent n hc hk
  refine ⟨H,hH,?_⟩
  intro M E ν D ε h C
  obtain ⟨_,_,_,_,he⟩ := h.mixed
  have hv : ∀ᵐ x ∂ν, curvatureSum n (W M E) x ≤ H * hierarchyDensity n M E x := by
    filter_upwards [h.region,he] with x hx hr
    exact (hh hx hr.point).1
  have ht := integral_mono_ae h.curvature
    ((h.hierarchy_integrable hc hk).const_mul H) hv
  simp only [integral_const_mul] at ht
  have hp : 0 < H := by linarith
  have hm := C.size.1
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ C.μ/(256*H) by positivity)).trans_eq
  field_simp

theorem coercive_subregion (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad}
      {a b : Vec} {ν : Measure Vec} {ε : ℝ},
      SmoothBox M E n a b → ν ≤ ENNReal.ofReal D • volume.restrict (Icc a b) →
      ShellNorms n M E ν K D ε → ∀ C : Cutoff,
      (∫ x, M.divergence (hierarchy n C M E) x ∂ν) +
        C.μ/(256*H) * rawBulk n M E ν ≤ A * ε^4 := by
  obtain ⟨A,hA,ha⟩ := subregion_estimate n hc hk hD
  obtain ⟨H,hH,he⟩ := comparison_integral n hc hk
  refine ⟨H,A,hH,hA,?_⟩
  intro M E a b ν ε hm hv h C
  exact (add_le_add le_rfl (he h C)).trans (ha hm hv h C)

theorem coercive_signed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M N : Lorentz} {E F : Tetrad} {a b c d : Vec} {ε η : ℝ},
      M.IsVacuum → N.IsVacuum → SmoothBox M E n a b → SmoothBox N F n c d →
      Joint M N E F a b c d →
      ShellNorms n M E (M.volumeOn (Icc a b)) K D ε →
      ShellNorms n N F (N.volumeOn (Icc c d)) K D η → ∀ C : Cutoff,
      N.faceFlux (hierarchy n C N F) c d 0 (d 0) -
        M.faceFlux (hierarchy n C M E) a b 0 (a 0) +
        M.sideFlux (hierarchy n C M E) a b + N.sideFlux (hierarchy n C N F) c d +
        C.μ/(256*H) * (rawBulk n M E (M.volumeOn (Icc a b)) +
          rawBulk n N F (N.volumeOn (Icc c d))) ≤
      A * (ε^4 + η^4) := by
  obtain ⟨A,hA,ha⟩ := signed_hierarchy n hc hk hD
  obtain ⟨H,hH,he⟩ := comparison_integral n hc hk
  refine ⟨H,A,hH,hA,?_⟩
  intro M N E F a b c d ε η hm hn hl hr h hp hq C
  apply le_trans _ (ha hm hn hl hr h hp hq C)
  apply add_le_add le_rfl
  rw [mul_add,mul_add]
  exact add_le_add (he hp C) (he hq C)

end Vacuum.Geometry.Spin.Spherical.Calc

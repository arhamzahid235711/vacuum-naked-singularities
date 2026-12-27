module

public import Vacuum.Geometry.RayEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Improvement of the two singular mixed estimates on arbitrary
reached compact signed pieces. The remaining linear inputs are
the unweighted shear volume and the unweighted mixed boost,
respectively. In both estimates a curvature size e and a linear
input of size d give squared output O(e² + d² + B⁴).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set

variable {K : Set Vec} {c : ℝ}

theorem ray_size (e d B : ℝ) :
    e^2 + d^2 + 2 * kernelMass * B^4 ≤
      (1+2*kernelMass) * (e^2 + d^2 + B^4) ∧
    e^2 + 2 * (d^2 * kernelMass) + 2 * kernelMass * B^4 ≤
      (1+2*kernelMass) * (e^2 + d^2 + B^4) := by
  have hk := kernelMass_nonneg
  constructor <;> linarith only [sq_nonneg d,pow_nonneg (sq_nonneg B) 2,
    mul_nonneg hk (sq_nonneg e),mul_nonneg hk (sq_nonneg d)]

theorem incoming_upgrade (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hc' : 0 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec} {e d B : ℝ}, S ⊆ K →
      RayBudget n M E S e B → Reached S c → (∫ x in S, sumSq n (Bm M E) x) ≤ d^2 →
      Attains S (sumSq n (scaledField M E .Bm)) (A * (e^2+d^2+B^4)) := by
  obtain ⟨C,hC,he⟩ := incoming_source_volume n hc hk
  obtain ⟨A,D,hA,hD,hh⟩ := incoming_entry_mixed n hc hk hc'
  have ht := kernelMass_nonneg
  refine ⟨A*(C*(1+2*kernelMass))+D,by positivity,?_⟩
  intro M E S e d B hs h hr hd
  apply (hh hs h.toSmoothPiece h.time hr).mono
  rw [add_mul,mul_assoc,mul_assoc C]
  apply add_le_add (mul_le_mul_of_nonneg_left ((he hs h).trans
    (mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl hd) le_rfl).trans
      (ray_size e d B).1) hC)) hA)
  exact mul_le_mul_of_nonneg_left (hd.trans (by linarith [sq_nonneg e,sq_nonneg (B^2)])) hD

theorem transverse_upgrade (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec} {e d B : ℝ}, S ⊆ K →
      RayBudget n M E S e B → Reached S 0 → (∀ x ∈ S, x 0 = 0 → FrontAt M E x) →
      Attains S (sumSq n (connectionField M E .BL)) (d^2) →
      Attains S (sumSq n (scaledField M E .CL)) (A * (e^2+d^2+B^4)) := by
  obtain ⟨C,hC,he⟩ := transverse_source_volume n hc hk
  obtain ⟨A,hA,hh⟩ := transverse_entry_mixed n hc hk
  have ht := kernelMass_nonneg
  refine ⟨A*(C*(1+2*kernelMass)),by positivity,?_⟩
  intro M E S e d B hs h hr hf hd
  apply (hh hs h.toSmoothPiece h.time hr hf).mono
  rw [mul_assoc A,mul_assoc C]
  exact mul_le_mul_of_nonneg_left ((he hs h hd).trans
    (mul_le_mul_of_nonneg_left (ray_size e d B).2 hC)) hA

end Vacuum.Geometry.Spin.Spherical.Calc

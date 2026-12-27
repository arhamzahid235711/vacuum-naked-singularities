module

public import Vacuum.Geometry.LightRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Derivation of all lighter pointwise estimates of (8) from (7) and
the high mixed part of (9). All constants are fixed before choosing
the annulus. No bound on lower curvature, initial corner curvature
or any connection derivative beyond those norms is assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell

def PointClaim (k : ℕ) (i : Slot) (C : ℝ) :=
  ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b A B : ℝ},
    SmoothPiece M E n (RatioBand.strip a b) →
    (∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y) →
    -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 → k+4 ≤ n →
    0 ≤ A → 0 ≤ B →
    (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A →
    Attains (RatioBand.strip a b) (geometrySum n M E) B →
    geometryCost (k+1)*B ≤ 1 →
    ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 →
    weightedSum k (1/3) (fun y => W M E y i.succ) x ≤ C*(A+B)

theorem point_claim (k : ℕ) (i : Slot) : ∃ C : ℝ, 0 ≤ C ∧ PointClaim k i C := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨C,hC,hc⟩ := one_estimate k
    refine ⟨C,hC,?_⟩
    intro n M E a b A B h hr ha hu hv hb hk hA hB he hg hh x hx hn
    exact (hc hr (RatioBand.subset ha hb) hg (by linarith) hk hh x hx hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hC)
  obtain ⟨C,hC,hc⟩ := second_recovery k hi
  obtain ⟨D,hD,hd⟩ := correction_point k
  have ht := geometryCost_nonneg (k+1)
  refine ⟨2*C + 2*(C+D)*geometryCost (k+1),by positivity,?_⟩
  intro n M E a b A B h hr ha hu hv hb hk hA hB he hg hh x hx hn
  have hv' := (hr _ hx hn).weaken (k:=k) (by omega)
  have hg' := geometry_sobolev hr hg (by linarith) hk hx hn (k:=k+1)
  have hp := hd hv' (RatioBand.subset ha hb hx)
    ((geometrySum_mono (Nat.le_succ k) _ _ _).trans hg') hh
  have hs := hc h hr ha hu hv hb hk he hg hh x hx
  apply (raw_recover hv'.reserve hv'.annulus hs hp).trans
  have hk' := mul_le_of_le_one_left (mul_nonneg ht hB) hh
  linarith only [mul_le_mul_of_nonneg_left hk' (add_nonneg hC hD),
    mul_nonneg hC hB,mul_nonneg (mul_nonneg (add_nonneg hC hD) ht) hA]

theorem weighted_recovery (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b A B : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      (∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y) →
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 → k+4 ≤ n →
      0 ≤ A → 0 ≤ B →
      (∫ y in RatioBand.strip a b, curvatureSum n (W M E) y) ≤ A →
      Attains (RatioBand.strip a b) (geometrySum n M E) B →
      geometryCost (k+1)*B ≤ 1 →
      ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 → weightedLow k (W M E) x ≤ C*(A+B) := by
  choose C hC hc using point_claim k
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro n M E a b A B h hr ha hu hv hb hk hA hB he hg hh x hx hn
  rw [weightedLow,lighter,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hc i h hr ha hu hv hb hk hA hB he hg hh x hx hn

end Vacuum.Geometry.Spin.Spherical.Calc

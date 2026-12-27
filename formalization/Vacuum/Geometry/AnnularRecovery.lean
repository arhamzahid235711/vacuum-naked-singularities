module

public import Vacuum.Geometry.HighRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quantifier order in the physical hierarchy. There is a single
constant chosen at order n, followed by one smallness requirement.
Only four high-order bootstrap measurements occur on the right.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Set Round Filter Shell
open scoped Topology

theorem annular_recovery (n : ℕ) (hn : 8 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : Lorentz} {E : Tetrad} {a b B : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      M.IsVacuum → (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E 0 z = axis 0) →
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 →
      (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B^2 →
      (∫ x in RatioBand.strip a b, angularSum n (Bm M E) x) ≤ B^2 →
      Attains (RatioBand.strip a b) (geometrySum n M E) (B^2) →
      Attains (RatioBand.strip a b) (angularSum n (Cbar M E)) (B^2) →
      0 ≤ B → C*B ≤ 1/32 →
      RecoveryNorms n M E (M.volumeOn (RatioBand.strip a b)) RatioBand.full 256 (C*B) := by
  have hk : low n + 4 ≤ n := by unfold low; omega
  obtain ⟨D,hD,hd⟩ := weighted_recovery (low n)
  let C := 256 + geometryCost (low n + 1) + 2*D + 2*slabCost (low n)
  have hg := geometryCost_nonneg (low n + 1)
  have hs := slabCost_nonneg (low n)
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro M E a b B h hv hf ha hu ht hb hc hi hm ho hB he
  have h₀ : 0 ≤ C*B := mul_nonneg (zero_le_one.trans hC) hB
  have h₁ (A : ℝ) (ha' : A ≤ C) : A*B^2 ≤ (C*B)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (ha'.trans (le_self_pow₀ hC (by decide))) (sq_nonneg _)
  have hr := h.annular_chart hv hf
  have hab : a < b := by linarith
  have h₂ := h₁ (geometryCost (low n + 1)) (by unfold C; linarith)
  have h₃ : geometryCost (low n + 1)*B^2 ≤ 1 :=
    h₂.trans ((pow_le_pow_left₀ h₀ he _).trans (by norm_num))
  apply h.physical_recovery hr ha hb h₀ he hc hi
    (h₁ 256 (by unfold C; linarith)) _ _ _ _ (by omega) hab.le
  · intro y hy hn
    exact (geometrySum_mono (Nat.le_succ _) _ _ _).trans
      ((geometry_sobolev hr hm hab hk hy hn (k:=low n + 1)).trans h₂)
  · intro y hy hn
    apply (hd h hr ha hu ht hb hk (sq_nonneg _) (sq_nonneg _) hc hm h₃ y hy hn).trans
    rw [← two_mul,← mul_assoc,mul_comm D]
    exact h₁ _ (by unfold C; linarith)
  · apply (hm.add ho).mono
    rw [← two_mul]
    exact h₁ _ (by unfold C; linarith)
  rw [← mul_assoc]
  exact h₁ _ (by unfold C; linarith)

end Vacuum.Geometry.Spin.Spherical.Calc

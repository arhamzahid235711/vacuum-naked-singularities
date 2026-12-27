module

public import Vacuum.Geometry.RowNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The three coefficient classes in the uncommuted row inequalities. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

/-- A denotes the squared bound for a regular deviation. -/
structure RowSize (d : Deviations) (A s : ℝ) : Prop where
  AL : normSq d.AL ≤ A
  BL : normSq d.BL ≤ A
  CL : normSq d.CL ≤ A * power s
  Am : normSq d.Am ≤ A
  Bm : normSq d.Bm ≤ A * singular s
  Cm : normSq d.Cm ≤ A
  Abar : normSq d.Abar ≤ A
  Bbar : normSq d.Bbar ≤ A * singular s
  Cbar : normSq d.Cbar ≤ A

theorem density_nonnegative (s : ℝ) (Y : Pack) : 0 ≤ density s Y := by
  unfold density
  exact add_nonneg
    (add_nonneg (mul_nonneg (Band.pow_nonneg s) (normSq_nonneg _)) (normSq_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _)))

theorem density0 (s : ℝ) (Y : Pack) : power s * normSq (Y 0) ≤ density s Y :=
  (le_add_of_nonneg_right (normSq_nonneg (Y 1))).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _))))

theorem density1 (s : ℝ) (Y : Pack) : normSq (Y 1) ≤ density s Y :=
  (le_add_of_nonneg_left (mul_nonneg (Band.pow_nonneg s) (normSq_nonneg (Y 0)))).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _))))

theorem density_high (s : ℝ) (Y : Pack) {j : Fin 5} (hj : 2 ≤ j) :
    singular s * normSq (Y j) ≤ density s Y := by
  unfold density
  apply le_add_of_nonneg_of_le
    (add_nonneg (mul_nonneg (Band.pow_nonneg _) (normSq_nonneg _)) (normSq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
  fin_cases j <;> simp_all <;> linarith [normSq_nonneg (Y 2),normSq_nonneg (Y 3),normSq_nonneg (Y 4)]

end Vacuum.Geometry.Spin.Shell

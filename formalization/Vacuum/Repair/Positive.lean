module

public import Vacuum.Repair.FixedPoint
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positive definite metrics and both unmodified vacuum equations
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair

namespace Data

lemma perturbation_bound {b E : ℝ} (hb : |b| ≤ E) (x y : ℝ) :
    |b*x*y| ≤ E * (x^2+y^2) := by
  rw [abs_mul, abs_mul, mul_assoc]
  apply mul_le_mul hb _ (by positivity) ((abs_nonneg _).trans hb)
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]

lemma eucl_quadratic (v : Shift) : ∑ i, ∑ j, eucl i j * v i * v j = ∑ i, (v i)^2 := by
  simp [eucl, pow_two]

lemma eucl_positive (v : Shift) (hv : v ≠ 0) : 0 < ∑ i, (v i)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

variable {m : ℕ} {α a E : ℝ} {x : Space} {D : Data}

theorem Small.quadratic (h : Small m α a E D) (x : Space) (v : Shift) :
    |(∑ i, ∑ j, D.g x i j * v i * v j) - (∑ i, (v i)^2)| ≤ 6*E * ∑ i, (v i)^2 := by
  have he (i j : Index) : |D.g x i j - eucl i j| ≤ E := by
    have hh := (h.small.g i j).value x
    simp only [neg_zero, Real.rpow_zero, mul_one] at hh
    exact hh
  rw [← eucl_quadratic v, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, ∑ j, E * ((v i)^2+(v j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [← sub_mul, ← sub_mul]
      exact perturbation_bound (he i j) (v i) (v j)
    _ = _ := by
      rw [eucl_quadratic]
      simp [Index, Fin.sum_univ_three]
      ring

theorem Small.positive (h : Small m α a E D) (he : E ≤ 1/100) (x : Space) : D.positive x := by
  intro v hv
  have ht := (abs_le.mp (h.quadratic x v)).1
  nlinarith [eucl_positive v hv]

theorem positive.nonsingular (h : D.positive x) : D.det x ≠ 0 := by
  intro he
  obtain ⟨v,hv,hg⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := D.matrix x)).mpr he
  have hz (i : Index) : (∑ j, D.g x i j * v j) = 0 := congrFun hg i
  have hh : (∑ i, ∑ j, D.g x i j * v i * v j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_right_comm (D.g x i _) (v i), ← Finset.sum_mul, hz, zero_mul]
  exact (h v hv).ne' hh

lemma SymmAt.add {E : Data} (h : D.SymmAt x) (k : E.SymmAt x) : (D+E).SymmAt x :=
  ⟨fun i j => congrArg₂ (·+·) (h.1 i j) (k.1 i j),
    fun i j => congrArg₂ (·+·) (h.2 i j) (k.2 i j)⟩

end Data

namespace Problem

variable {m : ℕ} {α d a : ℝ} (P : Problem m α d a)

theorem positive (x : Space) : P.repaired.positive x :=
  P.repaired_small.positive P.small x

theorem vacuumAt {x : Space} (hx : P.χ x = 1) (hs : P.D.SymmAt x) :
    P.repaired.VacuumAt x := by
  have hp := P.positive x
  exact ⟨hs.add (Potential.york_symm _ x),hp,hp.nonsingular,
    (P.repaired.clear_iff hp.nonsingular).mp (P.solves hx)⟩

end Problem
end Vacuum.Repair

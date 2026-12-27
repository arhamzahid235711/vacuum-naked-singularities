module

public import Vacuum.Repair.Balance

/-!
# Explicit signal estimates and stability of signal speeds under perturbations
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {M c : ℝ} {A B : Principal ι}

def matrixCost (ι : Type*) [Fintype ι] (M : ℝ) : ℝ :=
  3 * Fintype.card ι * Fintype.card ι * M

lemma matrixCost_nonneg (ι : Type*) [Fintype ι] (h : 0 ≤ M) : 0 ≤ matrixCost ι M := by
  unfold matrixCost
  positivity

lemma full_sum_bound (F : ι → ℝ) {B : ℝ} (h : ∀ i, |F i| ≤ B) :
    |∑ i, F i| ≤ Fintype.card ι * B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun i => |F i|) (g := fun _ => B)
    fun i _ => h i)

lemma triple_bound (F : Index → ι → ι → ℝ) {B : ℝ} (h : ∀ k i j, |F k i j| ≤ B) :
    |∑ k, ∑ i, ∑ j, F k i j| ≤ matrixCost ι B := by
  apply (full_sum_bound _ (fun k => full_sum_bound _ (fun i =>
    full_sum_bound _ (fun j => h k i j)))).trans
  simp [matrixCost,Index,mul_assoc]

theorem signal_of_bound (hM : 0 ≤ M) (h : ∀ k i j, |A k i j| ≤ M) :
    Signal (matrixCost ι M) A := by
  intro y u
  simp only [moment,Finset.mul_sum]
  apply le_trans (b := matrixCost ι (‖y‖ * (M * total u)))
  · apply triple_bound (fun k i j => y k * (A k i j * (u i * u j)))
    intro k i j
    rw [abs_mul,abs_mul (A k i j)]
    exact mul_le_mul (PiLp.norm_apply_le y k) (mul_le_mul (h k i j) (product_le_total u i j)
      (abs_nonneg _) hM) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  exact le_of_eq (by unfold matrixCost; ring)

lemma moment_add (A B : Principal ι) (k : Index) (u : State ι) :
    moment (A+B) k u = moment A k u + moment B k u := by
  simp [moment,add_mul,Finset.sum_add_distrib]

lemma Signal.add {b : ℝ} (ha : Signal c A) (hb : Signal b B) : Signal (c+b) (A+B) := by
  intro y u
  simp_rw [moment_add,mul_add,Finset.sum_add_distrib]
  apply (abs_add_le _ _).trans
  apply (add_le_add (ha y u) (hb y u)).trans
  exact le_of_eq (by ring)

theorem Signal.close (ha : Signal c A) (hM : 0 ≤ M)
    (hd : ∀ k i j, |B k i j - A k i j| ≤ M) :
    Signal (c + matrixCost ι M) B := by
  have h : Signal (matrixCost ι M) (B-A) := signal_of_bound hM hd
  simpa using ha.add h


end Wave
end Vacuum.Repair

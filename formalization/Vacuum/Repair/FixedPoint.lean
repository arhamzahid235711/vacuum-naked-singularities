module

public import Vacuum.Repair.WeightedSeries

/-!
# Actual solution of the nonlinear elliptic system

The solution is the telescoping series of the explicit iterates. All
limits, the fixed point identity and the constraint equation at each
point of the inner ball follow within the weighted Hölder classes.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair.Problem

variable {m : ℕ} {α d a : ℝ} (P : Problem m α d a)

def changes (n : ℕ) : Potential := P.iterate (n+1) - P.iterate n
def solution : Potential := Potential.total P.changes
def repaired := P.data P.solution

lemma rate_hasSum (k : ℕ) : HasSum (fun n => P.rate (n+k+1)) (P.rate k) := by
  have hh := (hasSum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left (P.rate k / 2)
  rw [show P.rate k / 2 * (1 - 2⁻¹)⁻¹ = P.rate k by ring] at hh
  apply hh.congr_fun
  intro n
  rw [rate_succ]
  unfold rate
  rw [pow_add]
  ring

lemma changes_hasSum : HasSum (fun n => P.rate (n+1)) P.radius := by
  simpa only [Nat.add_zero, rate, pow_zero, mul_one] using P.rate_hasSum 0

theorem solution_bound : P.admissible P.solution :=
  Potential.Bound.sumBound P.core P.weight.le P.changes_hasSum P.increments

theorem tail (k : ℕ) :
    Potential.Bound (m+2) α d a (P.rate k) (P.solution - P.iterate k) := by
  have ht := Potential.Bound.tail (F := P.changes) P.core P.weight.le
    P.changes_hasSum P.increments k
  have he : (∑ n ∈ Finset.range k, P.changes n) = P.iterate k := by
    rw [show (∑ n ∈ Finset.range k, P.changes n) = P.iterate k - P.iterate 0 from
      Finset.sum_range_sub P.iterate k, iterate_zero, sub_zero]
  rw [he] at ht
  rw [solution, ht]
  exact Potential.Bound.sumBound P.core P.weight.le (P.rate_hasSum k)
    (fun n => P.increments (n+k))

theorem fixed : P.advance P.solution = P.solution := by
  apply sub_eq_zero.mp
  apply Potential.Bound.separate (m := m+2) (α := α) (d := d) (a := a) P.rate_tendsto
  intro n
  have hh := (P.solution_bound.contraction (P.bounded n) (P.tail n)).sub (P.tail (n+1))
  rw [← iterate_succ, sub_sub_sub_cancel_right, rate_succ, add_halves] at hh
  exact hh

theorem equation : Potential.laplace P.solution = P.rhs P.solution := by
  have h := P.solution_bound.equation
  rwa [P.fixed] at h

theorem repaired_small : Data.Small m α a P.E P.repaired := P.solution_bound.data_small

theorem corrected_size :
    Data.Bound m α d a (4*P.radius) (P.repaired - P.D) := by
  have he : P.repaired - P.D = Potential.york P.solution := by
    apply Data.ext <;> intro i j <;> simp [repaired,data]
  rw [he]
  exact Potential.Bound.correction P.core P.solution_bound

theorem solves {x : Space} (hx : P.χ x = 1) : P.repaired.cleared x = 0 := by
  rw [repaired, data, P.input.regular.correction P.solution_bound.regular, P.equation]
  change P.D.linear x + -(P.χ x • (P.D.linear x + (P.data P.solution).nonlinear x)) +
    (P.data P.solution).nonlinear x = 0
  rw [hx,one_smul]
  abel

end Vacuum.Repair.Problem

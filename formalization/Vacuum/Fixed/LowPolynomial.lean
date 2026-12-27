module

public import Vacuum.Fixed.TailWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact low-degree subtraction
-/

@[expose] public section
noncomputable section
open Set Polynomial
namespace Vacuum.Fixed.Zonal.Change

def sumModes (f : ℝ → ℝ) (s : Finset ℕ) (t : ℝ) :=
  ∑ i ∈ s, moment f (2*i)*base i t

variable {f : ℝ → ℝ} {m n : ℕ} {a : ℝ}

theorem smooth_modes (f : ℝ → ℝ) (s : Finset ℕ) : Test (sumModes f s) :=
  Test.sum s (fun i => (mode_test i).scale _)

theorem moment_modes (f : ℝ → ℝ) (s : Finset ℕ) (j : ℕ) :
    moment (sumModes f s) (2*j) = if j ∈ s then moment f (2*j) else 0 := by
  unfold sumModes
  rw [moment_finite (F := fun i t => moment f (2*i)*base i t)
    (fun i => (mode_cont _).const_mul _)]
  simp only [base,moment_scale,moment_mode,mul_ite,mul_one,mul_zero,
    Nat.mul_right_inj (by decide : 2 ≠ 0),Finset.sum_ite_eq']

theorem low_degree (f : ℝ → ℝ) (n : ℕ) :
    DegreeLE (2*n) (sumModes f (Finset.range (n+1))) := by
  let p (i : ℕ) := (moment f (2*i)*(size (2*i))⁻¹) • leg (2*i)
  refine ⟨∑ i ∈ Finset.range (n+1), p i, natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · intro i hi
    refine (natDegree_smul_le _ _).trans ?_
    rw [natDegree_eq_of_degree_eq_some (degree_leg _)]
    have := Finset.mem_range.mp hi
    omega
  funext t
  rw [sumModes,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by simp [p,base,mode,wave,mul_assoc]

theorem mode_estimate (h : Estimate m f a) (s : Finset ℕ) :
    Estimate m (sumModes f s) a := by
  have hs := smooth_modes f s
  apply Estimate.of_partial hs.smooth.continuous.continuousOn hs.even h.nonneg
  intro L
  apply le_trans _ (h.partial_bound L)
  apply Finset.sum_le_sum
  intro i _
  rw [weighted,weighted,moment_modes]
  split
  · exact le_rfl
  simpa using sq_nonneg (freq i ^ m * moment f (2*i))

theorem mode_series {x : Coeff} (h : Represents m x f) (s : Finset ℕ) :
    sumModes f s = partialSeries m 0 x s := by
  funext t
  unfold sumModes partialSeries term
  exact Finset.sum_congr rfl fun i _ => by rw [h]; rfl

theorem mode_approx (hm : 3 ≤ m) (h : Estimate m f a) : Approx (sumModes f) f := by
  obtain ⟨x,hx,_⟩ := h.coeff
  exact (hx.approx hm h.cont h.invariant).congr
    (fun s _ _ => congrFun (mode_series hx s).symm _)

end Vacuum.Fixed.Zonal.Change

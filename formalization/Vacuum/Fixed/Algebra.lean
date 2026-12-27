module

public import Vacuum.Fixed.FiniteProduct
import Mathlib.Tactic.Ring

/-!
# The even scalar algebra of order at least four
-/

@[expose] public section
noncomputable section
open Set Filter
namespace Vacuum.Fixed.Zonal

variable {k : ℕ} {f g : ℝ → ℝ} {a b : ℝ} {u v : Coeff}

theorem approx_product (h : Approx (partialSeries k 0 u) f)
    (j : Approx (partialSeries k 0 v) g) :
    Approx (expansion (fun i j t => base i t * base j t) k k u v) (fun t => f t*g t) := by
  apply (h.mul j).congr
  intro s t _
  dsimp only [partialSeries,expansion,term,dmode_zero,base]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

namespace Estimate

theorem mul (h : Estimate k f a) (j : Estimate k g b) (hk : 4 ≤ k) :
    Estimate k (fun t => f t*g t) (productBound k 1 * (a*b)) := by
  obtain ⟨u,hu,ha⟩ := h.coeff
  obtain ⟨v,hv,hb⟩ := j.coeff
  have he : Invariant (fun t => f t*g t) := by
    intro t ht
    dsimp only
    rw [h.invariant t ht,j.invariant t ht]
  have hs := approx_product (hu.approx (by omega) h.cont h.invariant)
    (hv.approx (by omega) j.cont j.invariant)
  exact (one_multiplier.estimate order_one hk hs he).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) h.nonneg)
      (productBound_nonneg _ zero_le_one))

theorem zero (k : ℕ) : Estimate k (fun _ => 0) 0 := by
  refine ⟨continuousOn_const,fun _ _ => rfl,0,?_,norm_zero.le⟩
  intro i
  rw [map_zero,moment_zero]
  rfl

theorem sum {ι : Type*} {F : ι → ℝ → ℝ} {A : ι → ℝ} (s : Finset ι)
    (h : ∀ i, Estimate k (F i) (A i)) :
    Estimate k (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem uniform (h : Estimate k f a) (hk : 3 ≤ k) (t) (ht : t ∈ heights) :
    |f t| ≤ chartBound 0 * a := by
  obtain ⟨u,hu,ha⟩ := h.coeff
  exact (hu.uniform hk h.cont h.invariant _ ht).trans
    (mul_le_mul_of_nonneg_left ha (chartBound_nonneg _))

end Estimate
end Vacuum.Fixed.Zonal

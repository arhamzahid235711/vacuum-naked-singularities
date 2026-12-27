module

public import Vacuum.Geometry.CommutedEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise weighted rows for the commuted equation. A raw ∂u of P
occurs only in pair zero, preceded by |s|^(4/3) in squared norm, and
only to strictly lower order than the curvature word.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

theorem rowWeight_nonneg (s : ℝ) (i : Slot) : 0 ≤ rowWeight s i := by
  unfold rowWeight
  split
  · exact Band.pow_nonneg s
  · exact zero_le_one

theorem rowEnergy_nonneg (s : ℝ) (R : Lie.Rows) : 0 ≤ rowEnergy s R :=
  Finset.sum_nonneg fun i _ => mul_nonneg (rowWeight_nonneg s i)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem rowSum_nonneg (n : ℕ) (R : Vec → Lie.Rows) (x : Vec) : 0 ≤ rowSum n R x :=
  Finset.sum_nonneg fun _ _ => rowEnergy_nonneg ..

theorem rowEnergy_four (s : ℝ) (A B C D : Lie.Rows) :
    rowEnergy s (A+B-C+D) ≤
      4 * (rowEnergy s A + rowEnergy s B + rowEnergy s C + rowEnergy s D) := by
  have he (a b c d : ℂ) : normSq (a+b-c+d) ≤
      4*(normSq a+normSq b+normSq c+normSq d) := by
    rw [show a+b-c+d = a-(-b)+d-c by ring]
    simpa only [normSq_neg,add_assoc,add_left_comm,add_comm] using norm_four a (-b) d c
  simp only [rowEnergy,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Pi.add_apply,Pi.sub_apply]
  apply (mul_le_mul_of_nonneg_left (add_le_add (he ..) (he ..)) (rowWeight_nonneg s i)).trans_eq
  ring

namespace Repair

variable {K : Set Vec} {x : Vec}

def normalCost (n : ℕ) (P : Scalar) (x : Vec) :=
  if 0<n then power (x 0/x 1) * sumSq (n-1) (normal P) x else 0

def scalarCost (n : ℕ) (P : Scalar) (x : Vec) :=
  singular (x 0/x 1)*sumSq n P x + normalCost n P x

theorem normalCost_nonneg (n : ℕ) (P : Scalar) (x : Vec) : 0 ≤ normalCost n P x := by
  unfold normalCost
  split
  · exact mul_nonneg (Band.pow_nonneg _) (sumSq_nonneg ..)
  · exact le_rfl

theorem scalarCost_lower (n : ℕ) (P : Scalar) (hx : Annular x) :
    sumSq n P x ≤ scalarCost n P x :=
  (le_mul_of_one_le_left (sumSq_nonneg ..) hx.band.strong).trans
    (le_add_of_nonneg_right (normalCost_nonneg ..))

theorem scalarCost_nonneg (n : ℕ) (P : Scalar) (hx : Annular x) :
    0 ≤ scalarCost n P x := (sumSq_nonneg ..).trans (scalarCost_lower n P hx)

theorem errorCost_weight (n : ℕ) (i : Slot) (P : Scalar) (hx : Annular x) :
    rowWeight (x 0/x 1) i * errorCost n i P x ≤ scalarCost n P x := by
  have hp := hx.band.pow_upper.trans hx.band.unit
  by_cases hi : i=0
  · simp only [hi,rowWeight,errorCost,scalarCost,normalCost,↓reduceIte,true_and,mul_add,mul_ite,mul_zero]
    exact add_le_add (mul_le_mul_of_nonneg_right (hp.trans hx.band.strong) (sumSq_nonneg ..)) le_rfl
  · simpa [rowWeight,errorCost,hi] using scalarCost_lower n P hx

theorem error_estimate (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → test J.length P x → Annular x →
      rowEnergy (x 0/x 1) (error J P x) ≤ C * scalarCost J.length P x := by
  choose C hC hh using fun i => exceptional_budget J i hc hk
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro P x hx hr ha
  rw [rowEnergy,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (hh i P x hx hr) (rowWeight_nonneg _ _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (errorCost_weight _ _ _ ha) (hC i)

theorem scalar_estimate (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → test J.length P x → Annular x →
      singular (x 0/x 1) * normSq (scalarWord J P x) ≤ C * scalarCost J.length P x := by
  obtain ⟨C,hC,he⟩ := scalar.graded_estimate (scalar_bound J) hc hk
  refine ⟨C,hC,?_⟩
  intro P x hx hr ha
  have hs : scalar.regular J.length P x := fun _ =>
    hr.of_le (Nat.cast_le.mpr (by omega))
  have hb : normSq (scalarWord J P x) ≤ C * sumSq J.length P x := by
    simpa [Inputs.graded,scalar] using he P x hx hs
  apply (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ha.band.strong)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (normalCost_nonneg ..)) hC

end Repair
end Vacuum.Geometry.Spin.Spherical.Calc

module

public import Vacuum.Geometry.SourceControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pay all measured row and lower-order correction costs with exactly the
same low/high quantity. This step uses −5/6 = −1/2 − 1/3 for the
singular weight on P, and +4/3 on the normal derivative of P.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {K : Set Vec} {x : Vec} {n : ℕ}

theorem mag_cancel (hx : Annular x) (a : ℝ) :
    mag (-a) x * mag a x = 1 := by rw [← mag_add hx,neg_add_cancel,mag_zero]

theorem equation_cancel (hx : Annular x) (i : Slot) :
    equationWeight (x 0/x 1) i.val * mag (rowExponent i) x = 1 := by
  by_cases hi : i=0
  · rw [hi,mul_comm]
    exact mag_cancel hx (4/3)
  · simp [equationWeight,rowExponent,hi]

theorem Demand.estimate {f : Signal n} {a : ℝ} (h : Demand f a)
    (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, s.x ∈ K →
      mag (-a) s.x * sumSq n (f s) s.x ≤ C * s.products := by
  obtain ⟨C,hC,he⟩ := Control.estimate h hc hk
  refine ⟨C,hC,fun s hs => ?_⟩
  apply (mul_le_mul_of_nonneg_left (he s hs) (mag_nonneg (-a) s.x)).trans_eq
  rw [mul_left_comm,← mul_assoc (mag (-a) _),mag_cancel s.annular,one_mul]

theorem source_row (n : ℕ) (i : Bool × Slot) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site n, s.x ∈ K →
      equationWeight (s.x 0/s.x 1) i.2.val *
        sumSq n (rowInputs.field i (source s.M s.E)) s.x ≤ C * s.products := by
  have h : Demand (fun s : Site n => rowInputs.field i (source s.M s.E)) (rowExponent i.2) := by
    rcases i with ⟨r,j⟩
    cases r
    · exact source_N n j
    · exact source_L n j
  obtain ⟨C,hC,he⟩ := Control.estimate h hc hk
  refine ⟨C,hC,fun s hs => ?_⟩
  apply (mul_le_mul_of_nonneg_left (he s hs) ((equation_allowed s.annular.band).nonneg i.2.val)).trans_eq
  rw [mul_left_comm,← mul_assoc (equationWeight _ _),equation_cancel s.annular,one_mul]

theorem source_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site n, s.x ∈ K →
      rowSum n (source s.M s.E) s.x ≤ C * s.products := by
  choose C hC he using fun i => source_row n i hc hk
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => hC _),fun s hs => ?_⟩
  rw [← row_total,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => he i s hs)

theorem normal_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site n, s.x ∈ K →
      Repair.normalCost n (correction s.M s.E) s.x ≤ C * s.products := by
  obtain ⟨C,hC,he⟩ := (normal_demand n).estimate hc hk
  refine ⟨C,hC,fun s hs => ?_⟩
  unfold Repair.normalCost
  split
  · have hh := he s hs
    rw [neg_neg] at hh
    exact (mul_le_mul_of_nonneg_left (sumSq_mono (Nat.sub_le n 1) _ _)
      (Band.pow_nonneg _)).trans hh
  · exact mul_nonneg hC s.products_nonneg

theorem scalar_cost (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site n, s.x ∈ K →
      Repair.scalarCost n (correction s.M s.E) s.x ≤ C * s.products := by
  obtain ⟨C,hC,he⟩ := ((correction_quadratic n).demand (b:=1/2) (by norm_num)).estimate hc hk
  obtain ⟨D,hD,hd⟩ := normal_estimate n hc hk
  refine ⟨C+D,add_nonneg hC hD,fun s hs => ?_⟩
  rw [add_mul]
  exact add_le_add (he s hs) (hd s hs)

theorem Site.defect (s : Site n) : Defect.cost n (velocity s.E,W s.M s.E) s.x ≤ s.products := by
  have hh (j : ℕ) : Defect.velocitySum j (velocity s.E) s.x ≤ s.geom j :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sumSq_nonneg ..)
  exact le_add_of_le_of_nonneg (add_le_add
    (mul_le_mul (hh _) (fieldSum_le n _ s.annular) (fieldSum_nonneg _ _ s.annular) (s.geom_nonneg _))
    (mul_le_mul (hh _) (fieldSum_le (low n) _ s.annular)
      (fieldSum_nonneg _ _ s.annular) (s.geom_nonneg _))) s.quadraticCost_nonneg

end Vacuum.Geometry.Spin.Spherical.Calc

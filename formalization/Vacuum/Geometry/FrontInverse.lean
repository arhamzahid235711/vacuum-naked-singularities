module

public import Vacuum.Geometry.InverseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Raw conormal derivatives at u=0 from the unweighted normal flux.
In the inverse filtration all contributions with a smaller slot
index vanish there. Slots three and four are therefore controlled
without any estimate of W₂ or P on that face.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {K : Set Vec} {n : ℕ} {x : Vec} {M : Lorentz} {E : Tetrad}

namespace Inverse

theorem graded_component (n : ℕ) (r : Fin 5) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → test n Y x →
      sumSq n (fun y => Y y r) x ≤ C * graded n r.val Y x := by
  have ht (I : List Slot) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → test n Y x → I.length ≤ n →
      normSq (iter I (fun y => Y y r) x) ≤ C * graded n r.val Y x := by
    by_cases hi : I.length ≤ n
    · obtain ⟨C,hC,he⟩ := graded_estimate (filtration_le r hi) hc hk
      exact ⟨C,hC,fun Y x hx hr _ => he Y x hx hr⟩
    · exact ⟨0,le_rfl,fun _ _ _ _ hh => (hi hh).elim⟩
  choose C hC he using ht
  refine ⟨∑ I ∈ bundle n, C I,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro Y x hx hr
  rw [sumSq,Finset.sum_mul]
  exact Finset.sum_le_sum fun I hi => he I Y x hx hr ((mem_bundle n I).mp hi)

theorem graded_front {r : Fin 5} (hr : r = 3 ∨ r = 4) (h : x 0 = 0) (n : ℕ)
    (M : Lorentz) (E : Tetrad) :
    graded n r.val (W M E) x ≤ uHierarchy n M E x := by
  apply Finset.sum_le_sum
  intro J _
  let Y := curvatureWord (modes J) M E x
  let P := correctionWord (modes J) M E x
  change (∑ i : Fin 5, (x 0^2)^(r.val-i.val) * normSq (Y i)) ≤ uDensity Y P
  rcases hr with rfl|rfl <;>
    simp [Fin.sum_univ_succ,h,uDensity] <;>
    linarith only [normSq_nonneg (Y 2-P),normSq_nonneg (Y 3)]

end Inverse

def frontSum (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  sumSq n (fun y => W M E y 3) x + sumSq n (fun y => W M E y 4) x

theorem frontSum_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ frontSum n M E x := add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)

theorem front_inverse (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec},
      x ∈ K → Reserve M E n x → x 0 = 0 →
      frontSum n M E x ≤ C * uHierarchy n M E x := by
  obtain ⟨A,hA,ha⟩ := Inverse.graded_component n 3 hc hk
  obtain ⟨B,hB,hb⟩ := Inverse.graded_component n 4 hc hk
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro M E x hx hr hu
  have hw : Inverse.test n (W M E) x := hr.W_reg.of_le (Nat.cast_le.mpr (by omega))
  rw [add_mul]
  exact add_le_add
    ((ha _ _ hx hw).trans (mul_le_mul_of_nonneg_left
      (Inverse.graded_front (r:=3) (.inl rfl) hu n M E) hA))
    ((hb _ _ hx hw).trans (mul_le_mul_of_nonneg_left
      (Inverse.graded_front (r:=4) (.inr rfl) hu n M E) hB))

end Vacuum.Geometry.Spin.Spherical.Calc

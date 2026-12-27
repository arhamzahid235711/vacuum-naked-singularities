module

public import Vacuum.Fixed.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row and column sums of a localized bilinear symbol

For fixed lower index i and one of the larger indices, there
are at most 2i+1 choices for the other larger index. Summing the
decay of the lower index gives a uniform bound, including the
zero mode and truncated intervals adjacent to it.
-/

@[expose] public section
noncomputable section
open Finset
namespace Vacuum.Fixed.Zonal

def window (A : ℝ) (i j l : ℕ) :=
  if j ∈ Icc (l-i) (l+i) then A * decay i else 0

def halfBound (A : ℝ) := 2*A * ∑' i, major i
def rowBound (A : ℝ) := halfBound A + halfBound A

variable {A : ℝ} {K : Symbol}

theorem major_nonneg (i : ℕ) : 0 ≤ major i := by unfold major; positivity

theorem halfBound_nonneg (ha : 0 ≤ A) : 0 ≤ halfBound A :=
  mul_nonneg (by positivity) (tsum_nonneg major_nonneg)

theorem rowBound_nonneg (ha : 0 ≤ A) : 0 ≤ rowBound A :=
  add_nonneg (halfBound_nonneg ha) (halfBound_nonneg ha)

theorem window_nonneg (ha : 0 ≤ A) (i j l : ℕ) : 0 ≤ window A i j l := by
  unfold window
  split
  · exact mul_nonneg ha (decay_pos _).le
  exact le_rfl

theorem window_symm (A : ℝ) (i j l : ℕ) : window A i j l = window A i l j := by
  unfold window
  have he : j ∈ Icc (l-i) (l+i) ↔ l ∈ Icc (j-i) (j+i) := by
    rw [mem_Icc,mem_Icc]; omega
  simp only [he]

theorem window_sum (ha : 0 ≤ A) (s : Finset ℕ) (i l : ℕ) :
    ∑ j ∈ s, window A i j l ≤ 2*A * major i := by
  unfold window
  rw [sum_ite_mem,sum_const,nsmul_eq_mul]
  have hc : ((s ∩ Icc (l-i) (l+i)).card:ℝ) ≤ 2*((i:ℝ)+1) := by
    have hl := card_le_card (inter_subset_right (s₁ := s) (s₂ := Icc (l-i) (l+i)))
    rw [Nat.card_Icc] at hl
    exact_mod_cast (by omega : (s ∩ Icc (l-i) (l+i)).card ≤ 2*(i+1))
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg ha (decay_pos _).le)).trans_eq
    (by unfold decay major; field_simp)

theorem window_total (ha : 0 ≤ A) (s t : Finset ℕ) (l : ℕ) :
    ∑ i ∈ s, ∑ j ∈ t, window A i j l ≤ halfBound A := by
  apply (sum_le_sum (fun i _ => window_sum ha t i l)).trans
  rw [← mul_sum,halfBound]
  exact mul_le_mul_of_nonneg_left
    (summable_major.sum_le_tsum s (fun i _ => major_nonneg i)) (by positivity)

theorem window_column (ha : 0 ≤ A) (s : Finset ℕ) (i j : ℕ) :
    ∑ l ∈ s, window A i j l ≤ halfBound A := by
  simp_rw [window_symm A i j]
  exact (window_sum ha s i j).trans (mul_le_mul_of_nonneg_left
    (summable_major.le_tsum i (fun n _ => major_nonneg n)) (by positivity))

namespace Localized
variable (h : Localized K A)
include h

theorem split (i j l : ℕ) :
    |K i j l| ≤ window A i j l + window A j i l := by
  by_cases hz : K i j l = 0
  · rw [hz,abs_zero]
    exact add_nonneg (window_nonneg h.nonneg _ _ _) (window_nonneg h.nonneg _ _ _)
  obtain ⟨h₀,h₁,h₂⟩ := h.support i j l hz
  apply (h.decay_bound i j l).trans
  rcases le_total i j with he | he
  · apply le_add_of_le_of_nonneg _ (window_nonneg h.nonneg _ _ _)
    have hm : j ∈ Icc (l-i) (l+i) := by rw [mem_Icc]; omega
    rw [window,ite_eq_left hm,min_eq_left he]
  apply le_add_of_nonneg_of_le (window_nonneg h.nonneg _ _ _)
  have hm : i ∈ Icc (l-j) (l+j) := by rw [mem_Icc]; omega
  rw [window,ite_eq_left hm,min_eq_right he]

theorem row (s t : Finset ℕ) (l : ℕ) :
    ∑ e ∈ s ×ˢ t, |K e.1 e.2 l| ≤ rowBound A := by
  rw [sum_product]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => h.split i j l).trans
  simp_rw [sum_add_distrib]
  exact add_le_add (window_total h.nonneg s t l)
    ((sum_comm).trans_le (window_total h.nonneg t s l))

theorem column (s : Finset ℕ) (i j : ℕ) :
    ∑ l ∈ s, |K i j l| ≤ rowBound A := by
  apply (sum_le_sum fun l _ => h.split i j l).trans
  rw [sum_add_distrib]
  exact add_le_add (window_column h.nonneg s i j) (window_column h.nonneg s j i)

end Localized
end Vacuum.Fixed.Zonal

module

public import Vacuum.Fixed.DividedDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of tail bounds through monotone weights

At the finite cutoff n the weights past n are frozen at w n.
Each step adds a nonnegative multiple of the tail at n+1.
The proof does not require summability of the weighted output.
-/

@[expose] public section
noncomputable section
open Finset
namespace Vacuum.Fixed.Zonal.Change

def tail (x : ℕ → ℝ) (n : ℕ) := ∑' i, x (i+n)
def capped (x w : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, w i * x i) + w n * tail x n

variable {x y w : ℕ → ℝ}

theorem tail_step (h : Summable x) (n : ℕ) : tail x n = x n + tail x (n+1) := by
  have he := ((summable_nat_add_iff n).mpr h).tsum_eq_zero_add
  simpa only [tail,Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 n] using he

theorem capped_step (h : Summable x) (w : ℕ → ℝ) (n : ℕ) :
    capped x w (n+1) = capped x w n + (w (n+1)-w n)*tail x (n+1) := by
  unfold capped
  rw [sum_range_succ,tail_step h n]
  ring

theorem weighted_tail (hx : Summable x) (hy : Summable y)
    (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i) (pw : ∀ i, 0 ≤ w i) (mw : Monotone w)
    (hs : Summable fun i => w i * y i) (hb : ∀ n, tail x n ≤ tail y n) (L : Finset ℕ) :
    (∑ i ∈ L, w i * x i) ≤ ∑' i, w i * y i := by
  have hc (n : ℕ) : capped x w n ≤ capped y w n := by
    induction n with
    | zero => simpa [capped] using mul_le_mul_of_nonneg_left (hb 0) (pw 0)
    | succ n ih =>
      rw [capped_step hx,capped_step hy]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (hb _)
        (sub_nonneg.mpr (mw (Nat.le_succ _))))
  obtain ⟨n,hn⟩ := L.exists_nat_subset_range
  apply (sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => mul_nonneg (pw i) (px i))).trans
  apply le_trans _ (le_trans (hc n) _)
  · exact le_add_of_nonneg_right (mul_nonneg (pw _) (tsum_nonneg (fun _ => px _)))
  unfold capped tail
  rw [← hs.sum_add_tsum_nat_add n,← tsum_mul_left]
  exact add_le_add le_rfl (((summable_nat_add_iff n).mpr hy).mul_left (w n) |>.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (mw (Nat.le_add_left _ _)) (py _))
    ((summable_nat_add_iff n).mpr hs))

end Vacuum.Fixed.Zonal.Change

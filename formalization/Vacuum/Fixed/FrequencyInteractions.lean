module

public import Vacuum.Fixed.CurlCoupling
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds at interacting angular frequencies

On a triangle of even modes the scalar gradient contraction
costs one weight on each input. The correction in the second
curl costs at most two weights on the conformal logarithm and
three on the twist potential.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Zonal

variable {i j l : ℕ}

theorem eigen_le (i : ℕ) : eigen i ≤ freq i ^ 2 := by rw [freq_sq]; linarith

theorem eigen_abs (i : ℕ) : |eigen i| ≤ freq i ^ 2 := by
  rw [abs_of_nonneg (eigen_nonneg _)]
  exact eigen_le i

theorem Triangle.flip (h : Triangle i j l) : Triangle j i l :=
  ⟨h.right,h.left,by rw [add_comm]; exact h.output⟩

theorem double_freq (h : l ≤ i+i) : freq l ≤ 2 * freq i := by
  refine (freq_mono h).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (freq_pos _).le)
  rw [mul_pow,freq_sq,freq_sq]
  unfold eigen
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem Triangle.scaled (h : Triangle i j l) (hj : j ≤ i) : freq l ≤ 2 * freq i :=
  double_freq (h.output.trans (Nat.add_le_add_left hj _))

theorem Triangle.index (h : Triangle i j l) : |(i:ℝ) - l| ≤ (j:ℝ) := by
  have ha : (i:ℝ) ≤ j+l := by exact_mod_cast h.left
  have hb : (l:ℝ) ≤ i+j := by exact_mod_cast h.output
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Triangle.gap (h : Triangle i j l) :
    |eigen i - eigen l| ≤ (j:ℝ) * (8*(i:ℝ) + 4*(j:ℝ) + 2) := by
  have he : eigen i - eigen l = ((i:ℝ)-l)*(4*((i:ℝ)+l)+2) := by unfold eigen; ring
  have hl : (l:ℝ) ≤ i+j := by exact_mod_cast h.output
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 4*((i:ℝ)+l)+2)]
  exact mul_le_mul h.index (by linarith) (by positivity) (by positivity)

theorem Triangle.diff_low (h : Triangle i j l) (hj : j ≤ i) :
    |eigen i - eigen l| ≤ 12 * freq i * freq j := by
  have hi : (j:ℝ) ≤ i := by exact_mod_cast hj
  have hu := one_add_le_freq i
  have hv := one_add_le_freq j
  rw [mul_comm _ (freq j)]
  exact h.gap.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (freq_pos _).le)

theorem Triangle.coupling_low (h : Triangle i j l) (hj : j ≤ i) :
    |coupling i j l| ≤ 7 * freq i * freq j := by
  have hg := h.diff_low hj
  have hs : |eigen j| ≤ freq i * freq j := by
    apply (eigen_abs j).trans
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (freq_mono hj) (freq_pos _).le
  rw [coupling,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),add_sub_right_comm]
  have hn := mul_pos (freq_pos i) (freq_pos j)
  exact (abs_add_le _ _).trans (by linarith)

theorem Triangle.coupling_bound (h : Triangle i j l) :
    |coupling i j l| ≤ 7 * freq i * freq j := by
  rcases le_total j i with he | he
  · exact h.coupling_low he
  rw [coupling,add_comm,mul_right_comm]
  exact h.flip.coupling_low he

theorem Triangle.diff_bound (h : Triangle i j l) :
    |eigen i - eigen l| ≤ 12 * freq i * freq j ^ 2 := by
  have hu := one_add_le_freq i
  have hv := one_add_le_freq j
  have hl : 8*(i:ℝ) + 4*(j:ℝ) + 2 ≤ 12*freq i*freq j := by
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv
      (by positivity) (mul_nonneg (by norm_num) (freq_pos _).le))
    nlinarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  rw [pow_two,← mul_assoc,mul_comm _ (freq j)]
  exact h.gap.trans (mul_le_mul (by linarith) hl (by positivity) (freq_pos _).le)

theorem Triangle.correction_bound (h : Triangle i j l) :
    |correction i j l| ≤ 85 * freq i^2 * freq j^3 := by
  have ha := freq_pos i
  have hb := freq_pos j
  unfold correction
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul h.diff_bound h.coupling_bound (abs_nonneg _) (by positivity))
    (mul_le_mul (eigen_abs i) (eigen_abs j) (abs_nonneg _) (sq_nonneg _))).trans
  have hg := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_freq j) (by decide : 2 ≤ 3)) (sq_nonneg (freq i))
  linarith

end Vacuum.Fixed.Zonal

module

public import Vacuum.Repair.Weighted

/-!
# Product estimate with an explicit finite-order constant
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def productCost : ℕ → ℝ → ℝ
  | 0, b => 1 + 2^b
  | m+1, b => (1 + 2^b) + (productCost m (b+1) + productCost m b)

lemma productCost_basic (m : ℕ) (b : ℝ) : 1 + 2^b ≤ productCost m b := by
  induction m generalizing b with
  | zero => exact le_rfl
  | succ m ih =>
    rw [productCost]
    exact le_add_of_nonneg_right (add_nonneg
      (le_trans (by positivity) (ih _)) (le_trans (by positivity) (ih _)))

lemma productCost_pos (m : ℕ) (b : ℝ) : 0 < productCost m b :=
  lt_of_lt_of_le (by positivity) (productCost_basic m b)

namespace Weighted

variable {f g : Scalar} {m : ℕ} {a α b c K L : ℝ}

lemma mul_base (ha : 0 < a) (hb : 0 ≤ b)
    (hf : Weighted m α b a K f) (hg : Weighted m α c a L g) :
    Weighted 0 α (b+c) a ((1+2^b)*K*L) (f*g) := by
  have hk := hf.nonneg
  have hl := hg.nonneg
  apply at_zero (by positivity) (hf.regular.continuous.mul hg.regular.continuous)
  · intro x
    have hr := radius_pos ha x
    rw [Pi.mul_apply, abs_mul]
    apply (mul_le_mul (hf.value x) (hg.value x) (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, neg_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hk (le_add_of_nonneg_right (by positivity))) hl)
      (by positivity)
  intro x y hxy
  have hr := radius_pos ha x
  have hy := radius_pos ha y
  have hh : |f y| ≤ K * (2^b * radius a x ^ (-b)) :=
    (hf.value y).trans (mul_le_mul_of_nonneg_left (radius_pow ha (by linarith) hb) hk)
  change |f x * g x - f y * g y| ≤ _
  rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add
    (mul_le_mul (hf.jump x y hxy) (hg.value x) (abs_nonneg _) (by positivity))
    (mul_le_mul hh (hg.jump x y hxy) (abs_nonneg _) (by positivity))).trans
  have h₁ : radius a x ^ (-(b+α)) * radius a x ^ (-c) =
      radius a x ^ (-(b+c+α)) := by rw [← Real.rpow_add hr]; ring_nf
  have h₂ : radius a x ^ (-b) * radius a x ^ (-(c+α)) =
      radius a x ^ (-(b+c+α)) := by rw [← Real.rpow_add hr]; ring_nf
  apply le_of_eq
  linear_combination K * L * ‖x-y‖^α * h₁ + (2:ℝ)^b * K * L * ‖x-y‖^α * h₂

theorem mul (ha : 0 < a) (hb : 0 ≤ b)
    (hf : Weighted m α b a K f) (hg : Weighted m α c a L g) :
    Weighted m α (b+c) a (productCost m b * K * L) (f*g) := by
  induction m generalizing f g b c with
  | zero => exact mul_base ha hb hf hg
  | succ m ih =>
    have hk := hf.nonneg
    have hl := hg.nonneg
    have hdf := hf.regular.differentiable (by simp)
    have hdg := hg.regular.differentiable (by simp)
    refine succ ((mul_base ha hb hf hg).mono ha (by
      gcongr; exact productCost_basic _ _)) (hdf.mul hdg) ?_
    intro i
    have h₁ := ih (show 0 ≤ b+1 by linarith) (hf.derivative i) (hg.lower (Nat.le_succ m))
    have h₂ := ih hb (hf.lower (Nat.le_succ m)) (hg.derivative i)
    rw [show b+1+c = b+c+1 by ring] at h₁
    rw [← add_assoc b c 1] at h₂
    rw [diff_mul hdf hdg]
    refine (h₁.add h₂).mono ha ?_
    rw [productCost]
    linarith only [show 0 ≤ (1+2^b)*K*L by positivity]

end Weighted
end Vacuum.Repair

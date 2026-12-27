module

public import Vacuum.Fixed.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm of n! times the Legendre polynomial

The raising formula and the Laplace equation give the usual
three-term recurrence. Pair the recurrence in both orders to
obtain the exact normalization from the area of the sphere.
-/

@[expose] public section
noncomputable section
open Polynomial Real Set
namespace Vacuum.Fixed.Zonal

theorem raised_derivative (n : ℕ) :
    derivative (leg (n+1)) = C (n+1:ℝ)^2 * leg n + C (n+1:ℝ) * (X * derivative (leg n)) := by
  rw [leg,derivative_sub,equation,derivative_C_mul,derivative_mul,derivative_X]
  unfold level
  simp only [map_mul,map_add,map_one]
  ring

theorem raised_slope (n : ℕ) (t : ℝ) :
    slope (n+1) t = (n+1:ℝ)^2 * wave n t + (n+1:ℝ) * (t*slope n t) := by
  simp [wave,slope,raised_derivative]

theorem recurrence (n : ℕ) :
    wave (n+2) = fun t => (2*(n:ℝ)+3) * (t * wave (n+1) t) - (n+1:ℝ)^2 * wave n t := by
  funext t
  rw [raise_eval,raised_slope,raise_eval]
  push_cast
  ring

private theorem t_cont (n : ℕ) : ContinuousOn (fun t => t*wave n t) heights :=
  continuousOn_id.mul (wave_cont n)

theorem leading_pair (n : ℕ) :
    pair (wave (n+1)) (wave (n+1)) =
      (2*(n:ℝ)+1) * pair (fun t => t*wave n t) (wave (n+1)) := by
  cases n with
  | zero =>
    have he : (fun t => t*wave 0 t) = wave 1 := by
      funext t; simp [wave,leg]
    rw [he]; norm_num
  | succ n =>
    conv_lhs => arg 1; rw [recurrence]
    rw [pair_sub ((t_cont _).const_mul _) ((wave_cont _).const_mul _) (wave_cont _),
      pair_scale,pair_scale,orthogonal (by omega : n ≠ n+1+1),mul_zero,sub_zero]
    push_cast
    ring

theorem trailing_pair (n : ℕ) :
    (2*(n:ℝ)+3) * pair (fun t => t*wave n t) (wave (n+1)) =
      (n+1:ℝ)^2 * pair (wave n) (wave n) := by
  have hm := orthogonal (by omega : n+2 ≠ n)
  rw [recurrence,pair_sub ((t_cont _).const_mul _) ((wave_cont _).const_mul _) (wave_cont _),
    pair_scale,pair_scale] at hm
  apply Eq.trans _ (sub_eq_zero.mp hm)
  unfold pair
  have he : (fun t => t * wave n t * wave (n+1) t) =
      fun t => t * wave (n+1) t * wave n t := by funext t; ring
  rw [he]

theorem integral_sq (n : ℕ) :
    (2*(n:ℝ)+1) * pair (wave n) (wave n) = 4*π*(n.factorial:ℝ)^2 := by
  induction n with
  | zero => norm_num [wave,leg,pair]; ring
  | succ n ih =>
    rw [leading_pair,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    calc
      _ = (2*(n:ℝ)+1) *
          ((2*(n:ℝ)+3)*pair (fun t => t*wave n t) (wave (n+1))) := by ring
      _ = _ := by rw [trailing_pair]; linear_combination ((n:ℝ)+1)^2 * ih

theorem normalized_size (n : ℕ) : (2*(n:ℝ)+1) * size n ^ 2 = 4*π*(n.factorial:ℝ)^2 := by
  rw [size_sq,integral_sq]

theorem unit_scale_bound (n : ℕ) : (n.factorial:ℝ) ≤ ((n:ℝ)+1)*size n := by
  have hs := size_pos n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have h₁ : 1 ≤ 4*π := by linarith [Real.pi_gt_three]
  calc
    _ ≤ 4*π*(n.factorial:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) h₁
    _ ≤ _ := by
      rw [← normalized_size]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end Vacuum.Fixed.Zonal

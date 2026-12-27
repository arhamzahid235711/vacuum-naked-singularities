module

public import Vacuum.Fixed.ModeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary height derivatives of all orders

These bounds are coarser than angular Sobolev estimates. They
suffice for synthesizing classical axial fields from the high-order
balls, including at the two endpoints of the height interval.
-/

@[expose] public section
noncomputable section
open Polynomial Real Set
namespace Vacuum.Fixed.Zonal

/-- Ordinary derivative of the unnormalized Legendre polynomial. -/
def dleg (n : ℕ) : ℕ → ℝ[X]
  | 0 => leg n
  | j+1 => derivative (dleg n j)

def dmode (n j : ℕ) (t : ℝ) := (size n)⁻¹ * (dleg n j).eval t

@[simp] theorem dmode_zero (n : ℕ) : dmode n 0 = mode n := rfl

theorem dmode_derivative (n j : ℕ) (t : ℝ) :
    HasDerivAt (dmode n j) (dmode n (j+1) t) t :=
  ((dleg n j).hasDerivAt t).const_mul _

theorem dmode_cont (n j : ℕ) : ContinuousOn (dmode n j) heights :=
  fun t _ => (dmode_derivative n j t).continuousAt.continuousWithinAt

theorem derivative_raising (n j : ℕ) :
    dleg (n+1) (j+1) =
      C (n+1:ℝ) * (C (n+1+j:ℝ) * dleg n j + X * dleg n (j+1)) := by
  induction j with
  | zero =>
    simp only [dleg,raised_derivative,Nat.cast_zero,add_zero]
    ring
  | succ j ih =>
    rw [dleg,ih,derivative_C_mul,derivative_add,derivative_C_mul,derivative_mul,derivative_X,
      ← dleg,← dleg]
    simp only [Nat.cast_succ,map_add,map_one]
    ring

theorem derivative_eval (n j : ℕ) (t : ℝ) :
    (dleg (n+1) (j+1)).eval t =
      (n+1:ℝ) * ((n+1+j:ℝ)*(dleg n j).eval t + t * (dleg n (j+1)).eval t) := by
  rw [derivative_raising]
  simp only [eval_mul,eval_C,eval_add,eval_X]

private theorem increase (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    x^(m+1) + ((m:ℝ)+1)*x^m ≤ (x+1)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ (x+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [pow_succ x (m+1),pow_succ x m]
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (pow_nonneg hx m)]

private theorem exponent (n j : ℕ) :
    (n+1+j:ℝ)*((n:ℝ)+1)^(2*j) + ((n:ℝ)+1)^(2*(j+1)) ≤
      ((n:ℝ)+1+1)^(2*(j+1)) := by
  have he := increase ((n:ℝ)+1) (by positivity) (2*j+1)
  rw [show 2*(j+1) = 2*j+1+1 by omega]
  apply le_trans _ he
  rw [add_comm]
  apply add_le_add_right
  rw [pow_succ]
  push_cast
  calc
    _ ≤ ((2*(j:ℝ)+1+1) * ((n:ℝ)+1)) * ((n:ℝ)+1)^(2*j) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j]
    _ = _ := by ring

theorem dleg_zero (j : ℕ) : dleg 0 (j+1) = 0 := by
  induction j with
  | zero => simp [dleg,leg]
  | succ j ih => rw [dleg,ih,derivative_zero]

theorem dleg_bound (n j : ℕ) (t : ℝ) (ht : t ∈ heights) :
    |(dleg n j).eval t| ≤ (n.factorial:ℝ) * ((n:ℝ)+1)^(2*j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [dleg,leg]
    | succ j => simp [dleg_zero]
  | succ n ih =>
    cases j with
    | zero => simpa only [Nat.mul_zero,pow_zero,mul_one] using! wave_bound (n+1) t ht
    | succ j =>
      rw [derivative_eval,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (n+1+j:ℝ))]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih j) (by positivity))
        (mul_le_mul (abs_le.mpr ht) (ih (j+1)) (abs_nonneg _) zero_le_one)) ?_
      rw [one_mul,mul_left_comm _ (n.factorial:ℝ),← mul_add]
      exact mul_le_mul_of_nonneg_left (exponent n j) (by positivity)

theorem dmode_bound (n j : ℕ) (t : ℝ) (ht : t ∈ heights) :
    |dmode n j t| ≤ ((n:ℝ)+1)^(2*j+1) := by
  rw [dmode,abs_mul,abs_of_pos (inv_pos.mpr (size_pos n)),
    inv_mul_le_iff₀ (size_pos n),pow_succ]
  exact (dleg_bound n j t ht).trans
    ((mul_le_mul_of_nonneg_right (unit_scale_bound n) (by positivity)).trans_eq (by ring))

end Vacuum.Fixed.Zonal

module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zonal modes in the height coordinate

For t = −cos θ the spherical Laplacian on an invariant function
is ((1−t²)f')'. We use the unnormalized Legendre polynomial n! Pₙ
and construct it by a first-order raising operator. This avoids an
assumption about the basis or its eigenvalues.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace Vacuum.Fixed.Zonal

def radial : ℝ[X] := 1-X^2

def leg : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => C (n+1:ℝ) * (X * leg n) - radial * derivative (leg n)

def level (n : ℕ) : ℝ := n * (n+1:ℝ)

theorem dradial : derivative radial = -2*X := by
  rw [radial,derivative_sub,derivative_one,derivative_X_pow]
  norm_num
  exact map_ofNat _ _

private theorem raised (n : ℕ)
    (ih : derivative (radial * derivative (leg n)) = -C (level n) * leg n) :
    derivative (leg (n+1)) = C (n+1:ℝ)^2 * leg n + C (n+1:ℝ) * (X * derivative (leg n)) := by
  rw [leg, derivative_sub, ih, derivative_C_mul, derivative_mul, derivative_X]
  unfold level
  simp only [map_mul,map_add,map_one]
  ring

/-- The exact round Laplace equation, including the constant mode. -/
theorem equation (n : ℕ) :
    derivative (radial * derivative (leg n)) = -C (level n) * leg n := by
  induction n with
  | zero => simp [leg,level]
  | succ n ih =>
    rw [raised n ih]
    have he (p q : ℝ[X]) : radial * (p^2 * leg n + p * (X*q)) =
        p^2 * (radial * leg n) + p * (X * (radial*q)) := by ring
    rw [he,derivative_add, ← map_pow, derivative_C_mul, derivative_C_mul, map_pow,
      derivative_mul, dradial, derivative_mul, derivative_X, ih, leg]
    unfold level radial
    simp only [map_add,map_mul,map_one,Nat.cast_add,Nat.cast_one]
    ring

theorem leg_one (n : ℕ) : (leg n).eval 1 = n.factorial := by
  induction n with
  | zero => simp [leg]
  | succ n ih => simp [leg,radial,ih,Nat.factorial_succ]

private theorem xder (p : ℝ[X]) (m : ℕ) :
    (X * derivative p).coeff m = m * p.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem coefficient (n m : ℕ) :
    (leg (n+1)).coeff (m+1) =
      (n + 1 + m:ℝ) * (leg n).coeff m -
      (m + 2:ℝ) * (leg n).coeff (m+2) := by
  rw [leg,radial,sub_mul,one_mul,pow_two,mul_assoc X X,
    coeff_sub,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_X_mul,xder,coeff_derivative]
  push_cast
  ring

private theorem top (n : ℕ) :
    (leg n).coeff n ≠ 0 ∧ ∀ m, n < m → (leg n).coeff m = 0 := by
  induction n with
  | zero => simp [leg,coeff_one]; omega
  | succ n ih =>
    constructor
    · rw [coefficient, ih.2 (n+2) (by omega),mul_zero,sub_zero]
      exact mul_ne_zero (by positivity) ih.1
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [coefficient,ih.2 m (by omega),ih.2 (m+2) (by omega)]; ring

theorem degree_leg (n : ℕ) : (leg n).degree = n := by
  refine degree_eq_of_le_of_coeff_ne_zero ((degree_le_iff_coeff_zero _ _).mpr ?_) (top n).1
  intro m hm
  exact (top n).2 m (by exact_mod_cast hm)

def sequence : Sequence ℝ := ⟨leg,degree_leg⟩

theorem span : Submodule.span ℝ (Set.range leg) = ⊤ :=
  sequence.span (fun n => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (sequence.ne_zero n)))

def wave (n : ℕ) (x : ℝ) := (leg n).eval x
def slope (n : ℕ) (x : ℝ) := (derivative (leg n)).eval x

theorem dwave (n : ℕ) (t : ℝ) : HasDerivAt (wave n) (slope n t) t :=
  (leg n).hasDerivAt t

theorem raise_eval (n : ℕ) (t : ℝ) :
    wave (n+1) t = (n+1:ℝ) * (t * wave n t) - (1-t^2) * slope n t := by
  simp [wave,slope,leg,radial]

theorem parity (n : ℕ) (t : ℝ) : wave n (-t) = (-1:ℝ)^n * wave n t := by
  induction n generalizing t with
  | zero => simp [wave,leg]
  | succ n ih =>
    have he : (wave n ∘ fun t : ℝ => -t) = fun t => (-1:ℝ)^n * wave n t := funext ih
    have hd : HasDerivAt (wave n ∘ fun t : ℝ => -t) (slope n (-t) * -1) t :=
      (dwave n (-t)).comp t (hasDerivAt_id' t).neg
    rw [he] at hd
    have hs := hd.unique ((dwave n t).const_mul ((-1:ℝ)^n))
    rw [raise_eval,raise_eval,ih,pow_succ]
    rw [show slope n (-t) = -((-1:ℝ)^n*slope n t) by linarith]
    ring

theorem level_strict : StrictMono level := by
  intro i j hij
  have h : (i : ℝ) < j := by exact_mod_cast hij
  unfold level
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

end Vacuum.Fixed.Zonal

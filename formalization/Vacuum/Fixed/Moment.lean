module

public import Vacuum.Fixed.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized harmonic coefficients

These are the physical round L² coefficients in the fixed sky,
including the factor 2π from integrating in azimuth.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

def size (n : ℕ) := Real.sqrt (pair (wave n) (wave n))
def mode (n : ℕ) (t : ℝ) := (size n)⁻¹ * wave n t
def moment (f : ℝ → ℝ) (n : ℕ) := pair f (mode n)

theorem size_pos (n : ℕ) : 0 < size n := by
  apply Real.sqrt_pos.mpr
  refine pair_pos (wave_cont n) (x := 1) (by simp [heights]) ?_
  rw [wave,leg_one]
  exact_mod_cast (Nat.factorial_pos n).ne'

theorem size_sq (n : ℕ) : size n ^ 2 = pair (wave n) (wave n) :=
  Real.sq_sqrt (pair_nonneg _)

theorem mode_cont (n : ℕ) : ContinuousOn (mode n) heights :=
  continuousOn_const.mul (wave_cont n)

theorem mode_laplace (n : ℕ) :
    Laplace (mode n) (fun t => (size n)⁻¹ * slope n t) (fun t => -level n * mode n t) := by
  have he : (fun t => -level n * mode n t) = fun t => (size n)⁻¹ * (-level n * wave n t) :=
    funext fun t => mul_left_comm _ _ _
  rw [he]
  exact (wave_laplace n).scale _

theorem unit_norm (n : ℕ) : pair (mode n) (mode n) = 1 := by
  unfold mode
  rw [pair_scale,pair_scale_right,← size_sq]
  have hs := size_pos n
  field_simp

theorem orthonormal {m n : ℕ} (hne : m ≠ n) : pair (mode m) (mode n) = 0 := by
  unfold mode
  rw [pair_scale,pair_scale_right,orthogonal hne,mul_zero,mul_zero]

theorem mode_scale (n : ℕ) : (fun t => size n * mode n t) = wave n :=
  funext fun _ => mul_inv_cancel_left₀ (size_pos n).ne' _

theorem mode_reflect (n : ℕ) : (fun t => mode n (-t)) = fun t => (-1:ℝ)^n * mode n t := by
  funext t
  unfold mode
  rw [parity,mul_left_comm]

variable {f g p w : ℝ → ℝ}

theorem moment_add (hf : ContinuousOn f heights) (hg : ContinuousOn g heights) (n : ℕ) :
    moment (fun t => f t+g t) n = moment f n + moment g n := pair_add hf hg (mode_cont n)

theorem moment_sub (hf : ContinuousOn f heights) (hg : ContinuousOn g heights) (n : ℕ) :
    moment (fun t => f t-g t) n = moment f n - moment g n := pair_sub hf hg (mode_cont n)

theorem moment_scale (a : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    moment (fun t => a*f t) n = a*moment f n := pair_scale _ _ _

theorem moment_zero (n : ℕ) : moment (fun _ => 0) n = 0 := by
  simp [moment,pair]

theorem moment_mode (m n : ℕ) : moment (mode m) n = if m = n then 1 else 0 := by
  split
  next h => subst n; exact unit_norm _
  next h => exact orthonormal h

theorem Laplace.moment_eq (h : Laplace f p w) (n : ℕ) :
    moment w n = -level n * moment f n := by
  unfold moment
  rw [h.selfadjoint (mode_laplace n), pair_scale_right]

theorem moment_odd (h : ∀ x, |x| ≤ 1 → f (-x) = f x) (n : ℕ) :
    moment f (2*n+1) = 0 := by
  have he := pair_reflect (f := f) (g := mode (2*n+1))
  have hh : EqOn (fun x => f (-x)) f heights := fun x hx => h x (abs_le.mpr hx)
  rw [mode_reflect,pair_scale_right,pair_congr hh (g := mode (2*n+1)) (v := mode (2*n+1))
      (fun _ _ => rfl),
    pow_succ,pow_mul] at he
  unfold moment
  norm_num at he
  linarith

end Vacuum.Fixed.Zonal

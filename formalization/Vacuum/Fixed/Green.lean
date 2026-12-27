module

public import Vacuum.Fixed.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Green's identity, without endpoint derivatives

The flux R p vanishes at each pole. Only continuity of p up to the
poles is needed there. This is convenient for the axisymmetric data
of finite regularity in the cut equation.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vacuum.Fixed.Zonal
open Meridian

theorem radius_cont : ContinuousOn R heights :=
  fun x _ => (radius_deriv x).continuousAt.continuousWithinAt

/-- The height derivative p and the round Laplacian w of f. -/
structure Laplace (f p w : ℝ → ℝ) : Prop where
  val : ContinuousOn f heights
  slope : ContinuousOn p heights
  lap : ContinuousOn w heights
  first : ∀ x ∈ strip, HasDerivAt f (p x) x
  second : ∀ x ∈ strip, HasDerivAt (fun t => R t*p t) (w x) x

namespace Laplace
variable {f p w g q v : ℝ → ℝ}

/-- The meridian integration by parts. -/
theorem parts (h : Laplace f p w) (k : Laplace g q v) :
    pair f v = -pair p (fun t => R t*q t) := by
  have hs : ContinuousOn f (uIcc (-1) 1) := by rw [uIcc_of_le ordered]; exact h.val
  have ht : ContinuousOn (fun t => R t*q t) (uIcc (-1) 1) := by
    rw [uIcc_of_le ordered]; exact radius_cont.mul k.slope
  have h₁ : ∀ x ∈ Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1), HasDerivAt f (p x) x := by
    rw [min_eq_left ordered,max_eq_right ordered]; exact h.first
  have h₂ : ∀ x ∈ Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1),
      HasDerivAt (fun t => R t*q t) (v x) x := by
    rw [min_eq_left ordered,max_eq_right ordered]; exact k.second
  have h₃ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hs ht h₁ h₂
    (int_of_cont h.slope) (int_of_cont k.lap)
  unfold pair
  rw [h₃]
  norm_num [R]

theorem selfadjoint (h : Laplace f p w) (k : Laplace g q v) :
    pair w g = pair f v := by
  rw [swap,k.parts h,h.parts k]
  have he : (fun t => q t * (R t * p t)) = fun t => p t * (R t * q t) := by
    funext t; ring
  unfold pair
  rw [he]

theorem energy (h : Laplace f p w) :
    pair f w = -pair p (fun t => R t*p t) := h.parts h

theorem scale (h : Laplace f p w) (a : ℝ) :
    Laplace (fun t => a*f t) (fun t => a*p t) (fun t => a*w t) := by
  refine ⟨continuousOn_const.mul h.val,continuousOn_const.mul h.slope,continuousOn_const.mul h.lap,
    fun x hx => (h.first _ hx).const_mul _,?_⟩
  intro x hx
  have hh : (fun t => R t * (a*p t)) = fun t => a * (R t*p t) := by funext t; ring
  rw [hh]
  exact (h.second _ hx).const_mul _

end Laplace

theorem wave_cont (n : ℕ) : ContinuousOn (wave n) heights :=
  fun x _ => (dwave n x).continuousAt.continuousWithinAt

theorem slope_cont (n : ℕ) : ContinuousOn (slope n) heights :=
  fun x _ => ((Polynomial.derivative (leg n)).hasDerivAt x).continuousAt.continuousWithinAt

theorem wave_laplace (n : ℕ) :
    Laplace (wave n) (slope n) (fun t => -level n * wave n t) := by
  refine ⟨wave_cont n,slope_cont n,continuousOn_const.mul (wave_cont n),
    fun t _ => dwave n t,?_⟩
  intro t _
  have h := (radial * Polynomial.derivative (leg n)).hasDerivAt t
  rw [equation] at h
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_neg,radial,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
    using! h

theorem orthogonal {m n : ℕ} (hne : m ≠ n) : pair (wave m) (wave n) = 0 := by
  have he := (wave_laplace m).selfadjoint (wave_laplace n)
  rw [pair_scale,pair_scale_right] at he
  have hneq : -level m ≠ -level n := fun he =>
    hne (level_strict.injective (neg_injective he))
  exact (mul_eq_zero.mp (show (-level m - -level n)*pair (wave m) (wave n) = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hneq)

end Vacuum.Fixed.Zonal

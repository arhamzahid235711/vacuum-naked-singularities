module

public import Vacuum.Fixed.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two curls on the round sphere

Use height t = −cos θ and azimuth ψ, with orientation dt ∧ dψ.
For the invariant vector b(t) ∂ψ write A for the round curl, D for
the ψ component of the divergence of its trace-free deformation,
and B for the curl of this one-form. The identity B = (Δ+2)A
follows from a first-order flux identity. All fluxes are continuous
to both poles.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vacuum.Fixed.Zonal
open Meridian

structure Twist where
  b : ℝ → ℝ
  b₁ : ℝ → ℝ
  b₂ : ℝ → ℝ
  b₃ : ℝ → ℝ

namespace Twist

variable (z : Twist)

/-- Derivatives on the open height interval, with continuous traces. -/
structure Regular : Prop where
  val : ContinuousOn z.b heights
  one : ContinuousOn z.b₁ heights
  two : ContinuousOn z.b₂ heights
  three : ContinuousOn z.b₃ heights
  d₀ : ∀ t ∈ strip, HasDerivAt z.b (z.b₁ t) t
  d₁ : ∀ t ∈ strip, HasDerivAt z.b₁ (z.b₂ t) t
  d₂ : ∀ t ∈ strip, HasDerivAt z.b₂ (z.b₃ t) t

def A (t : ℝ) := R t * z.b₁ t - 2*t*z.b t
def A₁ (t : ℝ) := R t * z.b₂ t - 4*t*z.b₁ t - 2*z.b t
def D (t : ℝ) := R t ^ 2 * z.b₂ t - 4*t*R t*z.b₁ t
def B (t : ℝ) := R t ^ 2 * z.b₃ t - 8*t*R t*z.b₂ t + (8*t^2-4*R t)*z.b₁ t

/-- The curvature term +2 in the multiplier comes from this identity. -/
theorem flux : (fun t => R t * z.A₁ t) = fun t => z.D t - 2 * (R t*z.b t) := by
  funext t
  unfold A₁ D
  ring

namespace Regular
variable {z : Twist} (h : Regular z)
include h

theorem a_cont : ContinuousOn z.A heights := by
  have h₀ := h.val
  have h₁ := h.one
  have hr := radius_cont
  unfold A
  fun_prop

theorem a₁_cont : ContinuousOn z.A₁ heights := by
  have h₀ := h.val
  have h₁ := h.one
  have h₂ := h.two
  have hr := radius_cont
  unfold A₁
  fun_prop

theorem b_cont : ContinuousOn z.B heights := by
  have h₁ := h.one
  have h₂ := h.two
  have h₃ := h.three
  have hr := radius_cont
  unfold B
  fun_prop

theorem curl (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (fun x => R x * z.b x) (z.A t) t := by
  convert (radius_deriv t).fun_mul (h.d₀ t ht) using 1
  unfold A
  ring

theorem curl_slope (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt z.A (z.A₁ t) t := by
  convert ((radius_deriv t).fun_mul (h.d₁ t ht)).fun_sub
    (((hasDerivAt_id' t).const_mul 2).fun_mul (h.d₀ t ht)) using 1
  · rfl
  unfold A₁
  ring

theorem divergence (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (fun x => R x ^ 2 * z.b₁ x) (z.D t) t := by
  convert ((radius_deriv t).fun_pow 2).fun_mul (h.d₁ t ht) using 1
  unfold D
  norm_num
  ring

theorem deformation (t : ℝ) (ht : t ∈ strip) : HasDerivAt z.D (z.B t) t := by
  have hm := ((hasDerivAt_id' t).const_mul 4).fun_mul (radius_deriv t)
  convert (((radius_deriv t).fun_pow 2).fun_mul (h.d₂ t ht)).fun_sub
    (hm.fun_mul (h.d₁ t ht)) using 1
  · rfl
  unfold B
  norm_num
  ring

theorem laplace : Laplace z.A z.A₁ (fun t => z.B t - 2*z.A t) := by
  refine ⟨h.a_cont,h.a₁_cont,h.b_cont.sub (h.a_cont.const_mul 2),h.curl_slope,?_⟩
  intro t ht
  rw [flux]
  exact (h.deformation t ht).fun_sub ((h.curl t ht).const_mul 2)

theorem multiplier (n : ℕ) : moment z.B n = (2-level n) * moment z.A n := by
  have hm := h.laplace.moment_eq n
  rw [moment_sub h.b_cont (h.a_cont.const_mul 2),moment_scale] at hm
  linarith

theorem mean : moment z.A 0 = 0 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    (show ContinuousOn (fun t => R t*z.b t) heights from radius_cont.mul h.val)
    h.curl (int_of_cont h.a_cont)
  have he (t : ℝ) : mode 0 t = (size 0)⁻¹ := by simp [mode,wave,leg]
  unfold moment pair
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,hi]
  norm_num [R]

theorem deformation_mean : moment z.B 0 = 0 := by
  rw [h.multiplier,h.mean,mul_zero]

end Regular
end Twist
end Vacuum.Fixed.Zonal

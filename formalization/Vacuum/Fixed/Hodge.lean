module

public import Vacuum.Fixed.Parity
public import Vacuum.Fixed.Coordinates
public import Vacuum.Fixed.CurlRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized coexact modes

The coexact modes in this sector have coefficients −∂t Y/√λ
against ∂ψ, with Y a normalized even scalar harmonic of positive
degree. This section computes their actual round norms and curls
and proves the Hodge multiplier at every Sobolev order.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

def degree (i : ℕ) := 2*(i+1)
def root (i : ℕ) := √(eigen (i+1))
def coexact (i : ℕ) (t : ℝ) := -(root i)⁻¹ * ((size (degree i))⁻¹ * slope (degree i) t)
def vectorPair (b c : ℝ → ℝ) := pair b (fun t => R t*c t)
def vectorMoment (b : ℝ → ℝ) (i : ℕ) := vectorPair b (coexact i)

theorem root_pos (i : ℕ) : 0 < root i :=
  Real.sqrt_pos.mpr (by linarith [six_le_eigen_succ i])

theorem root_sq (i : ℕ) : root i ^ 2 = eigen (i+1) := Real.sq_sqrt (eigen_nonneg _)

theorem root_scale (i : ℕ) : curlScale i = root i / freq (i+1) :=
  Real.sqrt_div (eigen_nonneg _) _

theorem coexact_cont (i : ℕ) : ContinuousOn (coexact i) heights :=
  ((slope_cont _).const_mul _).const_mul _

/-- The ψ component is regular at both poles, and odd. -/
theorem coexact_reflects (i : ℕ) : Reflects (-1) (coexact i) := by
  let n := degree i
  have h : Reflects 1 (mode n) := by
    intro x _
    have hp : (-1:ℝ)^n = 1 := by simp [n,degree,pow_mul]
    exact (congrFun (mode_reflect n) x).trans (congrArg (fun a => a*mode n x) hp)
  have he := h.derivative (mode_laplace n).slope (mode_laplace n).first
  intro t ht
  change -(root i)⁻¹ * ((size n)⁻¹*slope n (-t)) = _
  have he' := he t ht
  dsimp only at he'
  rw [he']
  unfold coexact
  dsimp [n]
  ring

theorem coexact_laplace (i : ℕ) :
    Laplace (fun t => -(root i)⁻¹ * mode (degree i) t) (coexact i)
      (fun t => root i * mode (degree i) t) := by
  have he : -(root i)⁻¹ * -level (degree i) = root i := by
    rw [degree,level_even,← root_sq]
    have hp := root_pos i
    field_simp
  have h := (mode_laplace (degree i)).scale (-(root i)⁻¹)
  simp_rw [← mul_assoc (-(root i)⁻¹) (-level (degree i)),he] at h
  exact h

theorem coexact_curl (i : ℕ) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (fun x => R x*coexact i x) (root i*mode (degree i) t) t :=
  (coexact_laplace i).second t ht

theorem coexact_pair (i j : ℕ) : vectorPair (coexact i) (coexact j) =
    if i = j then 1 else 0 := by
  have h := (coexact_laplace i).parts (coexact_laplace j)
  rw [pair_scale,pair_scale_right] at h
  unfold vectorPair
  split
  next he =>
    subst j
    rw [unit_norm,mul_one,neg_mul,inv_mul_cancel₀ (root_pos _).ne'] at h
    exact (neg_injective h).symm
  next he =>
    have hd : degree i ≠ degree j := by unfold degree; omega
    rw [orthonormal hd,mul_zero,mul_zero] at h
    exact neg_eq_zero.mp h.symm

namespace Twist
variable {z : Twist}

/-- Integration by parts converts the actual L² projection of
b ∂ψ onto the coexact vector into the scalar moment of its curl. -/
theorem Regular.hodge (h : z.Regular) (i : ℕ) :
    moment z.A (degree i) = root i * vectorMoment z.b i := by
  let n := degree i
  have hc : ContinuousOn (mode n) (uIcc (-1) 1) := by
    rw [uIcc_of_le ordered]
    exact mode_cont _
  have hd : ContinuousOn (fun t => R t*z.b t) (uIcc (-1) 1) := by
    rw [uIcc_of_le ordered]; exact radius_cont.mul h.val
  have he : Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1) = strip := by
    rw [min_eq_left ordered,max_eq_right ordered]
  have hm := mode_laplace n
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc hd
    (by rw [he]; exact hm.first) (by rw [he]; exact h.curl)
    (int_of_cont hm.slope) (int_of_cont h.a_cont)
  have hk : moment z.A n = -vectorPair z.b (fun t => (size n)⁻¹*slope n t) := by
    rw [moment,swap,vectorPair]
    unfold pair
    rw [hp]
    norm_num [R]
    congr 2
    funext t
    ring
  have hq : vectorMoment z.b i =
      -(root i)⁻¹ * vectorPair z.b (fun t => (size n)⁻¹*slope n t) := by
    unfold vectorMoment vectorPair coexact
    rw [← pair_scale_right]
    apply pair_congr (fun _ _ => rfl)
    intro t _
    dsimp [n]
    ring
  rw [show degree i = n from rfl,hk,hq,neg_mul,mul_neg,mul_inv_cancel_left₀ (root_pos i).ne']

end Twist
end Vacuum.Fixed.Zonal

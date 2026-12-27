module

public import Vacuum.Fixed.GradientProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact bilinear multiplier in the second curl

In the meridian, if φ=f and b=g', the correction equals
(R² f' g'')'. Use the identity
R (R f' g')' = R² f' g'' + R (Δf) g'
before integrating against the test harmonic. This keeps the
cancellation of the third derivatives on f.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal
open Meridian

def gradSlope (i j : ℕ) (t : ℝ) :=
  -eigen i * base i t*diff j t + R t*diff i t*diff₂ j t

theorem gradSlope_cont (i j : ℕ) : ContinuousOn (gradSlope i j) heights :=
  (((mode_cont _).const_mul _).mul (dmode_cont _ _)).add
    ((radius_cont.mul (dmode_cont _ _)).mul (dmode_cont _ _))

theorem grad_derivative (i j : ℕ) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (grad i j) (gradSlope i j t) t :=
  (base_flux _ _ ht).fun_mul (dmode_derivative _ _ _)

theorem grad_flux (i j : ℕ) :
    (fun s => R s*gradSlope i j s) = fun s =>
      diff i s * (R s ^ 2 * diff₂ j s) - eigen i * (base i s * (R s*diff j s)) := by
  funext t
  unfold gradSlope
  ring

theorem grad_laplace (i j : ℕ) :
    Laplace (grad i j) (gradSlope i j)
      (fun t => couplingTerm i j t - eigen i * grad i j t +
        (eigen i*eigen j)*(base i t*base j t)) := by
  refine ⟨grad_cont _ _,gradSlope_cont _ _,
    ((coupling_cont _ _).sub ((grad_cont _ _).const_mul _)).add
      ((factor_cont _ _).const_mul _),grad_derivative _ _,?_⟩
  intro t ht
  rw [grad_flux]
  convert (coupling_deriv i j t ht).fun_sub
    (((base_deriv i t).fun_mul (base_flux j t ht)).const_mul (eigen i)) using 1
  unfold grad
  ring

def correction (i j l : ℕ) := (eigen i-eigen l)*coupling i j l - eigen i*eigen j

theorem coupling_moment (i j l : ℕ) :
    moment (couplingTerm i j) (2*l) = correction i j l * gaunt i j l := by
  have h := (grad_laplace i j).moment_eq (2*l)
  rw [moment_add ((coupling_cont _ _).fun_sub ((grad_cont _ _).const_mul _))
      ((factor_cont _ _).const_mul _),moment_sub (coupling_cont _ _) ((grad_cont _ _).const_mul _),
    moment_scale,moment_scale,level_even,grad_moment] at h
  unfold gaunt at *
  unfold correction
  linarith

end Vacuum.Fixed.Zonal

module

public import Vacuum.Fixed.Gaunt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of the scalar product of two gradients

The spherical product rule fixes the extra multiplier of this
first-order contraction without differentiating any test coefficient.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal
open Meridian

abbrev diff (i : ℕ) := dmode (2*i) 1
abbrev diff₂ (i : ℕ) := dmode (2*i) 2
abbrev diff₃ (i : ℕ) := dmode (2*i) 3

def grad (i j : ℕ) (t : ℝ) := R t * diff i t * diff j t
def coupling (i j l : ℕ) := (eigen i + eigen j - eigen l)/2

theorem base_deriv (i : ℕ) (t : ℝ) : HasDerivAt (base i) (diff i t) t :=
  dmode_derivative _ 0 _

theorem base_flux (i : ℕ) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (fun s => R s*diff i s) (-eigen i * base i t) t := by
  rw [← level_even]
  exact (mode_laplace (2*i)).second t ht

theorem factor_cont (i j : ℕ) : ContinuousOn (fun t => base i t * base j t) heights :=
  (mode_cont _).mul (mode_cont _)

theorem grad_cont (i j : ℕ) : ContinuousOn (grad i j) heights :=
  (radius_cont.mul (dmode_cont _ _)).mul (dmode_cont _ _)

theorem product_laplace (i j : ℕ) :
    Laplace (fun t => base i t*base j t) (fun t => diff i t*base j t + base i t*diff j t)
      (fun t => 2*grad i j t - (eigen i+eigen j)*(base i t*base j t)) := by
  refine ⟨factor_cont _ _,?_,((grad_cont _ _).const_mul _).sub ((factor_cont _ _).const_mul _),
    fun t _ => (base_deriv _ _).fun_mul (base_deriv _ _),?_⟩
  · exact ((dmode_cont _ _).mul (mode_cont _)).add ((mode_cont _).mul (dmode_cont _ _))
  intro t ht
  have he : (fun s => R s*(diff i s*base j s + base i s*diff j s)) =
      fun s => R s*diff i s*base j s + base i s*(R s*diff j s) := by funext s; ring
  rw [he]
  convert ((base_flux i t ht).fun_mul (base_deriv j t)).fun_add
    ((base_deriv i t).fun_mul (base_flux j t ht)) using 1
  unfold grad
  ring

theorem grad_moment (i j l : ℕ) :
    moment (grad i j) (2*l) = coupling i j l * gaunt i j l := by
  have he := (product_laplace i j).moment_eq (2*l)
  rw [moment_sub ((grad_cont _ _).const_mul _) ((factor_cont _ _).const_mul _),
    moment_scale,moment_scale,level_even] at he
  unfold coupling gaunt
  linarith

/-- The twist whose potential is the y-th normalized scalar. -/
def harmonicTwist (i : ℕ) : Twist := ⟨diff i,diff₂ i,diff₃ i,dmode (2*i) 4⟩

theorem harmonic_regular (i : ℕ) : (harmonicTwist i).Regular :=
  ⟨dmode_cont _ _,dmode_cont _ _,dmode_cont _ _,dmode_cont _ _,
    fun _ _ => dmode_derivative _ _ _,fun _ _ => dmode_derivative _ _ _,
    fun _ _ => dmode_derivative _ _ _⟩

/-- The conformal correction before multiplication by 2e⁻²φ. -/
def couplingTerm (i j : ℕ) (t : ℝ) :=
  (diff₂ i t) * R t ^ 2 * diff₂ j t + diff i t*(harmonicTwist j).D t

theorem coupling_cont (i j : ℕ) : ContinuousOn (couplingTerm i j) heights := by
  have h₁ := dmode_cont (2*i) 1
  have h₂ := dmode_cont (2*i) 2
  have h₃ := dmode_cont (2*j) 2
  have h₄ := dmode_cont (2*j) 3
  have hr := radius_cont
  unfold couplingTerm
  dsimp [harmonicTwist,Twist.D,diff,diff₂,diff₃]
  fun_prop

theorem coupling_deriv (i j : ℕ) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (fun s => diff i s * (R s ^ 2 * diff₂ j s)) (couplingTerm i j t) t := by
  have he : HasDerivAt (diff i) (diff₂ i t) t := dmode_derivative _ 1 _
  convert he.fun_mul ((harmonic_regular j).divergence t ht) using 1
  · rfl
  unfold couplingTerm
  rw [mul_assoc]
  rfl

end Vacuum.Fixed.Zonal

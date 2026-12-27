module

public import Vacuum.Geometry.SphericalFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The three coordinate first harmonics and the gradients and rotated
gradients used in the boost and rotation generators.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

structure Direction where
  s : ℝ
  t : ℝ
  z : ℝ

namespace Direction

variable (b : Direction)

def numerator (x : Vec) := b.s*x 2 + b.t*x 3 + b.z

def twist (x : Vec) := x 2*b.t - x 3*b.s

def harmonic (x : Vec) := b.numerator x/factor x - b.z

def grad₁ (x : Vec) := factor x*b.s - x 2*b.numerator x

def grad₂ (x : Vec) := factor x*b.t - x 3*b.numerator x

theorem dot (x : Vec) : x 2*b.grad₁ x + x 3*b.grad₂ x =
    factor x * (b.harmonic x - b.numerator x) := by
  have hf := (factor_pos x).ne'
  unfold grad₁ grad₂ harmonic
  field_simp
  unfold factor numerator
  ring

theorem cross (x : Vec) :
    x 2*b.grad₂ x - x 3*b.grad₁ x = factor x * b.twist x := by
  unfold grad₁ grad₂ twist
  ring

theorem numerator_reg (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n b.numerator x := by unfold numerator; fun_prop

theorem harmonic_reg (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n b.harmonic x := by
  have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
  exact ((b.numerator_reg x n).div hf (factor_pos x).ne').sub contDiffAt_const

theorem grad₁_reg (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n b.grad₁ x := by unfold grad₁ numerator factor; fun_prop

theorem grad₂_reg (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n b.grad₂ x := by unfold grad₂ numerator factor; fun_prop

theorem twist_reg (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n b.twist x := by unfold twist; fun_prop

theorem numerator_diff (x : Vec) : DifferentiableAt ℝ b.numerator x :=
  (b.numerator_reg x 1).differentiableAt one_ne_zero

theorem D_numerator (x a : Vec) :
    D a b.numerator x = b.s*a 2 + b.t*a 3 := by
  have h₁ := (differentiableAt_const b.s).fun_mul (coord_diff x 2)
  have h₂ := (differentiableAt_const b.t).fun_mul (coord_diff x 3)
  unfold numerator
  rw [D_add _ (h₁.fun_add h₂) (differentiableAt_const _),D_add _ h₁ h₂,
    D_product (differentiableAt_const _) (coord_diff x 2),
    D_product (differentiableAt_const _) (coord_diff x 3),D_coord,D_coord]
  simp

theorem D_harmonic (x a : Vec) :
    D a b.harmonic x = (b.grad₁ x*a 2 + b.grad₂ x*a 3)/(factor x)^2 := by
  have he : (fun y => factor y * (b.harmonic y + b.z)) = b.numerator := by
    funext y
    rw [harmonic,sub_add_cancel,mul_div_cancel₀ _ (factor_pos y).ne']
  have hd := congrArg (fun f => D a f x) he
  have hh := (b.harmonic_reg x 1).differentiableAt one_ne_zero
  change D a (fun y => factor y * (b.harmonic y + b.z)) x = D a b.numerator x at hd
  rw [D_product (factor_diff x) (hh.fun_add (differentiableAt_const _)),
    D_add _ hh (differentiableAt_const _),D_const,D_factor,D_numerator,add_zero] at hd
  have hr : factor x * (b.harmonic x+b.z) = b.numerator x := congrFun he x
  apply (eq_div_iff (pow_ne_zero _ (factor_pos x).ne')).mpr
  unfold grad₁ grad₂
  linear_combination factor x * hd - (x 2*a 2+x 3*a 3) * hr

theorem D_grad₁ (x a : Vec) :
    D a b.grad₁ x = -b.numerator x*a 2 - b.twist x*a 3 := by
  have h₁ := (factor_diff x).fun_mul (differentiableAt_const b.s)
  have h₂ := (coord_diff x 2).fun_mul (b.numerator_diff x)
  unfold grad₁
  rw [D_sub _ h₁ h₂,D_product (factor_diff x) (differentiableAt_const _),
    D_product (coord_diff x 2) (b.numerator_diff x),D_factor,D_const,D_coord,D_numerator]
  unfold twist
  ring

theorem D_grad₂ (x a : Vec) :
    D a b.grad₂ x = b.twist x*a 2 - b.numerator x*a 3 := by
  have h₁ := (factor_diff x).fun_mul (differentiableAt_const b.t)
  have h₂ := (coord_diff x 3).fun_mul (b.numerator_diff x)
  unfold grad₂
  rw [D_sub _ h₁ h₂,D_product (factor_diff x) (differentiableAt_const _),
    D_product (coord_diff x 3) (b.numerator_diff x),D_factor,D_const,D_coord,D_numerator]
  unfold twist
  ring

end Direction
end Vacuum.Geometry.Spin.Spherical

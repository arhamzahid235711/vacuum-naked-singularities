module

public import Vacuum.Geometry.SphericalHarmonic
public import Vacuum.Geometry.InfinitesimalFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
All rotations, boosts and dilations of the flat model in signed coordinates.
The lift matrix is specified explicitly in the moving spherical dyad.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Filter
open scoped Topology

def slope (x : Vec) := (x 1 + x 0)/radius x

variable {x : Vec}

theorem slope_reg (hx : x ∈ region) (n : WithTop ℕ∞) : ContDiffAt ℝ n slope x := by
  have hr : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
  exact (((coord 1).contDiff.contDiffAt).add ((coord 0).contDiff.contDiffAt)).div
    hr (radius_pos hx).ne'

theorem D_slope (hx : x ∈ region) (a : Vec) :
    D a slope x = (2*x 1*a 0 - 2*x 0*a 1)/(radius x)^2 := by
  have he : (fun y => radius y * slope y) =ᶠ[𝓝 x] (fun y => y 1 + y 0) :=
    (region_open.eventually_mem hx).mono fun _ hy => mul_div_cancel₀ _ (radius_pos hy).ne'
  have hd := D_congr he a
  have hs := (slope_reg hx 1).differentiableAt one_ne_zero
  rw [D_product (radius_diff x) hs,D_radius,D_add _ (coord_diff x 1) (coord_diff x 0),
    D_coord,D_coord] at hd
  have ht := he.self_of_nhds
  change radius x * slope x = x 1 + x 0 at ht
  apply (eq_div_iff (pow_ne_zero _ (radius_pos hx).ne')).mpr
  unfold radius at *
  linear_combination (x 1-x 0)*hd - (a 1-a 0)*ht

structure Mode where
  dilation : ℝ
  boost : Direction
  rotation : Direction

namespace Mode

variable (m : Mode)

def vector (x : Vec) : Vec :=
  ![x 0 * (m.dilation - m.boost.harmonic x),x 1 * (m.dilation + m.boost.harmonic x),
    slope x * m.boost.grad₁ x - m.rotation.grad₂ x,
    slope x * m.boost.grad₂ x + m.rotation.grad₁ x]

def spin (x : Vec) : Coefficients :=
  ⟨-m.boost.harmonic x,
    2*x 1*m.boost.grad₁ x/(radius x*factor x),2*x 1*m.boost.grad₂ x/(radius x*factor x),
    -2*x 0*m.boost.grad₁ x/(radius x*factor x),-2*x 0*m.boost.grad₂ x/(radius x*factor x),
    slope x*m.boost.twist x-m.rotation.numerator x⟩

def generator : Lie.Generator := ⟨m.vector,fun x => (m.spin x).matrix,m.dilation⟩

theorem vector_reg (hx : x ∈ region) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n m.vector x := by
  have hs := slope_reg hx n
  have hh := m.boost.harmonic_reg x n
  have h₁ := m.boost.grad₁_reg x n
  have h₂ := m.boost.grad₂_reg x n
  have h₃ := m.rotation.grad₁_reg x n
  have h₄ := m.rotation.grad₂_reg x n
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [vector] <;> fun_prop

theorem matrix_reg (hx : x ∈ region) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n m.generator.A x := by
  have hs := slope_reg hx n
  have hh := m.boost.harmonic_reg x n
  have h₁ := m.boost.grad₁_reg x n
  have h₂ := m.boost.grad₂_reg x n
  have h₃ := m.boost.twist_reg x n
  have h₄ := m.rotation.numerator_reg x n
  have hr : ContDiffAt ℝ n radius x := by unfold radius; fun_prop
  have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
  have h₀ := mul_ne_zero (radius_pos hx).ne' (factor_pos x).ne'
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [generator,spin,Coefficients.matrix] <;> fun_prop (disch := assumption)

def derivative (x a : Vec) : Vec :=
  let w := (m.boost.grad₁ x*a 2 + m.boost.grad₂ x*a 3)/(factor x)^2
  let z := (2*x 1*a 0 - 2*x 0*a 1)/(radius x)^2
  ![a 0 * (m.dilation - m.boost.harmonic x) - x 0*w,
    a 1 * (m.dilation + m.boost.harmonic x) + x 1*w,
    z * m.boost.grad₁ x + slope x * (-m.boost.numerator x*a 2 - m.boost.twist x*a 3) -
      (m.rotation.twist x*a 2 - m.rotation.numerator x*a 3),
    z * m.boost.grad₂ x + slope x * (m.boost.twist x*a 2 - m.boost.numerator x*a 3) +
      (-m.rotation.numerator x*a 2 - m.rotation.twist x*a 3)]

theorem D_vector (hx : x ∈ region) (a : Vec) :
    D a m.vector x = m.derivative x a := by
  have hv := (m.vector_reg hx 1).differentiableAt one_ne_zero
  have hs := (slope_reg hx 1).differentiableAt one_ne_zero
  have hh := (m.boost.harmonic_reg x 1).differentiableAt one_ne_zero
  have h₁ := (m.boost.grad₁_reg x 1).differentiableAt one_ne_zero
  have h₂ := (m.boost.grad₂_reg x 1).differentiableAt one_ne_zero
  have h₃ := (m.rotation.grad₁_reg x 1).differentiableAt one_ne_zero
  have h₄ := (m.rotation.grad₂_reg x 1).differentiableAt one_ne_zero
  have hc := differentiableAt_const (x:=x) (𝕜:=ℝ) m.dilation
  funext i
  rw [← D_component _ _ hv]
  fin_cases i <;> simp only [derivative,vector] <;> simp
  · rw [D_product (coord_diff x 0) (hc.fun_sub hh),D_coord,D_sub _ hc hh,D_const,
      Direction.D_harmonic]
    ring
  · rw [D_product (coord_diff x 1) (hc.fun_add hh),D_coord,D_add _ hc hh,D_const,
      Direction.D_harmonic,zero_add]
  · rw [D_sub _ (hs.fun_mul h₁) h₄,D_product hs h₁,D_slope hx,Direction.D_grad₁,
      Direction.D_grad₂,neg_mul]
  · rw [D_add _ (hs.fun_mul h₂) h₃,D_product hs h₂,D_slope hx,Direction.D_grad₁,
      Direction.D_grad₂,neg_mul]

theorem D_speed_vector (hx : x ∈ region) :
    D (m.vector x) speed x = speed x *
      (-slope x*m.boost.numerator x-m.rotation.twist x-m.dilation) := by
  have hh : m.vector x 1 - m.vector x 0 =
      radius x * (m.dilation + slope x*m.boost.harmonic x) := by
    have ht : radius x * slope x = x 1+x 0 := mul_div_cancel₀ _ (radius_pos hx).ne'
    simp only [vector]
    simp
    unfold radius at *
    linear_combination -m.boost.harmonic x*ht
  have hv : x 2*m.vector x 2 + x 3*m.vector x 3 =
      factor x*(slope x*(m.boost.harmonic x-m.boost.numerator x)-m.rotation.twist x) := by
    simp [vector]
    linear_combination slope x*m.boost.dot x - m.rotation.cross x
  rw [D_speed hx,hv,hh]
  apply (div_eq_iff (radius_pos hx).ne').mpr
  linear_combination -(m.dilation+slope x*m.boost.harmonic x+
    (-slope x*m.boost.numerator x-m.rotation.twist x-m.dilation))*radius_speed hx

end Mode
end Vacuum.Geometry.Spin.Spherical

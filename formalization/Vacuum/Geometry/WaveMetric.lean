module

public import Vacuum.Geometry.Curvature
import Mathlib.Tactic.Ring

/-!
A family of actual Lorentzian metrics, with no appeal to a vacuum
solution library. The null wave covector is d(t+z). The profile is C²
and constant in the corresponding raised null direction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Wave

open Set

def ℓ : Covec := coord 0 + coord 3

def beam : Vec := axis 3 - axis 0

theorem ell (a : Vec) : ℓ a = a 0 + a 3 := rfl

@[simp] theorem ell_beam : ℓ beam = 0 := by simp [ell,beam]

@[simp] theorem beam_pair (a : Vec) : minkowski beam a = ℓ a := by
  simp [minkowski_apply,sign,beam,ell,add_comm]

/-- Constant rank-one nilpotent displacement of a vector. -/
def shift (c : ℝ) : Vec →L[ℝ] Vec := ContinuousLinearMap.id ℝ Vec + c • ℓ.smulRight beam

theorem shift_apply (c : ℝ) (a : Vec) : shift c a = a + (c * ℓ a) • beam := by
  simp [shift,smul_smul]

@[simp] theorem ell_shift (c : ℝ) (a : Vec) : ℓ (shift c a) = ℓ a := by
  simp [shift_apply]

theorem shift_comp (d c : ℝ) (a : Vec) :
    shift d (shift c a) = a + ((c + d) * ℓ a) • beam := by
  rw [shift_apply d,ell_shift,shift_apply c,add_mul,add_smul,add_assoc]

def shiftEquiv (c : ℝ) : Vec ≃L[ℝ] Vec where
  toFun := shift c
  invFun := shift (-c)
  map_add' := map_add (shift c)
  map_smul' := map_smul (shift c)
  left_inv a := by simp [shift_comp]
  right_inv a := by simp [shift_comp]
  continuous_toFun := (shift c).continuous
  continuous_invFun := (shift (-c)).continuous

def metric (s : ℝ) : Bilinear := minkowski + s • ℓ.smulRight ℓ

theorem metric_apply (s : ℝ) (a b : Vec) :
    metric s a b = minkowski a b + s * ℓ a * ℓ b := by simp [metric,mul_assoc]

theorem shift_pair (s : ℝ) (a b : Vec) :
    metric s (shift (-s/2) a) (shift (-s/2) b) = minkowski a b := by
  rw [metric_apply,ell_shift,ell_shift,shift_apply,shift_apply]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,beam_pair,
    minkowski_symm a beam,ell_beam]
  ring

structure Profile where
  H : Vec → ℝ
  regular : ∀ x, ContDiffAt ℝ 2 H x
  invariant : ∀ x, D beam H x = 0

namespace Profile

variable (P : Profile)

theorem metric_smooth {n : WithTop ℕ∞} {x : Vec} (h : ContDiffAt ℝ n P.H x) :
    ContDiffAt ℝ n (fun y => metric (P.H y)) x := by
  apply Lorentz.regular_by_eval
  intro a
  apply Lorentz.regular_by_eval
  intro b
  simp only [metric_apply]
  exact contDiffAt_const.add ((h.mul contDiffAt_const).mul contDiffAt_const)

def spacetime : Lorentz where
  domain := univ
  isOpen := isOpen_univ
  g x := metric (P.H x)
  regular x _ := P.metric_smooth (P.regular x)
  tetrad x _ := ⟨shiftEquiv (-(P.H x)/2),shift_pair _⟩

@[simp] theorem inside (x : Vec) : x ∈ P.spacetime.domain := mem_univ _

theorem metric_regular {n : WithTop ℕ∞} {x : Vec} (h : ContDiffAt ℝ n P.H x) :
    ContDiffAt ℝ n P.spacetime.g x :=
  P.metric_smooth h

theorem diff (x : Vec) : DifferentiableAt ℝ P.H x :=
  (P.regular x).differentiableAt (by norm_num)

theorem g_apply (x a b : Vec) :
    P.spacetime.g x a b = minkowski a b + P.H x * ℓ a * ℓ b := metric_apply _ _ _

@[simp] theorem g_beam (x a : Vec) : P.spacetime.g x beam a = ℓ a := by
  simp [P.g_apply]

theorem Dg (x a b c : Vec) : D a P.spacetime.g x b c = D a P.H x * ℓ b * ℓ c := by
  rw [← D_apply₂_const a (P.spacetime.g_diff (P.inside x))]
  simp only [P.g_apply]
  rw [D_add a (differentiableAt_const _) (((P.diff x).fun_mul
    (differentiableAt_const (ℓ b))).fun_mul (differentiableAt_const (ℓ c))),D_const,zero_add]
  unfold D
  rw [fderiv_mul_const ((P.diff x).fun_mul (differentiableAt_const (ℓ b))),
    fderiv_mul_const (P.diff x)]
  simp [mul_comm,mul_left_comm]

def gradient (x : Vec) : Vec := minkowskiSharp (fderiv ℝ P.H x)

@[simp] theorem gradient_pair (x a : Vec) : minkowski (P.gradient x) a = D a P.H x := by
  rw [gradient,minkowski_right]
  rfl

@[simp] theorem ell_gradient (x : Vec) : ℓ (P.gradient x) = 0 := by
  rw [← beam_pair,minkowski_symm,P.gradient_pair,P.invariant]

@[simp] theorem g_gradient (x a : Vec) : P.spacetime.g x (P.gradient x) a = D a P.H x := by
  simp [P.g_apply]

/-- The actual Levi-Civita connection computed by Koszul. -/
theorem connection (x a b : Vec) :
    P.spacetime.Γ x a b =
      ((D a P.H x * ℓ b + D b P.H x * ℓ a)/2) • beam -
      ((ℓ a * ℓ b)/2) • P.gradient x := by
  apply P.spacetime.g_ext (P.inside x)
  intro c
  rw [P.spacetime.koszul (P.inside x),P.Dg,P.Dg,P.Dg]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,P.g_beam,P.g_gradient]
  ring

@[simp] theorem ell_connection (x a b : Vec) : ℓ (P.spacetime.Γ x a b) = 0 := by
  simp [P.connection]

theorem parallel (x u : Vec) : P.spacetime.cov id u (fun _ => beam) x = 0 := by
  simp [Lorentz.cov,P.connection,P.invariant]

end Profile
end Vacuum.Geometry.Wave

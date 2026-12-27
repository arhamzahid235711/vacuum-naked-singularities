module

public import Vacuum.Geometry.WaveMetric
public import Vacuum.Geometry.OperatorCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Derive the vacuum criterion for the entire wave family. Only C²
regularity of the profile and invariance along the beam are used. The
Einstein tensor is computed from coordinate differentiation, rather
than introduced through a reduced ansatz for its nonzero components.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Wave.Profile

variable (P : Profile)

def H₂ (x a b : Vec) : ℝ := D a (fderiv ℝ P.H) x b

def S (x a : Vec) : Vec := minkowskiSharp (D a (fderiv ℝ P.H) x)

theorem diff_dH (x : Vec) : DifferentiableAt ℝ (fderiv ℝ P.H) x :=
  ((P.regular x).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero

theorem H₂_comm (x a b : Vec) : P.H₂ x a b = P.H₂ x b a :=
  (P.regular x).isSymmSndFDerivAt (by norm_num) a b

theorem H₂_beam (x a : Vec) : P.H₂ x a beam = 0 := by
  have he : (fun y => fderiv ℝ P.H y beam) = fun _ => (0:ℝ) := funext P.invariant
  rw [H₂,← D_apply_const a (P.diff_dH x),he,D_const]

theorem S_apply (x a : Vec) (i : Fin 4) : P.S x a i = sign i * P.H₂ x a (axis i) := rfl

theorem S_pair (x a b : Vec) : minkowski (P.S x a) b = P.H₂ x a b := by
  rw [S,minkowski_right]
  rfl

@[simp] theorem ell_S (x a : Vec) : ℓ (P.S x a) = 0 := by
  rw [← beam_pair,minkowski_symm,P.S_pair,P.H₂_beam]

theorem gradient_diff (x : Vec) : DifferentiableAt ℝ P.gradient x :=
  minkowskiSharp.differentiableAt.comp x (P.diff_dH x)

theorem D_gradient (x a : Vec) : D a P.gradient x = P.S x a :=
  DFunLike.congr_fun (minkowskiSharp.hasFDerivAt.comp x (P.diff_dH x).hasFDerivAt).fderiv a

theorem D_connection (x a b c : Vec) :
    D a P.spacetime.Γ x b c =
      ((P.H₂ x a b * ℓ c + P.H₂ x a c * ℓ b)/2) • beam -
      ((ℓ b * ℓ c)/2) • P.S x a := by
  have he (u v : Vec) := (D_diff u (P.regular x)).fun_mul (differentiableAt_const (ℓ v))
  have hs : DifferentiableAt ℝ (fun y => (D b P.H y * ℓ c + D c P.H y * ℓ b) / 2) x := by
    simp only [div_eq_mul_inv]
    exact ((he b c).fun_add (he c b)).fun_mul (differentiableAt_const _)
  rw [← D_apply₂_const a (P.spacetime.Γ_diff (P.inside x))]
  simp only [P.connection]
  rw [D_sub _ (hs.fun_smul (differentiableAt_const beam))
    ((differentiableAt_const (ℓ b*ℓ c/2)).fun_smul (P.gradient_diff x)),
    D_smul _ hs (differentiableAt_const beam),D_smul _ (differentiableAt_const _) (P.gradient_diff x),
    D_const,D_const,P.D_gradient,smul_zero,zero_smul,zero_add,add_zero]
  suffices h : D a (fun y => (D b P.H y * ℓ c + D c P.H y * ℓ b) / 2) x =
      (P.H₂ x a b * ℓ c + P.H₂ x a c * ℓ b)/2 by rw [h]
  have d (u v : Vec) : D a (fun y => D u P.H y * ℓ v) x = P.H₂ x a u * ℓ v := by
    rw [D,fderiv_mul_const (D_diff u (P.regular x)),smul_apply,smul_eq_mul,mul_comm]
    exact congrArg (· * ℓ v) (D_apply_const a (P.diff_dH x) u)
  simp only [div_eq_mul_inv]
  rw [D,fderiv_mul_const ((he b c).fun_add (he c b)),smul_apply,smul_eq_mul,mul_comm]
  have de := D_add a (he b c) (he c b)
  rw [d,d] at de
  exact congrArg (· * (2:ℝ)⁻¹) de

theorem double_connection (x a b c : Vec) :
    P.spacetime.Γ x a (P.spacetime.Γ x b c) =
      (-(ℓ a * ℓ b * ℓ c) * D (P.gradient x) P.H x / 4) • beam := by
  rw [P.connection x a,P.ell_connection,P.connection x b]
  have hk : fderiv ℝ P.H x beam = 0 := P.invariant x
  simp only [D,map_sub,map_smul,smul_eq_mul,hk,mul_zero,zero_add,zero_sub,zero_div,
    zero_smul,sub_zero]
  congr 1
  ring

/-- Every component of R for the wave metric. -/
theorem R_apply (x a b c : Vec) (i : Fin 4) :
    P.spacetime.R x a b c i =
      ((P.H₂ x a c * ℓ b - P.H₂ x b c * ℓ a)/2) * beam i -
      (ℓ c/2) * (ℓ b * P.S x a i - ℓ a * P.S x b i) := by
  rw [Lorentz.R,P.D_connection,P.D_connection,P.double_connection,P.double_connection,
    P.H₂_comm x b a]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem H₂_axis (x a : Vec) : P.H₂ x a (axis 3) = P.H₂ x a (axis 0) := by
  have h := P.H₂_beam x a
  rw [H₂,beam,map_sub] at h
  exact sub_eq_zero.mp h

theorem H₂_time (x : Vec) : P.H₂ x (axis 3) (axis 3) = P.H₂ x (axis 0) (axis 0) := by
  rw [P.H₂_axis,P.H₂_comm x (axis 3),P.H₂_axis]

/-- Ric = −Δ⊥H/2 d(t+z)⊗d(t+z). -/
theorem ricci (x b c : Vec) :
    P.spacetime.ric x b c =
      -(P.H₂ x (axis 1) (axis 1) + P.H₂ x (axis 2) (axis 2))/2 * ℓ b * ℓ c := by
  rw [Lorentz.ric,Fin.sum_univ_four]
  simp only [P.R_apply,P.S_apply,P.H₂_comm x (axis 3) c,P.H₂_comm x (axis 0) c,
    P.H₂_time,P.H₂_axis]
  simp [beam,sign,ell]
  ring

theorem vacuum_iff :
    P.spacetime.IsVacuum ↔ ∀ x, P.H₂ x (axis 1) (axis 1) + P.H₂ x (axis 2) (axis 2) = 0 := by
  constructor
  · intro h x
    have e := h x (P.inside x) (axis 0) (axis 0)
    rw [P.ricci] at e
    simp [ell] at e
    linear_combination -e
  · intro h x _ b c
    rw [P.ricci,h]
    ring

end Vacuum.Geometry.Wave.Profile

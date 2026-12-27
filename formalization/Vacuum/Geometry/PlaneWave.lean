module

public import Vacuum.Geometry.WaveVacuum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
A nonflat vacuum family H=κ²(x²−y²). The signed curvature component
is computed in fixed normalized directions at the origin. Scaling κ
to zero produces the flat member exactly.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.PlaneWave

open Wave

def potential (κ : ℝ) (x : Vec) : ℝ := κ^2 * (x 1 ^ 2 - x 2 ^ 2)

theorem smooth (κ : ℝ) (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (potential κ) x := by unfold potential; fun_prop

theorem D_potential (κ : ℝ) (x a : Vec) :
    D a (potential κ) x = 2*κ^2*(x 1*a 1-x 2*a 2) := by
  have h (i : Fin 4) : DifferentiableAt ℝ (fun y : Vec => y i) x := (coord i).differentiableAt
  have he (i : Fin 4) := (h i).fun_mul (h i)
  unfold potential
  simp only [pow_two]
  rw [D,fderiv_const_mul ((he 1).fun_sub (he 2)),
    fderiv_fun_sub (he 1) (he 2),fderiv_fun_mul (h 1) (h 1),
    fderiv_fun_mul (h 2) (h 2)]
  have hd (i : Fin 4) : fderiv ℝ (fun y : Vec => y i) x a = a i :=
    DFunLike.congr_fun (coord i).hasFDerivAt.fderiv a
  simp only [smul_apply,add_apply,sub_apply,hd,smul_eq_mul]
  ring

def wave (κ : ℝ) : Profile where
  H := potential κ
  regular x := smooth κ x 2
  invariant x := by simp [D_potential,beam]

abbrev space (κ : ℝ) : Lorentz := (wave κ).spacetime

variable (κ : ℝ)

theorem regular (n : WithTop ℕ∞) (x : Vec) : ContDiffAt ℝ n (space κ).g x :=
  (wave κ).metric_regular (smooth κ x n)

theorem hessian (x a b : Vec) :
    (wave κ).H₂ x a b = 2*κ^2*(a 1*b 1-a 2*b 2) := by
  rw [Profile.H₂,← D_apply_const a ((wave κ).diff_dH x)]
  change D a (fun y => D b (potential κ) y) x = _
  simp only [D_potential]
  let f : Covec := (2*κ^2) • (b 1 • coord 1 - b 2 • coord 2)
  have he : (fun y : Vec => 2*κ^2*(y 1*b 1-y 2*b 2)) = f := by
    funext y
    simp [f,mul_comm]
  rw [he,D,f.fderiv]
  simp [f,mul_comm]

theorem vacuum : (space κ).IsVacuum := by
  rw [space,Profile.vacuum_iff]
  intro x
  simp [hessian]

/-- Time-independent profile at the vertex, in the launch tetrad. -/
theorem at_origin (a b : Vec) : (space κ).g 0 a b = minkowski a b := by
  rw [space,Profile.g_apply]
  simp [wave,potential]

def north : Vec := ![1,0,0,1]

theorem tidal (x : Vec) :
    (space κ).rm x (axis 1) north (axis 1) north = -4 * κ^2 := by
  rw [Lorentz.rm,space,Profile.g_apply,minkowski_axis,Profile.R_apply,Profile.S_apply,Profile.S_apply]
  simp [hessian,ell,beam,sign,north]
  ring

theorem nonflat (hk : κ ≠ 0) (x : Vec) :
    (space κ).rm x (axis 1) north (axis 1) north ≠ 0 := by
  rw [tidal]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hk)

/-- Diagonal coordinate acceleration in the two transverse directions. -/
theorem gamma (x a : Vec) (i : Fin 4) :
    (space κ).Γ x a a i =
      (2*κ^2*(x 1*a 1 - x 2*a 2) * ℓ a) * beam i -
      κ^2*(ℓ a)^2*(x 1*axis 1 i-x 2*axis 2 i) := by
  rw [space,Profile.connection]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Profile.gradient,minkowskiSharp_apply]
  change _ - _ * (sign i * D (axis i) (potential κ) x) = _
  change (D a (potential κ) x * ℓ a + D a (potential κ) x * ℓ a)/2 * beam i - _ = _
  rw [D_potential,D_potential]
  fin_cases i <;> simp [sign,beam] <;> ring

end Vacuum.Geometry.PlaneWave

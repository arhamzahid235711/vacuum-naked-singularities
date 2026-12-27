module

public import Vacuum.Geometry.CrossFactor
public import Vacuum.Geometry.TiltFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Integrating away the order-one linear coefficients with r=v-u.
No derivatives of the moving tilt are introduced by these fixed
multipliers. The residual nonlinear factors retain a true small
deviation in each slot.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def radialOne (x : Vec) : ℂ := ↑(radius x)

def radialTwo (x : Vec) := radialOne x * radialOne x

theorem radial_cancel {x : Vec} (hx : x ∈ Calc.patch) : rho x * radialOne x = 1 := by
  simp [rho,polar,radialOne,(radius_pos hx.1).ne']

theorem one_multiplier : Multiplier radialOne rho :=
  ⟨radius_coeff,rho_coeff,fun _ hx => radial_cancel hx⟩

theorem two_multiplier : Multiplier radialTwo (fun x => rho x * rho x) := by
  refine ⟨radius_coeff.mul radius_coeff,rho_coeff.mul rho_coeff,?_⟩
  intro x hx
  rw [radialTwo,mul_mul_mul_comm,radial_cancel hx,one_mul]

variable {x : Vec} {F : Scalar}

theorem radial_diff (x : Vec) : DifferentiableAt ℝ radialOne x :=
  ofRealCLM.differentiableAt.comp _ (radius_diff x)

theorem radial_d (x : Vec) : normal radialOne x = -1 := by
  have he : normal radialOne x = ↑(D (axis 0) radius x) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x (radius_diff x).hasFDerivAt).fderiv _
  rw [he,D_radius]
  simp

theorem radial_once (hx : x ∈ Calc.patch) (hf : DifferentiableAt ℝ F x) :
    normal (fun y => radialOne y * F y) x =
      radialOne x * (normal F x - rho x * F x) := by
  change D (axis 0) _ x = _
  rw [D_product (radial_diff x) hf,show D (axis 0) radialOne x = -1 from radial_d _]
  unfold normal
  linear_combination F x * radial_cancel hx

theorem radial_twice (hx : x ∈ Calc.patch) (hf : DifferentiableAt ℝ F x) :
    normal (fun y => radialTwo y * F y) x =
      radialTwo x * (normal F x - 2 * rho x * F x) := by
  have he : (fun y => radialTwo y * F y) =
      fun y => radialOne y * (radialOne y * F y) := by funext; simp [radialTwo,mul_assoc]
  rw [he,radial_once hx ((radial_diff x).fun_mul hf),radial_once hx hf,radialTwo]
  ring

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}

theorem trace_diff (h : OpticalAt M E x) (hs : Steady f z x) :
    DifferentiableAt ℝ (deltaTrace M E f) x := by
  have ht : DifferentiableAt ℝ (incomingTrace M E) x :=
    (h.scalar_diff 0).congr_of_eventuallyEq (h.optical_near.mono fun _ hy => hy.scalarN_eq.symm)
  exact ht.sub (tiltTrace_diff hs.diff hs.positive)

theorem boost_diff (h : OpticalAt M E x) (hs : Steady f z x) :
    DifferentiableAt ℝ (deltaBoost M E f z) x := by
  have hh (i : Slot) : DifferentiableAt ℝ (boost M E i) x :=
    div_diff (h.rot_diff i 0 1).neg 2
  exact (mk_diff (hh 2) (hh 3)).sub hs.boost_diff

theorem drift_diff (h : OpticalAt M E x) (hs : Steady f z x) (j : Slot) :
    DifferentiableAt ℝ (deltaCoord E f z j) x :=
  (screen_diff h _).sub (mk_diff (hs.coord_diff _ _) (hs.coord_diff _ _))

theorem trace_gap (h : OpticalAt M E x) (f : Vec → ℝ) :
    deltaTrace M E f x = connectionField M E .Bbar x - tiltGap f x := by
  rw [deltaTrace,Pi.sub_apply,show incomingTrace M E x = _ from h.scalarN_eq.symm,trace_entry h,
    tiltGap,Pi.add_apply]
  ring

end Vacuum.Geometry.Spin.Spherical.Round

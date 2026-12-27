module

public import Vacuum.Geometry.CoordinateCartan
public import Vacuum.Geometry.SphericalFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The polar angular connection form is smooth everywhere in the
stereographic coordinates. Verify the matrix Maurer–Cartan equation
for all pairs of spacetime directions, keeping the two vectors free.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

def turn (b x : Vec) := b 2*x 3 - b 3*x 2

def angularNumerator (b : Vec) (i j : Slot) (x : Vec) :=
  (⟨0,-b 2,-b 3,b 2,b 3,turn b x⟩ : Coefficients).matrix i j

def angularRate (b a : Vec) (i j : Slot) :=
  (⟨0,0,0,0,0,turn b a⟩ : Coefficients).matrix i j

def angularForm : ConnectionForm :=
  fun b i j x => angularNumerator b i j x / factor x

theorem turn_diff (b x : Vec) : DifferentiableAt ℝ (turn b) x :=
  ((coord_diff x 3).const_mul _).fun_sub ((coord_diff x 2).const_mul _)

theorem D_turn (b x a : Vec) : D a (turn b) x = turn b a := by
  unfold turn
  rw [D_sub _ ((coord_diff x 3).const_mul _) ((coord_diff x 2).const_mul _),
    D_product (differentiableAt_const _) (coord_diff x 3),
    D_product (differentiableAt_const _) (coord_diff x 2),D_coord,D_coord,D_const,D_const]
  ring

theorem angularNumerator_diff (b : Vec) (i j : Slot) (x : Vec) :
    DifferentiableAt ℝ (angularNumerator b i j) x := by
  unfold angularNumerator
  fin_cases i <;> fin_cases j <;>
    simp [Coefficients.matrix,turn_diff]

theorem angularNumerator_rate (a b x : Vec) (i j : Slot) :
    D a (angularNumerator b i j) x = angularRate b a i j := by
  have hn : D a (fun y => -turn b y) x = -turn b a := by
    simp only [D,fderiv_fun_neg]
    exact congrArg Neg.neg (D_turn b x a)
  unfold angularNumerator
  fin_cases i <;> fin_cases j <;>
    simp [angularRate,Coefficients.matrix,D_turn,hn]

theorem angularForm_diff (b : Vec) (i j : Slot) (x : Vec) :
    DifferentiableAt ℝ (angularForm b i j) x := by
  unfold angularForm
  simp only [div_eq_mul_inv]
  exact (angularNumerator_diff b i j x).fun_mul ((factor_diff x).inv (factor_pos x).ne')

theorem angularForm_rate (a b x : Vec) (i j : Slot) :
    D a (angularForm b i j) x =
      (angularRate b a i j - (x 2*a 2+x 3*a 3)*angularForm b i j x) / factor x := by
  have he : (fun y => factor y * angularForm b i j y) = angularNumerator b i j :=
    funext fun y => mul_div_cancel₀ _ (factor_pos y).ne'
  have hd := congrArg (fun f => D a f x) he
  rw [D_product (factor_diff x) (angularForm_diff b i j x),D_factor,angularNumerator_rate] at hd
  apply (eq_div_iff (factor_pos x).ne').mpr
  linear_combination hd

theorem angular_flat (x a b : Vec) (i j : Slot) : matrixCurvature angularForm a b i j x = 0 := by
  have hf := (factor_pos x).ne'
  simp only [matrixCurvature,matrixDerivative,angularForm_rate,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [angularForm,angularNumerator,angularRate,Coefficients.matrix,turn] <;>
    field_simp <;> unfold factor <;> ring

end Vacuum.Geometry.Spin.Spherical

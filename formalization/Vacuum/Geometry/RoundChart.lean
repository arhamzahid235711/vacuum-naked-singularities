module

public import Vacuum.Geometry.SphericalHarmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The unit round metric in stereographic coordinates. The two real
coefficients of the rotation form are normalized by the orthonormal
screen used by the comparison metric. The curvature is computed
pointwise in the coordinate chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

abbrev Point := Fin 2 → ℝ
abbrev Section := Point → ℂ

def dir (i : Fin 2) : Point := Pi.single i 1

def weight (z : Point) := (1 + z 0^2 + z 1^2)/2

def scale (z : Point) := (weight z)⁻¹

def rotation (i : Fin 2) (z : Point) := scale z * (if i = 0 then z 1 else -z 0)

def place (u v : ℝ) (z : Point) : Vec := ![u,v,z 0,z 1]

variable {z : Point}

theorem weight_pos (z : Point) : 0 < weight z := by unfold weight; positivity

theorem scale_pos (z : Point) : 0 < scale z := inv_pos.mpr (weight_pos z)

@[simp] theorem weight_scale (z : Point) : weight z * scale z = 1 :=
  mul_inv_cancel₀ (weight_pos z).ne'

@[simp] theorem scale_weight (z : Point) : scale z * weight z = 1 :=
  inv_mul_cancel₀ (weight_pos z).ne'

theorem chart_spin (u v : ℝ) (z : Point) :
    factor (place u v z) = weight z ∧
    speed (place u v z)*rotation 0 z = (polar (place u v z)).p ∧
    speed (place u v z)*rotation 1 z = (polar (place u v z)).q := by
  have hh : factor (place u v z) = weight z := rfl
  refine ⟨hh,?_,?_⟩
  · change factor (place u v z) / radius _ * (scale z * z 1) = z 1 / radius _
    rw [hh,← mul_assoc,div_mul_eq_mul_div,weight_scale,one_div,inv_mul_eq_div]
  · change factor (place u v z) / radius _ * (scale z * -z 0) = -z 0 / radius _
    rw [hh,← mul_assoc,div_mul_eq_mul_div,weight_scale,one_div,inv_mul_eq_div]

theorem weight_reg (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n weight z := by
  unfold weight
  fun_prop

theorem scale_reg (z : Point) (n : WithTop ℕ∞) : ContDiffAt ℝ n scale z :=
  (weight_reg z n).inv (weight_pos z).ne'

theorem rotation_reg (i : Fin 2) (z : Point) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (rotation i) z := by
  apply (scale_reg z n).mul
  by_cases hi : i = 0 <;> simp [hi] <;> fun_prop

theorem scale_diff (z : Point) : DifferentiableAt ℝ scale z :=
  (scale_reg _ 1).differentiableAt one_ne_zero

theorem diff_coord (i : Fin 2) (z : Point) : DifferentiableAt ℝ (fun y => y i) z :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).differentiableAt

theorem d_coord (i : Fin 2) (z a : Point) : D a (fun y => y i) z = a i :=
  DFunLike.congr_fun (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).hasFDerivAt.fderiv a

theorem product {𝕂 : Type*} [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂]
    {f g : Point → 𝕂} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Point) :
    D a (fun y => f y * g y) z = D a f z * g z + f z * D a g z := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem d_weight (z a : Point) : D a weight z = z 0*a 0 + z 1*a 1 := by
  have hd (i : Fin 2) := (diff_coord i z).fun_mul (diff_coord i z)
  have he := ((differentiableAt_const (1:ℝ)).fun_add (hd 0)).fun_add (hd 1)
  have hh : weight = fun y => (1+y 0*y 0+y 1*y 1)*(2:ℝ)⁻¹ := by
    simp [weight,funext_iff,sq,div_eq_mul_inv]
  rw [hh,product he (differentiableAt_const _),D_const,
    D_add _ ((differentiableAt_const _).fun_add (hd 0)) (hd 1),
    D_add _ (differentiableAt_const _) (hd 0),D_const,
    product (diff_coord 0 z) (diff_coord 0 z),product (diff_coord 1 z) (diff_coord 1 z),
    d_coord,d_coord]
  ring

theorem d_scale (z a : Point) :
    D a scale z = -scale z ^ 2 * (z 0*a 0 + z 1*a 1) := by
  have hh : (fun y => weight y * scale y) = fun _ => 1 := funext weight_scale
  have he := product ((weight_reg z 1).differentiableAt one_ne_zero) (scale_diff z) a
  rw [hh,D_const,d_weight] at he
  have hp := (weight_pos z).ne'
  unfold scale at he ⊢
  field_simp at he ⊢
  linarith

theorem curvature (z : Point) :
    D (dir 0) (rotation 1) z - D (dir 1) (rotation 0) z = -scale z ^ 2 := by
  have ha : D (dir 0) (fun y : Point => -y 0) z = -1 := by
    change D _ (-(ContinuousLinearMap.proj (R:=ℝ) 0)) z = _
    rw [D,ContinuousLinearMap.fderiv]
    rfl
  change D _ (fun y => scale y * -y 0) z - D _ (fun y => scale y * y 1) z = _
  rw [product (g:=fun y => -y 0) (scale_diff _) (diff_coord 0 z).neg,
    product (scale_diff _) (diff_coord 1 z),d_scale,d_scale,ha,d_coord]
  simp [dir,scale,weight]
  field_simp
  ring

end Vacuum.Geometry.Spin.Spherical.Round

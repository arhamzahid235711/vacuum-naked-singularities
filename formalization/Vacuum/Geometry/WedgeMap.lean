module

public import Vacuum.Geometry.BoxGauss
public import Vacuum.Geometry.SphericalFrame
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Affine moving optical faces. The map (s,v,ω) ↦ (s(a+bv),v,ω)
includes both the signed ratio faces and the time faces t=u+v.
The scale function is allowed to vanish at a v endpoint.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

structure Wedge where
  base : ℝ
  slope : ℝ

namespace Wedge

open Set Filter MeasureTheory Spin Spin.Spherical

def ratio : Wedge := ⟨0,1⟩

def time (t : ℝ) : Wedge := ⟨t,-1⟩

def before (t : ℝ) : Wedge := ⟨-t,1⟩

variable (r : Wedge)

def width (x : Vec) := r.base + r.slope * x 1

def map (x : Vec) : Vec := ![x 0 * r.width x,x 1,x 2,x 3]

def strip (a b : Vec) := r.map '' Icc a b

structure Range (a b : Vec) : Prop where
  ordered : a ≤ b
  positive : ∀ v ∈ Ioo (a 1) (b 1), 0 < r.base + r.slope * v

theorem map_zero (x : Vec) : r.map x 0 = x 0 * r.width x := rfl
theorem map_one (x : Vec) : r.map x 1 = x 1 := rfl

theorem width_diff (x : Vec) : DifferentiableAt ℝ r.width x :=
  (differentiableAt_const _).fun_add ((differentiableAt_const _).fun_mul (coord_diff x 1))

theorem d_width (x d : Vec) : D d r.width x = r.slope * d 1 := by
  unfold width
  rw [D_add _ (differentiableAt_const _) ((differentiableAt_const _).fun_mul (coord_diff x 1)),
    D_product (differentiableAt_const _) (coord_diff x 1),D_const,D_const,D_coord]
  ring

theorem map_diff (x : Vec) : DifferentiableAt ℝ r.map x := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (coord_diff x 0).fun_mul (r.width_diff x)
  · exact coord_diff x 1
  · exact coord_diff x 2
  · exact coord_diff x 3

theorem map_cont : Continuous r.map :=
  continuous_iff_continuousAt.mpr fun x => (r.map_diff x).continuousAt

theorem strip_compact (a b : Vec) : IsCompact (r.strip a b) :=
  isCompact_Icc.image r.map_cont

theorem d_map (x d : Vec) :
    D d r.map x = ![d 0 * r.width x + x 0 * r.slope * d 1,d 1,d 2,d 3] := by
  funext i
  rw [← D_component d i (r.map_diff x)]
  fin_cases i
  · change D d (fun y => y 0 * r.width y) x = _
    rw [D_product (coord_diff x 0) (r.width_diff x),D_coord,r.d_width]
    simp [mul_assoc]
  · exact D_coord x d 1
  · exact D_coord x d 2
  · exact D_coord x d 3

theorem map_det (x : Vec) : (fderiv ℝ r.map x).det = r.width x := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix']
  let A := LinearMap.toMatrix' (fderiv ℝ r.map x).toLinearMap
  have he (i j : Fin 4) : A i j = D (axis j) r.map x i :=
    LinearMap.toMatrix'_apply _ _ _
  have ht : A.IsUpperTriangular := by
    intro i j hij
    rw [he,r.d_map]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  change A.det = _
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [Fin.prod_univ_four,he,r.d_map]

theorem fixed {x : Vec} (hx : x 0 = 0) : r.map x = x := by
  funext i
  fin_cases i <;> simp [map,hx]

theorem injective {x y : Vec} (hx : 0 < r.width x) (he : r.map x = r.map y) : x = y := by
  have h₁ : x 1 = y 1 := congrFun he 1
  have hw : r.width y = r.width x := by simp [width,h₁]
  have h₀ := congrFun he 0
  rw [map_zero,map_zero,hw] at h₀
  funext i
  fin_cases i
  · exact mul_right_cancel₀ hx.ne' h₀
  · exact h₁
  · exact congrFun he 2
  · exact congrFun he 3

end Wedge
end Vacuum.Geometry

module

public import Vacuum.Geometry.WedgeIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The Piola identity in the moving optical coordinates. In particular
the s-flux contains the correction −s b Xᵛ. It is exactly the
ordinary incoming-coordinate flux at the interface s=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Wedge

open Set Spin Spin.Spherical

variable (r : Wedge) (X : Vec → Vec)

def piola (x : Vec) : Vec :=
  ![X (r.map x) 0 - x 0 * r.slope * X (r.map x) 1,
    r.width x * X (r.map x) 1,r.width x * X (r.map x) 2,r.width x * X (r.map x) 3]

theorem piola_zero (x : Vec) :
    r.piola X x 0 = X (r.map x) 0 - x 0 * r.slope * X (r.map x) 1 := rfl

theorem piola_front {x : Vec} (h : x 0 = 0) : r.piola X x 0 = X x 0 := by
  rw [piola_zero,r.fixed h,h]
  ring

variable {X} {x a b : Vec}

theorem piola_cont (h : ContinuousOn X (r.strip a b)) : ContinuousOn (r.piola X) (Icc a b) := by
  have he := h.comp r.map_cont.continuousOn (mapsTo_image r.map (Icc a b))
  have hp (i : Fin 4) : ContinuousOn (fun x => X (r.map x) i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn he
  have hw : ContinuousOn r.width (Icc a b) :=
    fun y _ => (r.width_diff y).continuousAt.continuousWithinAt
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (hp 0).sub (((continuous_apply 0).continuousOn.mul continuousOn_const).mul (hp 1))
  · exact hw.mul (hp 1)
  · exact hw.mul (hp 2)
  · exact hw.mul (hp 3)

theorem piola_diff (h : DifferentiableAt ℝ X (r.map x)) :
    DifferentiableAt ℝ (r.piola X) x := by
  have hp (i : Fin 4) : DifferentiableAt ℝ (fun y => X (r.map y) i) x :=
    differentiableAt_pi.mp (h.comp x (r.map_diff x)) i
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (hp 0).fun_sub (((coord_diff x 0).fun_mul (differentiableAt_const _)).fun_mul (hp 1))
  · exact (r.width_diff x).fun_mul (hp 1)
  · exact (r.width_diff x).fun_mul (hp 2)
  · exact (r.width_diff x).fun_mul (hp 3)

theorem d_horizontal (i : Fin 4) (hi : i ≠ 0) (hj : i ≠ 1) :
    D (axis i) r.map x = axis i := by
  rw [r.d_map]
  fin_cases i <;> try first | exact absurd rfl hi | exact absurd rfl hj
  all_goals funext j; fin_cases j <;> simp

theorem d_first (x : Vec) : D (axis 0) r.map x = r.width x • axis 0 := by
  rw [r.d_map]
  funext j
  fin_cases j <;> simp

theorem d_second (x : Vec) :
    D (axis 1) r.map x = (x 0 * r.slope) • axis 0 + axis 1 := by
  rw [r.d_map]
  funext j
  fin_cases j <;> simp

theorem piola_div (h : DifferentiableAt ℝ X (r.map x)) :
    coordinateDiv (r.piola X) x = r.width x * coordinateDiv X (r.map x) := by
  let F := fun i : Fin 4 => fun y => X (r.map y) i
  have hp (i : Fin 4) : DifferentiableAt ℝ (F i) x :=
    differentiableAt_pi.mp (h.comp x (r.map_diff x)) i
  have hu (i : Fin 4) (d : Vec) :
      D d (F i) x = D (D d r.map x) (fun y => X y i) (r.map x) :=
    D_comp d (differentiableAt_pi.mp h i) (r.map_diff x)
  have ht : DifferentiableAt ℝ (fun y => y 0 * r.slope) x :=
    (coord_diff _ 0).fun_mul (differentiableAt_const _)
  simp only [coordinateDiv,Fin.sum_univ_four]
  change D (axis 0) (fun y => F 0 y - y 0 * r.slope * F 1 y) x +
    D (axis 1) (fun y => r.width y * F 1 y) x +
    D (axis 2) (fun y => r.width y * F 2 y) x +
    D (axis 3) (fun y => r.width y * F 3 y) x = _
  rw [D_sub _ (hp 0) (ht.fun_mul (hp 1)),D_product ht (hp 1),
    D_product (coord_diff _ 0) (differentiableAt_const _),D_coord,D_const,
    D_product (r.width_diff x) (hp 1),D_product (r.width_diff x) (hp 2),
    D_product (r.width_diff x) (hp 3)]
  simp only [hu,r.d_first,r.d_second,r.d_horizontal 2 (by decide) (by decide),
    r.d_horizontal 3 (by decide) (by decide),r.d_width]
  simp [D,map_smul,map_add]
  ring

end Vacuum.Geometry.Wedge

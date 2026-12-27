module

public import Vacuum.Geometry.RoundPullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Round divergence form of the exact horizontal Codazzi equations.
The comparison terms display every coefficient multiplying a
derivative of the trace, twist or shear. In particular the physical
normal drift is retained. The curvature slots are exactly W₁ and W₃.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

variable (M : Lorentz) (E : Tetrad) (a : Slot)

def shear (u v : ℝ) := shapeShear M E a ∘ place u v

def scalar (u v : ℝ) := shapeScalar M E a ∘ place u v

def frameError (x : Vec) :=
  mD (E - field) x (shapeScalar M E a) -
  barMD (E - field) x (shapeShear M E a) -
  2 * (screenSpin M E x - polarSpin x) * shapeShear M E a x

def source (u v : ℝ) (z : Point) :=
  ↑(v-u) * (codazziLower M E a (place u v z) + frameError M E a (place u v z))

variable {M E a} {u v : ℝ} {z : Point} {x : Vec}

theorem divergence_difference (h : OpticalAt M E x) (hv : M.IsVacuum) (ha : Normal a) :
    modelDiv (shapeShear M E a) x =
      mD field x (shapeScalar M E a) + (codazziLower M E a x + frameError M E a x) := by
  have he := h.shape_codazzi hv ha
  unfold modelDiv frameError barMD mD
  unfold horizontalDiv barMD mD at he
  simp only [Pi.sub_apply,D,map_sub] at he ⊢
  linear_combination he

theorem codazzi_point (h : OpticalAt M E (place u v z)) (hv : M.IsVacuum) (ha : Normal a)
    (hu : u < v) :
    lower 2 (shear M E a u v) z =
      raiseScalar (scalar M E a u v) z + source M E a u v z := by
  have hx : place u v z ∈ region := show 0 < v-u from sub_pos.mpr hu
  rw [shear,scalar,model_lower hx (h.shear_diff _),model_raise hx (h.scalar_diff _),
    divergence_difference h hv ha,mul_add]
  rfl

theorem codazzi (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hu : u < v) :
    lower 2 (shear M E a u v) =
      raiseScalar (scalar M E a u v) + source M E a u v :=
  funext fun z => codazzi_point (h z) hv ha hu

theorem shear_identity (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hu : u < v) (hr : admissible 2 (shear M E a u v)) :
    energy 2 (shear M E a u v) + 2*mass (shear M E a u v) =
      mass (raiseScalar (scalar M E a u v) + source M E a u v) := by
  rw [← hodge hr,codazzi h hv ha hu]

end Vacuum.Geometry.Spin.Spherical.Round

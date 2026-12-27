module

public import Vacuum.Global.Sky
public import Vacuum.Geometry.FlatCone

/-!
# Every normalized direction is the centre of a regular sky chart

An explicit spatial reflection moves the centre of the stereographic
chart to any prescribed normalized null vector. This construction
requires no continuous choice of bases on the two-sphere.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global
open Geometry

local notation "η" => Geometry.minkowski

def north : Sky := ⟨FlatCone.sky 0,rfl,FlatCone.light _⟩

namespace Sky

def w (ξ : Sky) : Vec := north.val - ξ.val

def reflect (ξ : Sky) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.id ℝ Vec - (2 / η ξ.w ξ.w) • (η ξ.w).smulRight ξ.w

theorem reflect_apply (ξ : Sky) (v : Vec) :
    ξ.reflect v = v - ((2 / η ξ.w ξ.w) * η ξ.w v) • ξ.w := by
  simp [reflect,smul_smul]

theorem w_zero (ξ : Sky) : ξ.w 0 = 0 := by
  rw [w,Pi.sub_apply,north.property.1,ξ.property.1,sub_self]

theorem w_ne {ξ : Sky} (hw : ξ.w ≠ 0) : η ξ.w ξ.w ≠ 0 := by
  intro he
  have hl := model_norm he.le (ξ.w_zero.symm ▸ le_rfl)
  rw [ξ.w_zero] at hl
  exact hw (norm_le_zero_iff.mp hl)

theorem reflect_time (ξ : Sky) (v : Vec) : ξ.reflect v 0 = v 0 := by
  rw [reflect_apply,Pi.sub_apply,Pi.smul_apply,ξ.w_zero,smul_zero,sub_zero]

theorem reflect_metric (ξ : Sky) (u v : Vec) :
    η (ξ.reflect u) (ξ.reflect v) = η u v := by
  rw [reflect_apply,reflect_apply]
  by_cases hz : ξ.w = 0
  · simp [hz]
  have hn := w_ne hz
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,minkowski_symm u ξ.w]
  field_simp
  ring

theorem reflect_north (ξ : Sky) : ξ.reflect north.val = ξ.val := by
  rw [reflect_apply]
  by_cases hz : ξ.w = 0
  · have he := sub_eq_zero.mp (show north.val - ξ.val = 0 from hz)
    simp [hz,he]
  have hn := w_ne hz
  have he : 2 * η ξ.w north.val = η ξ.w ξ.w := by
    simp [w,north.property.2,ξ.property.2,minkowski_symm ξ.val north.val]
    ring
  rw [div_mul_eq_mul_div,he,div_self hn,one_smul,w]
  abel

def sky (ξ : Sky) (y : Label) : Vec := ξ.reflect (FlatCone.sky y)

theorem sky_time (ξ : Sky) (y : Label) : ξ.sky y 0 = 1 := ξ.reflect_time _

theorem sky_light (ξ : Sky) (y : Label) : η (ξ.sky y) (ξ.sky y) = 0 :=
  (ξ.reflect_metric _ _).trans (FlatCone.light _)

@[simp] theorem sky_center (ξ : Sky) : ξ.sky 0 = ξ.val := ξ.reflect_north

theorem sky_regular (ξ : Sky) (y : Label) : ContDiffAt ℝ 3 ξ.sky y :=
  ξ.reflect.contDiff.contDiffAt.comp y (FlatCone.sky_c3 y)

theorem sky_deriv (ξ : Sky) (b : Label) :
    D b ξ.sky 0 = ξ.reflect (D b FlatCone.sky 0) := by
  change D b (ξ.reflect ∘ FlatCone.sky) 0 = _
  rw [D_comp b ξ.reflect.differentiableAt ((FlatCone.sky_c3 0).differentiableAt (by norm_num)),D,
    ξ.reflect.hasFDerivAt.fderiv]

theorem sky_unit (ξ : Sky) (i j : Fin 2) :
    η (D (FlatCone.basis i) ξ.sky 0) (D (FlatCone.basis j) ξ.sky 0) =
      (1 : Screen) i j := by
  rw [ξ.sky_deriv,ξ.sky_deriv,ξ.reflect_metric]
  exact FlatCone.unit one_pos i j

end Sky
end Vacuum.Global

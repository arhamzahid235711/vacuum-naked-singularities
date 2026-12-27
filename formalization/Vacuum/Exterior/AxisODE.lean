module

public import Vacuum.Exterior.Radius

/-!
# The full affine characteristic equations on the auxiliary ray
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

variable {Y : ℝ} (h : 0 ≤ Y) (M : ODE.Path Y Screen) (g : Screen) (C : ℝ)

def cut (t : ℝ) := rad h M g C t ^ 2 • lift h (shape h M g) t
def expansion (t : ℝ) := 2 * speed h M g C t / rad h M g C t

structure Equations (G : ℝ → Screen) (θ : ℝ → ℝ) : Prop where
  start : G 0 = g
  value : θ 0 = C
  positive : ∀ t ∈ Icc 0 Y, (G t).PosDef
  metric : ∀ t ∈ Icc 0 Y, HasDerivWithinAt G
    (θ t • G t + (2:ℝ) • sym (lift h M t * G t)) (Icc 0 Y) t
  focus : ∀ t ∈ Icc 0 Y, HasDerivWithinAt θ
    (-(θ t)^2/2 - cost (lift h M t) (G t)) (Icc 0 Y) t

namespace Regime
variable {h M g C} (R : Regime h M g C)
include R

theorem base_pos (x : ℝ) : (lift h (shape h M g) x).PosDef :=
  shape_pos h R.metric R.short_shape R.trace _

theorem cut_pos (x : ℝ) : (cut h M g C x).PosDef :=
  (R.base_pos x).smul (pow_pos (R.rad_pos x) _)

theorem expansion_pos (t : ℝ) : 0 < expansion h M g C t :=
  div_pos (mul_pos (by norm_num) (R.speed_pos t)) (R.rad_pos t)

theorem density_cut (t : ℝ) :
    lift h (density h M g) t = cost (lift h M t) (cut h M g C t) := by
  rw [cut,cost_scale _ (R.base_pos t) (pow_pos (R.rad_pos t) 2)]
  exact density_val h R.short_shape R.trace _ _

theorem metric_eq {t : ℝ} (ht : t ∈ Icc 0 Y) :
    HasDerivWithinAt (cut h M g C)
      (expansion h M g C t • cut h M g C t +
       (2:ℝ) • sym (lift h M t * cut h M g C t)) (Icc 0 Y) t := by
  have hF := shape_deriv h (trans g R.metric) R.short_shape ht
  have hd := ((R.dr ht).pow 2).smul hF
  unfold cut expansion
  convert! hd using 1
  rw [smul_smul,Matrix.mul_smul]
  have hp := (R.rad_pos t).ne'
  rw [eq_comm,add_comm,eq_comm]
  congr 1
  · congr 1
    norm_num
    field_simp
  · simp only [sym,Matrix.transpose_smul,← smul_add,smul_smul,Pi.pow_apply]
    congr 1
    ring

theorem expansion_eq {t : ℝ} (ht : t ∈ Icc 0 Y) :
    HasDerivWithinAt (expansion h M g C)
      (-(expansion h M g C t)^2/2 - cost (lift h M t) (cut h M g C t)) (Icc 0 Y) t := by
  rw [← R.density_cut]
  have hp := (R.rad_pos t).ne'
  unfold expansion
  convert! ((R.ds ht).const_mul 2).div (R.dr ht) hp using 1
  field_simp
  ring

theorem exists_cut : Equations h M g C (cut h M g C) (expansion h M g C) := by
  refine ⟨?_,?_,fun t _ => R.cut_pos t,fun _ ht => R.metric_eq ht,fun _ ht => R.expansion_eq ht⟩
  · rw [cut,R.initial_r,one_pow,one_smul,lift_val h _ (⟨0,le_rfl,h⟩ : Icc (0:ℝ) Y),
      shape_initial h R.short_shape]
  · rw [expansion,R.initial_r,R.initial_s]
    ring

end Regime

end Sheet
end Vacuum.Exterior

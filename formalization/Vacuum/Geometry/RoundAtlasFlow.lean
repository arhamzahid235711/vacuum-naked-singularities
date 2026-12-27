module

public import Vacuum.Geometry.RoundAtlas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The generator for axis (s,t,z) transfers to the generator for
(s,−t,−z) in the opposite chart. The phase change of the dyad
obeys the matching spin transformation law.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set Complex Filter
open scoped Topology ComplexConjugate

variable {z : Point}

theorem d_radialSq (a z : Point) :
    D a radialSq z = 2*(z 0*a 0 + z 1*a 1) := by
  have hh : radialSq = fun y => 2*weight y-1 := by
    funext y
    unfold radialSq weight
    ring
  have hd := (weight_reg z 1).differentiableAt one_ne_zero
  rw [hh,D_sub _ ((differentiableAt_const _).fun_mul hd) (differentiableAt_const _),
    product (differentiableAt_const _) hd,D_const,D_const,d_weight]
  ring

theorem d_invert (a : Point) (h : z ∈ punctured) (i : Fin 2) :
    radialSq z * D a invert z i =
      (if i=0 then a 0 else -a 1) - D a radialSq z * invert z i := by
  have hh := (invert_reg h 1).differentiableAt one_ne_zero
  let L := if i = 0 then (ContinuousLinearMap.proj 0 : Point →L[ℝ] ℝ)
    else -(ContinuousLinearMap.proj 1 : Point →L[ℝ] ℝ)
  have he : (fun y => radialSq y * invert y i) =ᶠ[𝓝 z] L := by
    filter_upwards [punctured_open.eventually_mem h] with y hy
    have hp := (show 0 < radialSq y from hy).ne'
    fin_cases i <;> simp [invert,L] <;> field_simp
  have hi := D_congr he a
  have hd : D a (fun y => invert y i) z = D a invert z i :=
    DFunLike.congr_fun ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).hasFDerivAt.comp z
      hh.hasFDerivAt).fderiv _
  rw [product ((radialSq_reg z 1).differentiableAt one_ne_zero)
    (differentiableAt_pi.mp hh i),hd] at hi
  have ht : D a L z = (if i=0 then a 0 else -a 1) := by
    rw [D,ContinuousLinearMap.fderiv]
    fin_cases i <;> rfl
  rw [ht] at hi
  linarith

theorem invert_flow (b : Direction) (h : z ∈ punctured) :
    D (flow b z) invert z = flow (opposite b) (invert z) := by
  have hp := (show 0 < radialSq z from h).ne'
  funext i
  apply mul_left_cancel₀ hp
  rw [d_invert _ h,d_radialSq]
  fin_cases i <;> simp [flow,X,Y,phase,weight,opposite,invert] <;>
    field_simp <;> unfold radialSq <;> ring

def complexMap : Point →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    I • ofRealCLM.comp (ContinuousLinearMap.proj 1)

theorem complex_diff (z : Point) : DifferentiableAt ℝ complexCoord z :=
  complexMap.differentiableAt

theorem unit_diff (h : z ∈ punctured) : DifferentiableAt ℝ unit z := by
  have hc : ContDiffAt ℝ 1 complexCoord z := complexMap.contDiff.contDiffAt
  have hd : ContDiffAt ℝ 1 (fun y => -conj (complexCoord y)) z :=
    (conjCLE.contDiff.contDiffAt.comp z hc).neg
  unfold unit
  simp only [div_eq_mul_inv]
  exact (hd.mul (hc.inv (complexCoord_nonzero h))).differentiableAt one_ne_zero

theorem unit_eq (h : z ∈ punctured) : unit z * complexCoord z = -conj (complexCoord z) :=
  div_mul_cancel₀ _ (complexCoord_nonzero h)

theorem d_unit (h : z ∈ punctured) (a : Point) :
    D a unit z * complexCoord z + unit z * complexCoord a = -conj (complexCoord a) := by
  let L : Point →L[ℝ] ℂ := -(conjCLE.toContinuousLinearMap.comp complexMap)
  have he : (fun y => unit y * complexCoord y) =ᶠ[𝓝 z] L :=
    (punctured_open.eventually_mem h).mono fun _ hy => unit_eq hy
  have hd := D_congr he a
  rw [product (unit_diff h) (complex_diff z)] at hd
  have hc : D a complexCoord z = complexCoord a := DFunLike.congr_fun complexMap.hasFDerivAt.fderiv _
  rw [hc] at hd
  unfold D at hd
  rw [ContinuousLinearMap.fderiv] at hd
  exact hd

theorem unit_flow (b : Direction) (h : z ∈ punctured) :
    D (flow b z) unit z =
      I * (phase b z - (phase (opposite b) (invert z) : ℂ)) * unit z := by
  apply mul_right_cancel₀ (complexCoord_nonzero h)
  rw [mul_assoc (I * _),unit_eq h]
  have hh := d_unit h (flow b z)
  rw [eq_sub_of_add_eq hh]
  unfold unit
  field_simp [complexCoord_nonzero h]
  apply Complex.ext <;>
    simp [complexCoord_eq,phase,opposite,flow,X,Y,weight,invert,mul_re,mul_im] <;>
    field_simp [(show 0 < radialSq z from h).ne'] <;> unfold radialSq <;> ring

end Vacuum.Geometry.Spin.Spherical.Round

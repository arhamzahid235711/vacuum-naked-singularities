module

public import Vacuum.Geometry.FrontExpansion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Shear channel of G5 with the outgoing orientation. The signed
Weyl coefficient is conjugated, and the spin correction has weight
two. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def shearSource (M : Lorentz) (E : Tetrad) (x : Vec) :=
  (lapse M E x - 2*expansion M E x - (2*I)*turnRate M E x) * shear M E x -
    conj (W M E x 4)

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem shear_derivative (h : FrontAt M E x) (hv : M.IsVacuum) :
    D (E 1 x) (shear M E) x =
      (lapse M E x - ↑(trL M E x) - (2*I)*turnRate M E x) * shear M E x -
        conj (W M E x 4) := by
  have h₂ : (2:Slot) ≠ 0 := by decide
  have h₃ : (3:Slot) ≠ 0 := by decide
  have a := h.L_l h₂ h₂
  have b := h.L_l h₂ h₃
  have c := h.L_l h₃ h₂
  have d := h.L_l h₃ h₃
  simp [Spin.projected,h.here.table hv,write,code,table,h.diag,h.skew 1 3 2,
    h.l_symmetric h₃ h₂] at a b c d
  have h₁ := (h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)
  have h₀ := (h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)
  unfold shear shapeShear
  rw [D_mk (div_diff h₁ 2) (div_diff h₀ 2),D_div h₁,D_div h₀,
    D_sub _ (h.rot_diff 2 1 2) (h.rot_diff 3 1 3),
    D_add _ (h.rot_diff 2 1 3) (h.rot_diff 3 1 2)]
  apply Complex.ext <;> simp [mul_re,mul_im,trL,lapse,turnRate,liftReal,h.l_symmetric h₃ h₂]
  · linear_combination a/2 - d/2
  · linear_combination b/2 + c/2

theorem shear_equation (h : FrontAt M E x) (hv : M.IsVacuum)
    (ht : E 1 x 1 = 1) :
    reduced 1 E (shear M E) x = shearSource M E x := by
  rw [← reduced_eq _ _ (h.tangent (by decide)) ht,damped,shearSource,shear_derivative h hv]
  unfold expansion reciprocal
  push_cast
  simp only [div_eq_mul_inv]
  ring

end Vacuum.Geometry.Spin.Spherical.Round.Front

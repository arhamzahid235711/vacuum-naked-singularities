module

public import Vacuum.Geometry.FrontShear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Channel G6. The linear non-affinity gradient cancels in the
actual geometric derivative of the compensated trace gradient.
Every differentiated-shear term still has a second shear factor. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def shearGradient (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ :=
  ⟨D (E 2 x) (shearSquare M E) x,D (E 3 x) (shearSquare M E) x⟩

def gradientSource (M : Lorentz) (E : Tetrad) (x : Vec) :=
  let t := 2 * (expansion M E x + reciprocal x)
  (lapse M E x - 3*expansion M E x - I*turnRate M E x) * gradient M E x -
    shear M E x * conj (gradient M E x) - shearGradient M E x -
    t * (shear M E x * conj (boostPair M E x)) - 2 * shearNorm M E x * boostPair M E x -
    t * conj (W M E x 3)

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem gradient_derivative (h : FrontAt M E x) (hv : M.IsVacuum)
    (hg : ContDiffAt ℝ 3 M.g x) (he : ∀ i, ContDiffAt ℝ 3 (E i) x) :
    D (E 1 x) (gradient M E) x =
      (lapse M E x - 3*↑(trL M E x / 2) - I*turnRate M E x) * gradient M E x -
      shear M E x * conj (gradient M E x) - shearGradient M E x -
      ↑(trL M E x) * (shear M E x * conj (boostPair M E x)) -
      ↑(shearSquare M E x) * boostPair M E x - ↑(trL M E x) * conj (W M E x 3) := by
  have a := h.L_compensated hv hg he (.inl rfl)
  have b := h.L_compensated hv hg he (.inr rfl)
  have hc := h.l_symmetric (by decide : (3:Slot) ≠ 0) (by decide : (2:Slot) ≠ 0)
  simp [projectedOne,h.here.table hv,write,code,table,h.diag,h.skew 1 3 2,hc,
    shearBoost,trL] at a b
  have hd (i : Slot) : DifferentiableAt ℝ (compensated M E i) x :=
    (field_diff (h.trace_regular hg he) (h.diff i)).fun_add
      (h.trace_diff.fun_mul (h.boost_diff i))
  unfold gradient
  rw [D_mk (hd 2) (hd 3)]
  apply Complex.ext <;>
    simp only [mul_re,mul_im,sub_re,sub_im,conj_re,conj_im,ofReal_re,
      ofReal_im] <;>
    simp [lapse,turnRate,liftReal,shear,shapeShear,shearGradient,
      boostPair,trL,hc]
  · linear_combination a
  · linear_combination b

theorem gradient_equation (h : FrontAt M E x) (hv : M.IsVacuum)
    (ht : E 1 x 1 = 1)
    (hg : ContDiffAt ℝ 3 M.g x) (he : ∀ i, ContDiffAt ℝ 3 (E i) x) :
    reduced 2 E (gradient M E) x = gradientSource M E x := by
  rw [← reduced_eq _ _ (h.tangent (by decide)) ht,damped,gradientSource,
    gradient_derivative h hv hg he,shear_square]
  unfold expansion reciprocal
  push_cast
  simp only [div_eq_mul_inv]
  ring

end Vacuum.Geometry.Spin.Spherical.Round.Front

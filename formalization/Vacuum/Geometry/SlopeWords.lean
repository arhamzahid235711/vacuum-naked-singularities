module

public import Vacuum.Geometry.StripFull
public import Vacuum.Geometry.PointCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The squared angular shift measurement is the squared norm of
its complex gradient. The relation between slope, gradient and
front discrepancy has one and the same quadratic remainder in
both directions. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set Filter Complex
open scoped Topology ComplexConjugate

variable {F G : Scalar} {f : Vec → ℝ} {z : Slopes} {x : Vec}
    {n : ℕ} {w : List Slot}

theorem real_word (hf : ContDiffAt ℝ n F x) (he : ∀ᶠ y in 𝓝 x, conj (F y) = F y)
    (hw : w.length ≤ n) : (iter w F x).im = 0 := by
  rw [← conj_eq_iff_im]
  exact (iter_linear conjCLE.toContinuousLinearMap hf hw).symm.trans
    (iter_congr (f:=fun y => conj (F y)) he w)

theorem real_axis (h : ContDiffAt ℝ (↑(n+1:ℕ)) (liftReal f) x)
    (hw : w.length ≤ n) (i : Slot) :
    (iter w (du i (liftReal f)) x).im = 0 := by
  rw [show du i (liftReal f) = iter [i] (liftReal f) by rfl,← iter_append]
  exact real_word h (Eventually.of_forall fun y => conj_ofReal _) (by simp; exact hw)

theorem gradient_energy (h : ContDiffAt ℝ (↑(n+1:ℕ)) (liftReal f) x) :
    sumSq n (slopeGrad f) x = angularSum n (liftReal f) x := by
  rw [angularSum,sumSq,sumSq,sumSq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have ht := (mem_bundle ..).mp hw
  have hh : iter w (fun y => I * du 3 (liftReal f) y) x = I * iter w (du 3 (liftReal f)) x :=
    iter_linear (I • ContinuousLinearMap.id ℝ ℂ) (du_reg h 3) ht
  rw [show slopeGrad f = fun y => du 2 (liftReal f) y + I * du 3 (liftReal f) y from rfl,
    iter_add (du_reg h 2) (contDiffAt_const.mul (du_reg h 3)) ht,hh]
  simp [normSq_apply,real_axis h ht]

def polarSpeed (x : Vec) := rawA x * rho x
def tiltRemainder (f : Vec → ℝ) (x : Vec) := rawA x * (tiltGap f x * slopeGrad f x)

theorem polarSpeed_coeff : Calc.coeff polarSpeed := rawA_coeff.mul rho_coeff

theorem polarSpeed_ne (hx : x ∈ Calc.patch) : polarSpeed x ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (factor_pos x).ne')
    (ofReal_ne_zero.mpr (one_div_ne_zero (radius_pos hx.1).ne'))

theorem polarInverse_coeff : Calc.coeff (fun y => (polarSpeed y)⁻¹) :=
  fun _ h => (polarSpeed_coeff _ h).inv (polarSpeed_ne h)

theorem slope_direct (h : DifferentiableAt ℝ f x) (z : Slopes) :
    slope z x = (tiltC f z x - tiltRemainder f x) + polarSpeed x * slopeGrad f x := by
  rw [tilt_c_eq h,tiltRemainder,polarSpeed,tiltGap,Pi.add_apply]
  ring

theorem slope_inverse (h : DifferentiableAt ℝ f x) (z : Slopes) (hx : x ∈ Calc.patch) :
    slopeGrad f x = (polarSpeed x)⁻¹ * (slope z x - (tiltC f z x - tiltRemainder f x)) := by
  rw [slope_direct h,add_sub_cancel_left,inv_mul_cancel_left₀ (polarSpeed_ne hx)]

end Vacuum.Geometry.Spin.Spherical.Round

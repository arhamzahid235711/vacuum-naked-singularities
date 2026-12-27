module

public import Vacuum.Geometry.TiltSpin
import Mathlib.Tactic.Ring

/-! Exact normal derivatives of the remaining tilted comparison fields. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

variable {x : Vec} {f : Vec → ℝ} {z : Slopes} {g : Scalar}

theorem realTwice_diff (h : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => realTwice (g y)) x :=
  h.fun_add (cnj_diff h)

theorem imaginaryTwice_diff (h : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => imaginaryTwice (g y)) x :=
  h.fun_sub (cnj_diff h)

theorem D_realTwice (h : DifferentiableAt ℝ g x) (a : Vec) :
    D a (fun y => realTwice (g y)) x = realTwice (D a g x) := by
  unfold realTwice
  rw [D_add _ h (cnj_diff h),D_cnj h]

theorem D_imaginaryTwice (h : DifferentiableAt ℝ g x) (a : Vec) :
    D a (fun y => imaginaryTwice (g y)) x = imaginaryTwice (D a g x) := by
  unfold imaginaryTwice
  rw [D_sub _ h (cnj_diff h),D_cnj h]

namespace Steady

variable (h : Steady f z x)
include h

theorem long_diff : DifferentiableAt ℝ (tiltLongitudinal f z) x :=
  ((differentiableAt_const (2 : ℂ)).fun_mul
    (h.slope_diff.fun_mul (cnj_diff h.boost_diff))).fun_add
      (imaginaryTwice_diff (h.slope_diff.fun_mul h.spin_diff))

theorem N_long :
    D (axis 0) (tiltLongitudinal f z) x =
      longProduct (tiltBoost f z x) (tiltSpin f z x) := by
  have ha := h.slope_diff.fun_mul (cnj_diff h.boost_diff)
  have hb := h.slope_diff.fun_mul h.spin_diff
  unfold tiltLongitudinal
  rw [D_add _ ((differentiableAt_const (2 : ℂ)).fun_mul ha) (imaginaryTwice_diff hb),
    D_product (differentiableAt_const (2 : ℂ)) ha,D_const,D_imaginaryTwice hb,
    D_product h.slope_diff h.spin_diff,D_product h.slope_diff (cnj_diff h.boost_diff),
    D_cnj h.boost_diff,h.N_slope,h.N_spin,h.N_boost,tiltBoost_eq]
  simp [longProduct,imaginaryTwice,tiltTrace]
  ring

theorem longCoord_diff (j : Slot) : DifferentiableAt ℝ (tiltLongCoord f z j) x :=
  ((differentiableAt_const _).fun_add (realTwice_diff ((cnj_diff h.slope_diff).fun_mul
    (mk_diff (h.coord_diff 2 _) (h.coord_diff 3 _))))).fun_sub
      (((h.slope_diff.fun_mul (cnj_diff h.slope_diff)).fun_add
        (ofReal_diff (D_diff _ h.regular))).fun_mul (differentiableAt_const _))

theorem N_longCoord (j : Slot) :
    D (axis 0) (tiltLongCoord f z j) x =
      longVelocity (tiltBoost f z x) (tiltLongitudinal f z x)
        (screenCoord (tiltScreen f z) j x) ↑(axis 0 j) := by
  have he : DifferentiableAt ℝ (screenCoord (tiltScreen f z) j) x :=
    mk_diff (h.coord_diff 2 _) (h.coord_diff 3 _)
  have ha := (cnj_diff h.slope_diff).fun_mul he
  have hb := h.slope_diff.fun_mul (cnj_diff h.slope_diff)
  have hv := D_diff (axis 1) h.regular
  have hs := hb.fun_add (ofReal_diff hv)
  have hd : D (axis 0) (D (axis 1) f) x = 0 := by
    rw [D_swap _ _ h.regular,D_congr h.fixed,D_const]
  unfold tiltLongCoord
  rw [D_sub _ ((differentiableAt_const _).fun_add (realTwice_diff ha))
      (hs.fun_mul (differentiableAt_const _)),
    D_add _ (differentiableAt_const _) (realTwice_diff ha),D_const,D_realTwice ha,
    D_product hs (differentiableAt_const _),D_const,D_add _ hb (ofReal_diff hv),
    D_ofReal hv,hd,D_product h.slope_diff (cnj_diff h.slope_diff),
    D_product (cnj_diff h.slope_diff) he,D_cnj h.slope_diff,h.N_slope,h.N_screen]
  simp [longVelocity,realTwice,tiltLongitudinal,imaginaryTwice,tiltBoost_eq,tiltTrace]
  rw [map_ofNat]
  ring

end Steady
end Vacuum.Geometry.Spin.Spherical.Round

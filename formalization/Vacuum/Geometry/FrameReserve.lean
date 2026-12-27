module

public import Vacuum.Geometry.FrameModels

/-! Qualitative domains for the four remaining families of frame transports. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set Complex
open scoped ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ} {z : Slopes} {n : ℕ}
  {S : Set Vec} {e B : ℝ} {g : Scalar}

theorem regular_cnj (hg : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => conj (g y)) x :=
  conjCLE.contDiff.contDiffAt.comp _ hg

theorem regular_realTwice (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => realTwice (g y)) x := hg.add (regular_cnj hg)

theorem regular_imaginaryTwice (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => imaginaryTwice (g y)) x := hg.sub (regular_cnj hg)

theorem connection_regular (h : Reserve M E n x) (i j k : Slot) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (rot M E i j k) x := by
  have hg := h.metric.of_le (Nat.cast_le.mpr (show n+2 ≤ n+3 by omega))
  have he := h.tetrad
  simp only [Nat.cast_succ] at he hg ⊢
  exact rot_regular h.here.inside hg he i j k

theorem longitudinal_regular (h : Reserve M E n x) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (longitudinal M E) x :=
  mk_regular ((connection_regular h 1 0 1).neg.div_const 2) (connection_regular h 1 2 3)

namespace TiltFrame

variable (h : TiltFrame n f z x)
include h

theorem spin (hx : x ∈ Calc.patch) : ContDiffAt ℝ n (tiltSpin f z) x :=
  (h.trace.of_le (Nat.cast_le.mpr (Nat.le_succ n))).mul
    ((regular_cnj h.slope_reg).sub ((spinNumerator_coeff _ hx).of_le (by simp)))

theorem screen (j : Slot) : ContDiffAt ℝ n (screenCoord (tiltScreen f z) j) x := by
  rw [show screenCoord (tiltScreen f z) j = _ from funext (tilt_screen_eq f z j)]
  exact (contDiffAt_const.mul h.c_regular).sub (contDiffAt_const.mul
    ((raw_coeff 0 0 x n).1.mul (h.trace.of_le (Nat.cast_le.mpr (Nat.le_succ n)))))

theorem longitudinal_model (hx : x ∈ Calc.patch) : ContDiffAt ℝ n (tiltLongitudinal f z) x :=
  (contDiffAt_const.mul (h.slope_reg.mul (regular_cnj h.boost))).add
    (regular_imaginaryTwice (h.slope_reg.mul (h.spin hx)))

theorem shift_model (j : Slot) : ContDiffAt ℝ n (tiltLongCoord f z j) x := by
  have hd : ContDiffAt ℝ n (fun y => (↑(D (axis 1) f y) : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp _ (D_regular _ h.shift (by simp))
  exact (contDiffAt_const.add
    (regular_realTwice ((regular_cnj h.slope_reg).mul (h.screen j)))).sub
    (((h.slope_reg.mul (regular_cnj h.slope_reg)).add hd).mul contDiffAt_const)

theorem delta_long (hr : Reserve M E n x) : ContDiffAt ℝ n (deltaLong M E f z) x :=
  ((longitudinal_regular hr).of_le (Nat.cast_le.mpr (Nat.le_succ _))).sub
    (h.longitudinal_model hr.patch_mem)

end TiltFrame

namespace StepBudget

variable (h : StepBudget n M E f z S e B)
include h

theorem spin_domain : RayDomain n S (deltaSpin M E f z) := by
  apply h.ray
  intro x hx
  have hr := connection_regular (h.reserve hx)
  exact (mk_regular (hr 3 2 3) (hr 2 2 3)).sub
    ((h.tilt_reserve x hx).spin (h.reserve hx).patch_mem)

theorem coord_domain (j : Slot) : RayDomain n S (deltaCoord E f z j) := by
  apply h.ray
  intro x hx
  have he (i : Slot) := contDiffAt_pi.mp
    (((h.reserve hx).tetrad i).of_le (Nat.cast_le.mpr (Nat.le_succ (n+1)))) j
  exact (mk_regular (he 2) (he 3)).sub ((h.tilt_reserve x hx).screen _)

theorem long_domain : RayDomain n S (deltaLong M E f z) :=
  h.ray fun x hx => (h.tilt_reserve x hx).delta_long (h.higher x hx)

theorem shift_domain (j : Slot) : RayDomain n S (deltaLongCoord E f z j) := by
  apply h.ray
  intro x hx
  have he := contDiffAt_pi.mp
    (((h.reserve hx).tetrad 1).of_le (Nat.cast_le.mpr (Nat.le_succ (n+1)))) j
  exact (ofRealCLM.contDiff.contDiffAt.comp x he).sub ((h.tilt_reserve x hx).shift_model _)

end StepBudget
end Vacuum.Geometry.Spin.Spherical.Round

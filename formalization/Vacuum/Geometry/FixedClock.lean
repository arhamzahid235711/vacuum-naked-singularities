module

public import Vacuum.Geometry.FixedPrice
public import Vacuum.Geometry.FrontGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual mixed quantity whose first two entries reduce on the
null front to the derivative of the moving origin and the discrepancy
of its angular gradient with the tilt. The last entry is the optical
nonaffinity, without the linear skew rotation of the tilted frame. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {x : Vec} {n : ℕ}

def clockPlus (E : Tetrad) (f : Vec → ℝ) (z : Slopes) :=
  deltaLongCoord E f z 0 + clockQuadratic f z

def clockSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  sumSq n (clockPlus E f z) x + sumSq n (deltaCoord E f z 0) x +
    sumSq n (liftReal (kappa M E)) x

def frontClock (n : ℕ) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  sumSq n (liftReal (D (axis 1) f)) x + sumSq n (tiltC f z) x

theorem clock_value (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    clockPlus E f z x = longitudinalCoord E 0 x + liftReal (D (axis 1) f) x := by
  rw [clockPlus,Pi.add_apply,deltaLongCoord,Pi.sub_apply,tilt_vertical,clockQuadratic,liftReal]
  ring

theorem tilt_kappa (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) :
    liftReal (kappa M E) = fun x => -↑((deltaLong M E f z x + boostQuadratic f z x).re) := by
  funext x
  simp [deltaLong,tiltLongitudinal,boostQuadratic,imaginaryTwice,liftReal,longitudinal,kappa]

theorem real_projection {F : Scalar} (hf : ContDiffAt ℝ n F x) :
    sumSq n (fun y => -↑(F y).re) x ≤ sumSq n F x := by
  apply Finset.sum_le_sum
  intro I hI
  have he : iter I (fun y => -(↑(F y).re : ℂ)) x = -(↑(iter I F x).re : ℂ) :=
    iter_linear (-(ofRealCLM.comp reCLM)) hf ((mem_bundle _ _).mp hI)
  rw [he,normSq_neg,normSq_ofReal,normSq_apply]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem TiltFrame.clock_reg (h : TiltFrame n f z x) :
    ContDiffAt ℝ n (clockQuadratic f z) x :=
  (regular_realTwice ((regular_cnj h.slope_reg).mul h.c_regular)).sub
    (h.slope_reg.mul (regular_cnj h.slope_reg))

theorem TiltFrame.boost_reg (h : TiltFrame n f z x) :
    ContDiffAt ℝ n (boostQuadratic f z) x :=
  contDiffAt_const.mul (h.slope_reg.mul (regular_cnj h.boost))

theorem clock_upper (h : TiltFrame n f z x)
    (ha : ContDiffAt ℝ n (deltaLongCoord E f z 0) x)
    (hb : ContDiffAt ℝ n (deltaLong M E f z) x) :
    clockSize n M E f z x ≤
      2 * (sumSq n (deltaLongCoord E f z 0) x + sumSq n (deltaLong M E f z) x) +
      sumSq n (deltaCoord E f z 0) x +
      2 * (sumSq n (clockQuadratic f z) x + sumSq n (boostQuadratic f z) x) := by
  have hc : sumSq n (clockPlus E f z) x ≤
      2 * sumSq n (deltaLongCoord E f z 0) x + 2 * sumSq n (clockQuadratic f z) x :=
    sumSq_add ha h.clock_reg
  have hd : sumSq n (liftReal (kappa M E)) x ≤
      2 * sumSq n (deltaLong M E f z) x + 2 * sumSq n (boostQuadratic f z) x := by
    rw [tilt_kappa M E f z]
    exact (real_projection (hb.add h.boost_reg)).trans (sumSq_add hb h.boost_reg)
  unfold clockSize
  linarith only [hc,hd]

end Vacuum.Geometry.Spin.Spherical.Round

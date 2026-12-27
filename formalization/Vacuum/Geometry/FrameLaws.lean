module

public import Vacuum.Geometry.TiltLong
import Mathlib.Tactic.Ring

/-!
Transport the remaining frame variables. Split off the polar
screen connection and the polar angular coordinate frame on
both sides. The order-one polar factors then multiply differences,
including the unweighted incoming shear from angular recovery.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def spinPart (M : Lorentz) (E : Tetrad) := screenSpin M E - polarSpin
def spinModel (f : Vec → ℝ) (z : Slopes) := tiltSpin f z - polarSpin
def coordPart (E : Tetrad) (j : Slot) := screenCoord E j - screenCoord field j
def coordModel (f : Vec → ℝ) (z : Slopes) (j : Slot) :=
  screenCoord (tiltScreen f z) j - screenCoord field j

def spinForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  conj (W M E x 1) - connectionField M E .Bbar x * spinPart M E x +
    conj (Bm M E x) * conj (spinPart M E x) + tiltGap f x * spinModel f z x -
    polarSpin x * deltaTrace M E f x + conj (polarSpin x * Bm M E x)

def coordForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :=
  tiltGap f x * coordModel f z j x - connectionField M E .Bbar x * coordPart E j x -
    Bm M E x * conj (coordPart E j x) - screenCoord field j x * deltaTrace M E f x -
    conj (screenCoord field j x) * Bm M E x - ↑(axis 0 j) * deltaBoost M E f z x

def longForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  2 * conj (W M E x 2) + longProduct (boostPair M E x) (spinPart M E x) -
    longProduct (tiltBoost f z x) (spinModel f z x) +
    imaginaryTwice (polarSpin x * deltaBoost M E f z x)

def longCoordForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :=
  realTwice (conj (boostPair M E x) * coordPart E j x) -
    realTwice (conj (tiltBoost f z x) * coordModel f z j x) +
    realTwice (screenCoord field j x * conj (deltaBoost M E f z x)) -
    (1/2 * ↑(axis 0 j)) * realTwice (deltaLong M E f z x)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ} {z : Slopes}

theorem screenSpin_diff (h : OpticalAt M E x) : DifferentiableAt ℝ (screenSpin M E) x :=
  mk_diff (h.rot_diff 3 2 3) (h.rot_diff 2 2 3)

theorem N_delta_spin (h : OpticalAt M E x) (hv : M.IsVacuum) (hu : E 0 x = axis 0)
    (hx : x ∈ Calc.patch) (hs : Steady f z x) :
    normal (fun y => radialOne y * deltaSpin M E f z y) x =
      radialOne x * spinForce M E f z x := by
  have hd : DifferentiableAt ℝ (deltaSpin M E f z) x := (screenSpin_diff h).sub hs.spin_diff
  have hh : normal (deltaSpin M E f z) x =
      D (E 0 x) (screenSpin M E) x - D (axis 0) (tiltSpin f z) x := by
    rw [hu]
    exact D_sub _ (screenSpin_diff h) hs.spin_diff
  rw [radial_once hx hd,hh,N_spin h hv,hs.N_spin,spinForce,trace_gap h,trace_entry h]
  simp only [deltaSpin,spinPart,spinModel,tiltGap,Pi.sub_apply,Pi.add_apply,map_sub,map_mul]
  ring

theorem N_delta_angular (h : OpticalAt M E x) (hu : E 0 =ᶠ[𝓝 x] fun _ => axis 0)
    (hx : x ∈ Calc.patch) (hs : Steady f z x) (j : Slot) :
    normal (fun y => radialOne y * deltaCoord E f z j y) x =
      radialOne x * coordForce M E f z j x := by
  rw [radial_once hx (drift_diff h hs j),normal,N_delta_coord h hu hs,coordForce,
    trace_gap h,trace_entry h]
  simp only [deltaCoord,coordPart,coordModel,Pi.sub_apply,map_sub]
  ring

theorem N_delta_long (h : OpticalAt M E x) (hv : M.IsVacuum) (hu : E 0 x = axis 0)
    (hs : Steady f z x) :
    normal (deltaLong M E f z) x = longForce M E f z x := by
  have hh : normal (deltaLong M E f z) x =
      D (E 0 x) (longitudinal M E) x - D (axis 0) (tiltLongitudinal f z) x := by
    rw [hu]
    exact D_sub _ (longitudinal_diff h) hs.long_diff
  rw [hh,N_longitudinal h hv,hs.N_long,longForce]
  simp only [longProduct,imaginaryTwice,deltaBoost,spinPart,spinModel,Pi.sub_apply,map_sub,map_mul]
  ring

theorem N_delta_longCoord (h : OpticalAt M E x)
    (hu : E 0 =ᶠ[𝓝 x] fun _ => axis 0) (hs : Steady f z x) (j : Slot) :
    normal (deltaLongCoord E f z j) x = longCoordForce M E f z j x := by
  have hh : normal (deltaLongCoord E f z j) x =
      D (axis 0) (longitudinalCoord E j) x - D (axis 0) (tiltLongCoord f z j) x :=
    D_sub _ (longitudinalCoord_diff h j) (hs.longCoord_diff j)
  rw [hh,N_longitudinalCoord h hu,hs.N_longCoord,longCoordForce]
  simp only [longVelocity,realTwice,deltaLong,deltaBoost,coordPart,coordModel,Pi.sub_apply,
    map_sub,map_mul,starRingEnd_self_apply]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
